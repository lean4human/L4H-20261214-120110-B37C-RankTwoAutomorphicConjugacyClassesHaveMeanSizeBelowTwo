import Mathlib

abbrev CooperRowlandGroup := FreeGroup (Fin 2)
abbrev CooperRowlandLetter := Fin 2 × Bool
abbrev CooperRowlandWord := List CooperRowlandLetter

-- The sign true denotes a positive basis letter.
def cooperRowlandEval (w : CooperRowlandWord) : CooperRowlandGroup :=
  (w.map fun l => if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹).prod

def cooperRowlandOrbit (x : CooperRowlandGroup) : Set CooperRowlandGroup :=
  {y | ∃ φ : CooperRowlandGroup ≃* CooperRowlandGroup, φ x = y}

def cooperRowlandMinimal (w : CooperRowlandWord) : Prop :=
  ∀ v : CooperRowlandWord,
    cooperRowlandEval v ∈ cooperRowlandOrbit (cooperRowlandEval w) →
      w.length ≤ v.length

abbrev CooperRowlandMinimalWords (n : ℕ) :=
  {w : CooperRowlandWord // w.length = n ∧ cooperRowlandMinimal w}

def CooperRowlandClasses (n : ℕ) : Type :=
  Quot (fun w v : CooperRowlandMinimalWords n =>
    cooperRowlandEval v.val ∈ cooperRowlandOrbit (cooperRowlandEval w.val))

-- A vertex identifies a signed basis permutation followed by inner conjugation.
def CooperRowlandVertices (n : ℕ) : Type :=
  Quot (fun w v : CooperRowlandMinimalWords n =>
    ∃ (perm : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (g : CooperRowlandGroup),
      cooperRowlandEval v.val =
        g * cooperRowlandEval (w.val.map fun l =>
          (perm l.1, if flip l.1 then Bool.not l.2 else l.2)) * g⁻¹)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    let classes := Nat.card (CooperRowlandClasses n)
    let vertices := Nat.card (CooperRowlandVertices n)
    classes ≤ vertices ∧ vertices < 2 * classes
