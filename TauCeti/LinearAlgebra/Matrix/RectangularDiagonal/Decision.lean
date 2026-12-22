/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Certificate

/-!
# Deciding integer linear equations with a checked certificate

Given a `TauCeti.RawIntegerCertificate` for an integer matrix `M`, the function
`TauCeti.RawIntegerCertificate.checkedIntegerDecision` decides the solvability of
`M *ᵥ a = t` over `ℤ` and returns evidence either way: a solution, or the first row whose
divisibility check fails. Such a row gives a `Matrix.CongruenceObstruction` excluding all integer
solutions. If the certificate is not valid for `M`, the function returns `none`, which says
nothing about the equation.

## Main definitions

* `TauCeti.RawIntegerCertificate.checkedIntegerDecision r M t`: `none` if `r` is not valid for
  `M`; otherwise `some (.inl a)` with an integer solution `a`, or `some (.inr i)` with a failed row
  `i`.
* `TauCeti.RawIntegerCertificate.toCongruenceObstruction`: the congruence obstruction given by a
  failed row `i`, with modulus the diagonal entry of row `i` of `D` and row vector row `i` of `U`.

## Main results

* `TauCeti.RawIntegerCertificate.checkedIntegerDecision_eq_none_iff`: the result is `none` iff
  `r` is not valid for `M`.
* `TauCeti.RawIntegerCertificate.checkedIntegerDecision_eq_some_inl_iff` and
  `TauCeti.RawIntegerCertificate.checkedIntegerDecision_eq_some_inr_iff`: the two answers are
  exactly `r.integerSolutionVector t` for a compatible `t`, and the first failed row.
* `TauCeti.RawIntegerCertificate.mulVec_eq_of_checkedIntegerDecision_eq_some_inl` and
  `TauCeti.RawIntegerCertificate.not_exists_mulVec_eq_of_checkedIntegerDecision_eq_some_inr`:
  soundness of the two answers.
* `TauCeti.RawIntegerCertificate.exists_checkedIntegerDecision_eq_some_inl_iff` and
  `TauCeti.RawIntegerCertificate.exists_checkedIntegerDecision_eq_some_inr_iff`: for a valid
  certificate, the answer is a solution exactly when one exists.
-/

public section

open Matrix

namespace TauCeti.RawIntegerCertificate

variable {m n : ℕ} (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
  (t : Fin m → ℤ)

/-- Decide `M *ᵥ a = t` over `ℤ` with the certificate `r`. The result is `none` if `r` is not
valid for `M`. Otherwise it is `some (.inr i)` for the first row `i` such that the diagonal entry
of row `i` of `D` does not divide `(U *ᵥ t) i`, and `some (.inl (r.integerSolutionVector t))` if
there is no such row. -/
@[expose] def checkedIntegerDecision : Option ((Fin n → ℤ) ⊕ Fin m) :=
  if r.Valid M then
    some (((List.finRange m).find? fun i ↦ !decide (r.D.rectDiag i ∣ (r.U *ᵥ t) i)).elim
      (.inl (r.integerSolutionVector t)) .inr)
  else none

/-- The search for a failed row finds none iff `t` passes all row checks. -/
private theorem find?_eq_none_iff :
    ((List.finRange m).find? fun i ↦ !decide (r.D.rectDiag i ∣ (r.U *ᵥ t) i)) =
      none ↔ r.Compatible t := by
  simp [List.find?_eq_none, Compatible]

/-- The search for a failed row returns `i` iff row `i` fails its divisibility check and every
earlier row passes. -/
private theorem find?_eq_some_iff {i : Fin m} :
    ((List.finRange m).find? fun i ↦ !decide (r.D.rectDiag i ∣ (r.U *ᵥ t) i)) = some i ↔
      ¬r.D.rectDiag i ∣ (r.U *ᵥ t) i ∧ ∀ j < i, r.D.rectDiag j ∣ (r.U *ᵥ t) j := by
  rw [List.find?_eq_some_iff_getElem]
  simp only [List.length_finRange, List.getElem_finRange, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.not_not, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, k, hk, rfl, hmin⟩
    exact ⟨hi, fun j hj ↦ by simpa using hmin j.val hj⟩
  · rintro ⟨hi, hmin⟩
    exact ⟨hi, i.val, i.isLt, by simp, fun j hj ↦ by simpa using hmin ⟨j, by omega⟩ hj⟩

/-- The decision is `none` exactly when the certificate is not valid for `M`. -/
@[simp]
theorem checkedIntegerDecision_eq_none_iff : r.checkedIntegerDecision M t = none ↔ ¬r.Valid M := by
  by_cases hv : r.Valid M <;> simp [checkedIntegerDecision, hv]

/-- The decision returns a vector `a` exactly when the certificate is valid for `M`, the target
passes all row checks, and `a = r.integerSolutionVector t`. -/
theorem checkedIntegerDecision_eq_some_inl_iff (a : Fin n → ℤ) :
    r.checkedIntegerDecision M t = some (.inl a) ↔
      r.Valid M ∧ r.Compatible t ∧ r.integerSolutionVector t = a := by
  by_cases hv : r.Valid M
  · simp only [checkedIntegerDecision, hv, ite_true, Option.some.injEq, true_and,
      ← r.find?_eq_none_iff t]
    cases (List.finRange m).find? fun i ↦ !decide (r.D.rectDiag i ∣ (r.U *ᵥ t) i) <;>
      simp
  · simp [checkedIntegerDecision, hv]

/-- The decision returns a row `i` exactly when the certificate is valid for `M`, the diagonal
entry of row `i` of `D` does not divide `(U *ᵥ t) i`, and every earlier row passes its check. -/
theorem checkedIntegerDecision_eq_some_inr_iff (i : Fin m) :
    r.checkedIntegerDecision M t = some (.inr i) ↔
      r.Valid M ∧ ¬r.D.rectDiag i ∣ (r.U *ᵥ t) i ∧ ∀ j < i, r.D.rectDiag j ∣ (r.U *ᵥ t) j := by
  by_cases hv : r.Valid M
  · simp only [checkedIntegerDecision, hv, ite_true, Option.some.injEq, true_and,
      ← r.find?_eq_some_iff t]
    cases (List.finRange m).find? fun i ↦ !decide (r.D.rectDiag i ∣ (r.U *ᵥ t) i) <;>
      simp
  · simp [checkedIntegerDecision, hv]

variable {r M t}

/-- A vector returned by the decision solves `M *ᵥ a = t`. -/
theorem mulVec_eq_of_checkedIntegerDecision_eq_some_inl {a : Fin n → ℤ}
    (h : r.checkedIntegerDecision M t = some (.inl a)) : M *ᵥ a = t := by
  obtain ⟨hv, ht, rfl⟩ := (r.checkedIntegerDecision_eq_some_inl_iff M t a).mp h
  exact mulVec_integerSolutionVector hv ht

/-- The congruence obstruction to `M *ᵥ a = t` given by a row `i` returned by the decision: row
`i` of `U`, with the diagonal entry of row `i` of `D` as modulus. -/
def toCongruenceObstruction {i : Fin m} (h : r.checkedIntegerDecision M t = some (.inr i)) :
    CongruenceObstruction M t :=
  have hi := (r.checkedIntegerDecision_eq_some_inr_iff M t i).mp h
  (r.toGLFactorization M hi.1).congruenceObstruction (by simpa using hi.1.isRectDiag) i
    (by simpa using hi.2.1)

/-- The modulus of the obstruction given by a returned row `i` is the diagonal entry of row `i`
of `D`. -/
@[simp]
theorem toCongruenceObstruction_modulus {i : Fin m}
    (h : r.checkedIntegerDecision M t = some (.inr i)) :
    (toCongruenceObstruction h).modulus = r.D.rectDiag i := by
  simp [toCongruenceObstruction]

/-- The row vector of the obstruction given by a returned row `i` is row `i` of `U`. -/
@[simp]
theorem toCongruenceObstruction_row {i : Fin m}
    (h : r.checkedIntegerDecision M t = some (.inr i)) :
    (toCongruenceObstruction h).row = r.U i := by
  simp [toCongruenceObstruction]

/-- If the decision returns a row, then `M *ᵥ a = t` has no integer solution. -/
theorem not_exists_mulVec_eq_of_checkedIntegerDecision_eq_some_inr {i : Fin m}
    (h : r.checkedIntegerDecision M t = some (.inr i)) : ¬∃ a, M *ᵥ a = t :=
  (toCongruenceObstruction h).not_exists_mulVec_eq

/-- For a certificate valid for `M`, the decision returns a vector iff `M *ᵥ a = t` has an
integer solution. -/
theorem exists_checkedIntegerDecision_eq_some_inl_iff (hv : r.Valid M) :
    (∃ a, r.checkedIntegerDecision M t = some (.inl a)) ↔ ∃ a, M *ᵥ a = t := by
  simp only [checkedIntegerDecision_eq_some_inl_iff, hv, true_and, exists_and_left, exists_eq',
    and_true, r.compatible_iff_exists_mulVec_eq M hv]

/-- For a certificate valid for `M`, the decision returns a row iff `M *ᵥ a = t` has no integer
solution. -/
theorem exists_checkedIntegerDecision_eq_some_inr_iff (hv : r.Valid M) :
    (∃ i, r.checkedIntegerDecision M t = some (.inr i)) ↔ ¬∃ a, M *ᵥ a = t := by
  refine ⟨fun ⟨i, h⟩ ↦ not_exists_mulVec_eq_of_checkedIntegerDecision_eq_some_inr h, fun h ↦ ?_⟩
  rw [← exists_checkedIntegerDecision_eq_some_inl_iff hv] at h
  have hs : r.checkedIntegerDecision M t ≠ none := by simpa using hv
  rcases hd : r.checkedIntegerDecision M t with _ | a | i
  · exact absurd hd hs
  · exact absurd ⟨a, hd⟩ h
  · exact ⟨i, rfl⟩

end TauCeti.RawIntegerCertificate
