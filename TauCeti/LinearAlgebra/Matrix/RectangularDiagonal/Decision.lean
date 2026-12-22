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
  failed row.

## Main results

* `TauCeti.RawIntegerCertificate.checkedIntegerDecision_eq_none_iff`: the result is `none` iff
  `r` is not valid for `M`.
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
    some (((List.finRange m).find? fun i ↦ !decide (r.D.rectangularDiagonal i ∣ (r.U *ᵥ t) i)).elim
      (.inl (r.integerSolutionVector t)) .inr)
  else none

/-- The search for a failed row finds none iff `t` passes all row checks. -/
private theorem find?_eq_none_iff :
    ((List.finRange m).find? fun i ↦ !decide (r.D.rectangularDiagonal i ∣ (r.U *ᵥ t) i)) =
      none ↔ r.Compatible t := by
  simp [List.find?_eq_none, Compatible]

/-- A row found by the search fails its divisibility check. -/
private theorem not_dvd_of_find?_eq_some {i : Fin m}
    (h : ((List.finRange m).find? fun i ↦ !decide (r.D.rectangularDiagonal i ∣ (r.U *ᵥ t) i)) =
      some i) : ¬r.D.rectangularDiagonal i ∣ (r.U *ᵥ t) i := by
  simpa using List.find?_some h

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
    cases (List.finRange m).find? fun i ↦ !decide (r.D.rectangularDiagonal i ∣ (r.U *ᵥ t) i) <;>
      simp
  · simp [checkedIntegerDecision, hv]

/-- If the decision returns a row `i`, the certificate is valid for `M` and the diagonal entry of
row `i` of `D` does not divide `(U *ᵥ t) i`. -/
theorem valid_and_not_dvd_of_checkedIntegerDecision_eq_some_inr {i : Fin m}
    (h : r.checkedIntegerDecision M t = some (.inr i)) :
    r.Valid M ∧ ¬r.D.rectangularDiagonal i ∣ (r.U *ᵥ t) i := by
  by_cases hv : r.Valid M
  · refine ⟨hv, r.not_dvd_of_find?_eq_some t ?_⟩
    simp only [checkedIntegerDecision, hv, ite_true, Option.some.injEq] at h
    revert h
    cases (List.finRange m).find? fun i ↦ !decide (r.D.rectangularDiagonal i ∣ (r.U *ᵥ t) i) <;>
      simp
  · simp [checkedIntegerDecision, hv] at h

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
  have hv := (r.valid_and_not_dvd_of_checkedIntegerDecision_eq_some_inr M t h).1
  (r.toGLFactorization M hv).congruenceObstruction (by simpa using hv.isRectangularDiagonal) i
    (by simpa using (r.valid_and_not_dvd_of_checkedIntegerDecision_eq_some_inr M t h).2)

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
