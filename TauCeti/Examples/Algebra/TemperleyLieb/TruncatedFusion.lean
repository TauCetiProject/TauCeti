/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.TruncatedFusion
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.FinTwo

/-!
# Examples of truncated fusion rules

The truncated fusion rules of the root-of-unity quotient of the Temperley–Lieb category at two
values of the loop parameter, over every commutative ring.

* At `δ = 1`, where `[3] = 0`, the objects are `X_0` and `X_1`, and `X_1 ⊗ X_1 ≅ X_0`.
* At a root `δ` of `δ ^ 2 = δ + 1`, for example the golden ratio, where `[5] = 0`, the objects are
  `X_0, …, X_3`, and `X_2 ⊗ X_2 ≅ X_0 ⊞ X_2`.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.TLCat.TruncatedFusionExamples

universe u

variable {R : Type u} [CommRing R]

/-- At `δ = 1` the quantum integers `[1]` and `[2]` are units. -/
theorem isUnit_qInt_loop_one : ∀ k ∈ Finset.Icc 1 2, IsUnit (qInt R (1 : R) k) := by
  intro k hk
  obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk
  interval_cases k <;> simp [qInt_one, qInt_two]

/-- At `δ = 1` the quotient has the fusion rule `X_1 ⊗ X_1 ≅ X_0`. -/
theorem nonempty_tensor_iso_loop_one :
    Nonempty (quotientJonesWenzl (isUnit_qInt_loop_one (R := R)) 1 ⊗
      quotientJonesWenzl (isUnit_qInt_loop_one (R := R)) 1 ≅
        quotientJonesWenzl (isUnit_qInt_loop_one (R := R)) 0) := by
  have e := nonempty_quotientJonesWenzl_last_tensor_iso (n := 1) (isUnit_qInt_loop_one (R := R))
    (by simp [qInt_add_two, qInt_one]) 1
  rwa [show Fin.last 1 = 1 by decide, show Fin.rev (1 : Fin (1 + 1)) = 0 by decide] at e

section Golden

variable {δ : R} (hδ : δ ^ 2 = δ + 1)

include hδ

private theorem qInt_three_of_golden : qInt R δ 3 = δ := by
  have h := qInt_add_two (R := R) δ 1
  rw [qInt_one, qInt_two] at h
  linear_combination h + hδ

private theorem qInt_four_of_golden : qInt R δ 4 = 1 := by
  have h := qInt_add_two (R := R) δ 2
  rw [qInt_two, qInt_three_of_golden hδ] at h
  linear_combination h + hδ

/-- If `δ ^ 2 = δ + 1`, then `[5] = 0`. -/
theorem qInt_five_of_golden : qInt R δ (4 + 1) = 0 := by
  have h := qInt_add_two (R := R) δ 3
  rw [qInt_three_of_golden hδ, qInt_four_of_golden hδ] at h
  linear_combination h

/-- If `δ ^ 2 = δ + 1`, then `[1], …, [4]` are units. -/
theorem isUnit_qInt_of_golden : ∀ k ∈ Finset.Icc 1 4, IsUnit (qInt R δ k) := by
  have h : IsUnit δ := .of_mul_eq_one (δ - 1) (by linear_combination hδ)
  intro k hk
  obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk
  interval_cases k
  · simp [qInt_one]
  · rwa [qInt_two]
  · rwa [qInt_three_of_golden hδ]
  · simp [qInt_four_of_golden hδ]

/-- If `δ ^ 2 = δ + 1`, for example if `δ` is the golden ratio, the quotient has the fusion rule
`X_2 ⊗ X_2 ≅ X_0 ⊞ X_2`. -/
theorem nonempty_tensor_iso_golden :
    Nonempty (quotientJonesWenzl (isUnit_qInt_of_golden hδ) 2 ⊗
      quotientJonesWenzl (isUnit_qInt_of_golden hδ) 2 ≅
        quotientJonesWenzl (isUnit_qInt_of_golden hδ) 0 ⊞
          quotientJonesWenzl (isUnit_qInt_of_golden hδ) 2) := by
  obtain ⟨e⟩ := nonempty_quotientJonesWenzl_tensor_iso_biproduct (isUnit_qInt_of_golden hδ)
    (qInt_five_of_golden hδ) 2 2
  -- The number of summands is the closed numeral `min (min 2 2) (4 - 1 - max 2 2) + 1`, which
  -- evaluates to `2`. The equalities of indices `2 - 2 + 2 * k`, for `k = 0, 1`, with `0` and `2`
  -- are proved by `decide`.
  exact ⟨e ≪≫ biproductFinTwoIso _ ≪≫
    biprod.mapIso (eqToIso (congrArg (quotientJonesWenzl (isUnit_qInt_of_golden hδ)) (by decide)))
      (eqToIso (congrArg (quotientJonesWenzl (isUnit_qInt_of_golden hδ)) (by decide)))⟩

end Golden

end TauCeti.TLCat.TruncatedFusionExamples
