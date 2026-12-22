/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Endomorphism.Herr.Comparison
public import TauCeti.Algebra.Polynomial.Expand

/-!
# Herr complexes of the operators `X ↦ X ^ 3` and its left inverse

On the polynomial ring `R[X]` let `φ` be `Polynomial.expand R 3`, the substitution `X ↦ X ^ 3`,
and let `ψ` be its left inverse `Polynomial.contract 3`. The variable `X` lies in `ker ψ`. These
operators test the comparison `C_{φ,γ} ⟶ C_{ψ,γ}` of Herr complexes at two choices of `γ`.

* For `γ = 2`, the operator `γ - 1` is the identity on `ker ψ`, so the comparison is a homotopy
  equivalence. Its resolvent `q` is the projector `id - φ ∘ ψ`: it fixes `X` and kills `X ^ 3`.
* For `γ = 1`, the operator `γ - 1` is zero on `ker ψ ≠ 0`, so the comparison is not a
  quasi-isomorphism, although it is still surjective in each degree.

The file also evaluates both Herr differentials on `ℚ` for `φ = 2` and `γ = 3`.
-/

public section

open Polynomial Module.End

namespace TauCeti.ExpandContractHerr

/-- For `φ = 2` and `γ = 3` on `ℚ`, the first Herr differential sends `7` to `(7, 14)`. -/
example : herrD₀ (2 : Module.End ℚ ℚ) 3 7 = (7, 14) := by
  rw [herrD₀_apply, ofNat_apply, ofNat_apply]
  norm_num

/-- For `φ = 2` and `γ = 3` on `ℚ`, the second Herr differential sends `(5, 11)` to `-1`. -/
example : herrD₁ (2 : Module.End ℚ ℚ) 3 (5, 11) = -1 := by
  rw [herrD₁_apply, ofNat_apply, ofNat_apply]
  norm_num

variable (R : Type*) [CommRing R]

/-- `X ↦ X ^ 3` and its left inverse commute with `2`, and `2 - 1` is bijective on the kernel of
the left inverse. -/
theorem bijective_restrictKer_two_sub_one :
    Function.Bijective ⇑(restrictKer
      (Commute.ofNat_right (contractLinearMap (R := R) three_ne_zero) 2) - 1) := by
  have h : restrictKer (Commute.ofNat_right (contractLinearMap (R := R) three_ne_zero) 2) - 1 =
      1 := by
    ext x : 2
    simp [two_smul]
  rw [h]
  exact Function.bijective_id

/-- For `γ = 2`, the operator `q` of the Herr comparison is the projector `id - φ ∘ ψ`. -/
theorem herrResolvent_two :
    herrResolvent (Commute.ofNat_right _ 2) (contractLinearMap_comp_expand (R := R) three_ne_zero)
      (bijective_restrictKer_two_sub_one R) =
      LinearMap.id - (expand R 3).toLinearMap ∘ₗ contractLinearMap three_ne_zero := by
  refine ((eq_herrResolvent_iff _ _ _).mpr ⟨?_, ?_⟩).symm
  · exact LinearMap.comp_id_sub_comp_of_comp_eq_id (contractLinearMap_comp_expand three_ne_zero)
  · rw [← one_add_one_eq_two, add_sub_cancel_right, one_eq_id, LinearMap.id_comp]

/-- The variable `X` lies in the kernel of the left inverse of `X ↦ X ^ 3`. -/
theorem contractLinearMap_three_X : contractLinearMap (R := R) three_ne_zero X = 0 := by
  ext n
  simp only [contractLinearMap_apply, coeff_contract three_ne_zero, coeff_X, coeff_zero,
    ite_eq_right_iff]
  omega

/-- For `γ = 2`, the operator `q` fixes `X`. -/
example : herrResolvent (Commute.ofNat_right _ 2)
    (contractLinearMap_comp_expand (R := R) three_ne_zero)
    (bijective_restrictKer_two_sub_one R) X = X := by
  rw [herrResolvent_two, LinearMap.sub_apply, LinearMap.comp_apply, contractLinearMap_three_X]
  simp

/-- For `γ = 2`, the operator `q` kills `X ^ 3 = φ X`. -/
example : herrResolvent (Commute.ofNat_right _ 2)
    (contractLinearMap_comp_expand (R := R) three_ne_zero)
    (bijective_restrictKer_two_sub_one R) (X ^ 3) = 0 := by
  simpa using LinearMap.congr_fun (herrResolvent_comp_eq_zero (Commute.ofNat_right _ 2)
    (contractLinearMap_comp_expand (R := R) three_ne_zero)
    (bijective_restrictKer_two_sub_one R)) X

/-- For `γ = 1`, the comparison of Herr complexes is not a quasi-isomorphism: the condition that
`γ - 1` is bijective on `ker ψ` does not follow from the algebraic relations between the
operators. -/
theorem not_quasiIso_herrComparison_one [Nontrivial R] :
    ¬ QuasiIso (herrComparison (Commute.one_right (expand R 3).toLinearMap) (Commute.one_right _)
      (contractLinearMap_comp_expand three_ne_zero)) := by
  rw [quasiIso_herrComparison_iff]
  intro h
  have h₀ := h.injective (a₁ := ⟨X, contractLinearMap_three_X R⟩) (a₂ := 0) (Subtype.ext (by simp))
  exact X_ne_zero (congrArg Subtype.val h₀)

end TauCeti.ExpandContractHerr
