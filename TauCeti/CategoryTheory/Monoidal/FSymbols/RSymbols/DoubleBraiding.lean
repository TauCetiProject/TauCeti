/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Scalar
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# The double braiding in R-symbols

Let `S : ι → C` be a split simple family in a braided monoidal `R`-linear category, with a fusion
basis `φ` and the R-symbols `R^{ab}_c` extracted in it. The double braiding of `S a` and `S b` acts
on the fusion basis `φ^{ab→c}` by the matrix `(R^{ba}_c)⁻¹ (R^{ab}_c)⁻¹`. If the braided category is
balanced, with the twist acting on `S a` by the unit `θ_a`, this matrix is the scalar matrix
`θ_c θ_a⁻¹ θ_b⁻¹`. In particular every balanced structure on `C`, such as the one of a pivotal
structure (`TauCeti.balancedOfBraidedPivotal`), gives the same scalars `θ_c θ_a⁻¹ θ_b⁻¹` for all
`a`, `b` and `c` with `S a ⊗ S b ⟶ S c` nonzero.

## Main results

* `TauCeti.FusionBasis.braiding_braiding_comp_basis_eq_rSymbols`: the matrix of the double braiding.
* `TauCeti.FusionBasis.rSymbols_Rinv_mul_Rinv_eq_twistScalar_smul` and
  `TauCeti.FusionBasis.rSymbols_R_mul_R_eq_twistScalar_smul`: this matrix and its inverse in terms
  of the twists.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, eq. (216).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u'

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [HasFiniteBiproducts C]
variable {ι : Type u'} [Fintype ι] [DecidableEq ι] {S : ι → C} {N : FusionRules ι}
  (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- The double braiding of `S a` and `S b` acts on the fusion basis of `S a ⊗ S b ⟶ S c` by the
matrix `(R^{ba}_c)⁻¹ (R^{ab}_c)⁻¹`. -/
theorem braiding_braiding_comp_basis_eq_rSymbols (a b c : ι) (i : Fin (N.N a b c)) :
    (β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom ≫ φ.basis a b c i =
      ∑ j, ((φ.rSymbols hS).Rinv b a c * (φ.rSymbols hS).Rinv a b c) i j • φ.basis a b c j := by
  simp only [φ.braiding_comp_basis_eq_rSymbols hS, Preadditive.comp_sum, Linear.comp_smul,
    Matrix.sum_mul_apply_smul]

variable [BalancedCategory C]

/-- **The double braiding in terms of the twists.** In a balanced category the matrix
`(R^{ba}_c)⁻¹ (R^{ab}_c)⁻¹` of the double braiding is the scalar matrix `θ_c θ_a⁻¹ θ_b⁻¹`. -/
theorem rSymbols_Rinv_mul_Rinv_eq_twistScalar_smul (a b c : ι) :
    (φ.rSymbols hS).Rinv b a c * (φ.rSymbols hS).Rinv a b c =
      ((BalancedCategory.twistScalar (hS.bijective_algebraMap c) *
        (BalancedCategory.twistScalar (hS.bijective_algebraMap a))⁻¹ *
        (BalancedCategory.twistScalar (hS.bijective_algebraMap b))⁻¹ : Rˣ) : R) • 1 := by
  ext i j
  have h := φ.braiding_braiding_comp_basis_eq_rSymbols hS a b c i
  rw [BalancedCategory.braiding_braiding_comp_eq_smul (hS.bijective_algebraMap a)
    (hS.bijective_algebraMap b) (hS.bijective_algebraMap c)] at h
  have h' := congrArg (fun f ↦ (φ.basis a b c).repr f j) h
  simpa [Module.Basis.repr_sum_self, Finsupp.single_apply, Matrix.one_apply,
    eq_comm (a := j)] using h'.symm

/-- In a balanced category `R^{ab}_c R^{ba}_c` is the scalar matrix `θ_a θ_b θ_c⁻¹`. -/
theorem rSymbols_R_mul_R_eq_twistScalar_smul (a b c : ι) :
    (φ.rSymbols hS).R a b c * (φ.rSymbols hS).R b a c =
      ((BalancedCategory.twistScalar (hS.bijective_algebraMap a) *
        BalancedCategory.twistScalar (hS.bijective_algebraMap b) *
        (BalancedCategory.twistScalar (hS.bijective_algebraMap c))⁻¹ : Rˣ) : R) • 1 := by
  have key (x y z : Rˣ) : y * z * x⁻¹ * (x * y⁻¹ * z⁻¹) = 1 := by
    rw [mul_assoc x, ← mul_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel]
  refine Matrix.right_inv_eq_left_inv (A := (φ.rSymbols hS).Rinv b a c * (φ.rSymbols hS).Rinv a b c)
    ?_ ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ ((φ.rSymbols hS).R a b c),
      (φ.rSymbols hS).Rinv_mul_R, Matrix.one_mul, (φ.rSymbols hS).Rinv_mul_R]
  · rw [φ.rSymbols_Rinv_mul_Rinv_eq_twistScalar_smul hS, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← Units.val_mul, key, Units.val_one, one_smul]

end TauCeti.FusionBasis
