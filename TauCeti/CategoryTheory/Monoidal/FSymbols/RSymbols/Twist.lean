/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Scalar
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Dimension
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.SplitSimpleFamily
import TauCeti.CategoryTheory.Monoidal.Rigid.SplitSimpleFamily

/-!
# The twist in R-symbols

Let `S : ι → C` be a split simple family in a braided pivotal `R`-linear category, with a fusion
basis `φ` and the R-symbols `R^{ab}_c` extracted in it. The braiding of `S a` with itself acts on
the fusion basis `φ^{aa→c}` by the inverse matrix `(R^{aa}_c)⁻¹`, so its traces are the sums of
`tr (R^{aa}_c)⁻¹` times the dimensions of the `S c`. On the other hand, its right trace is the right
trace of the twist of `S a`. This gives the formula
`θ_a d_a = ∑_c tr((R^{aa}_c)⁻¹) d_c` for the scalar `θ_a` of the twist, where `d` are the right
dimensions. The inverse braiding gives `θ_a⁻¹ d_a = ∑_c tr(R^{aa}_c) d_c` for the left dimensions.
No spherical structure is assumed.

If the labels have duals, with zigzag scalars `s_a`, and the pivotal structure has the scalars
`t_a`, then the right dimensions are `t_a s_a⁻¹`. So `θ_a` is determined by the F-symbols, the
R-symbols and the pivotal structure.

## Main results

* `TauCeti.FusionBasis.rightTrace_braiding_hom_eq_sum_rSymbols` and its three companions: the traces
  of the self-braiding of `S a` and of its inverse.
* `TauCeti.FusionBasis.twistScalar_smul_rightDim_eq_sum_rSymbols`: the formula for `θ_a d_a`.
* `TauCeti.FusionBasis.twistScalar_inv_smul_leftDim_eq_sum_rSymbols`: the formula for `θ_a⁻¹ d_a`.
* `TauCeti.FusionBasis.twistScalar_smul_leftDim_eq_sum_rSymbols_of_iso_rightDual` and
  `TauCeti.FusionBasis.twistScalar_inv_smul_rightDim_eq_sum_rSymbols_of_iso_rightDual`: the
  formulas for the twist of the dual of `S a`.
* `TauCeti.FSymbols.IsDuality.twistScalar_eq_sum_rSymbols` and
  `TauCeti.FSymbols.IsDuality.twistScalar_inv_eq_sum_rSymbols`: the twist as an element of `R`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, eq. (211) and (213), pp. 82-83.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 8.10.1
  and (8.32), p. 216, for twists.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u'

namespace TauCeti

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [HasFiniteBiproducts C]
  [RigidCategory C] [T : PivotalCategory C]
variable {ι : Type u'} [Fintype ι] [DecidableEq ι] {S : ι → C} {N : FusionRules ι}

namespace FusionBasis

variable (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- The right trace of the self-braiding of `S a` is the sum of the traces of the inverse R-matrices
`(R^{aa}_c)⁻¹` times the right dimensions of the `S c`. -/
theorem rightTrace_braiding_hom_eq_sum_rSymbols (a : ι) :
    rightTrace (β_ (S a) (S a)).hom =
      ∑ c, ((φ.rSymbols hS).Rinv a a c).trace • rightDim (S c) :=
  hS.rightTrace_eq_sum_matrixTrace_smul _ _ (fun c hc ↦ absurd (Finset.mem_univ c) hc)
    (φ.basis a a) fun c _ ↦ φ.braiding_comp_basis_eq_rSymbols hS a a c

/-- The left trace of the self-braiding of `S a` is the sum of the traces of the inverse R-matrices
`(R^{aa}_c)⁻¹` times the left dimensions of the `S c`. -/
theorem leftTrace_braiding_hom_eq_sum_rSymbols (a : ι) :
    leftTrace (β_ (S a) (S a)).hom =
      ∑ c, ((φ.rSymbols hS).Rinv a a c).trace • leftDim (S c) :=
  hS.leftTrace_eq_sum_matrixTrace_smul _ _ (fun c hc ↦ absurd (Finset.mem_univ c) hc)
    (φ.basis a a) fun c _ ↦ φ.braiding_comp_basis_eq_rSymbols hS a a c

/-- The right trace of the inverse self-braiding of `S a` is the sum of the traces of the R-matrices
`R^{aa}_c` times the right dimensions of the `S c`. -/
theorem rightTrace_braiding_inv_eq_sum_rSymbols (a : ι) :
    rightTrace (β_ (S a) (S a)).inv =
      ∑ c, ((φ.rSymbols hS).R a a c).trace • rightDim (S c) :=
  hS.rightTrace_eq_sum_matrixTrace_smul _ _ (fun c hc ↦ absurd (Finset.mem_univ c) hc)
    (φ.basis a a) fun c _ ↦ φ.braiding_inv_comp_basis_eq_rSymbols hS a a c

/-- The left trace of the inverse self-braiding of `S a` is the sum of the traces of the R-matrices
`R^{aa}_c` times the left dimensions of the `S c`. -/
theorem leftTrace_braiding_inv_eq_sum_rSymbols (a : ι) :
    leftTrace (β_ (S a) (S a)).inv =
      ∑ c, ((φ.rSymbols hS).R a a c).trace • leftDim (S c) :=
  hS.leftTrace_eq_sum_matrixTrace_smul _ _ (fun c hc ↦ absurd (Finset.mem_univ c) hc)
    (φ.basis a a) fun c _ ↦ φ.braiding_inv_comp_basis_eq_rSymbols hS a a c

/-- **The formula for the twist.** `θ_a d_a = ∑_c tr((R^{aa}_c)⁻¹) d_c`, where `d` are the right
dimensions and `θ_a` is the scalar of the twist of the pivotal structure on `S a`. -/
theorem twistScalar_smul_rightDim_eq_sum_rSymbols (a : ι) :
    letI := balancedOfBraidedPivotal C
    (BalancedCategory.twistScalar (hS.bijective_algebraMap a) : R) • rightDim (S a) =
      ∑ c, ((φ.rSymbols hS).Rinv a a c).trace • rightDim (S c) := by
  let := balancedOfBraidedPivotal C
  rw [← φ.rightTrace_braiding_hom_eq_sum_rSymbols hS, rightTrace_braiding_hom,
    BalancedCategory.twist_hom_app_eq_twistScalar_smul (hS.bijective_algebraMap a),
    rightTrace_smul]
  simp only [Functor.id_obj, rightTrace_id]

/-- **The formula for the inverse twist.** `θ_a⁻¹ d_a = ∑_c tr(R^{aa}_c) d_c`, where `d` are the
left dimensions and `θ_a` is the scalar of the twist of the pivotal structure on `S a`. -/
theorem twistScalar_inv_smul_leftDim_eq_sum_rSymbols (a : ι) :
    letI := balancedOfBraidedPivotal C
    (↑(BalancedCategory.twistScalar (hS.bijective_algebraMap a))⁻¹ : R) • leftDim (S a) =
      ∑ c, ((φ.rSymbols hS).R a a c).trace • leftDim (S c) := by
  let := balancedOfBraidedPivotal C
  rw [← φ.leftTrace_braiding_inv_eq_sum_rSymbols hS, leftTrace_braiding_inv,
    BalancedCategory.twist_inv_app_eq_twistScalar_inv_smul (hS.bijective_algebraMap a),
    leftTrace_smul]
  simp only [Functor.id_obj, leftTrace_id]

/-- **The formula for the twist of the dual.** If `S b` is dual to `S a`, then
`θ_b d_a = ∑_c tr((R^{aa}_c)⁻¹) d_c`, where `d` are the left dimensions. -/
theorem twistScalar_smul_leftDim_eq_sum_rSymbols_of_iso_rightDual {a b : ι}
    (e : S b ≅ ((S a)ᘁ : C)) :
    letI := balancedOfBraidedPivotal C
    (BalancedCategory.twistScalar (hS.bijective_algebraMap b) : R) • leftDim (S a) =
      ∑ c, ((φ.rSymbols hS).Rinv a a c).trace • leftDim (S c) := by
  let := balancedOfBraidedPivotal C
  have hθ : e.inv ≫ BalancedCategory.twist.hom.app (S b) ≫ e.hom =
      BalancedCategory.twist.hom.app ((S a)ᘁ : C) := by
    rw [BalancedCategory.twist_hom_app_comp, Iso.inv_hom_id_assoc]
  rw [← φ.leftTrace_braiding_hom_eq_sum_rSymbols hS, leftTrace_braiding_hom, ← hθ,
    rightTrace_conj, BalancedCategory.twist_hom_app_eq_twistScalar_smul (hS.bijective_algebraMap b),
    rightTrace_smul, rightTrace_id, rightDim_congr e, rightDim_rightDual]

/-- **The formula for the inverse twist of the dual.** If `S b` is dual to `S a`, then
`θ_b⁻¹ d_a = ∑_c tr(R^{aa}_c) d_c`, where `d` are the right dimensions. -/
theorem twistScalar_inv_smul_rightDim_eq_sum_rSymbols_of_iso_rightDual {a b : ι}
    (e : S b ≅ ((S a)ᘁ : C)) :
    letI := balancedOfBraidedPivotal C
    (↑(BalancedCategory.twistScalar (hS.bijective_algebraMap b))⁻¹ : R) • rightDim (S a) =
      ∑ c, ((φ.rSymbols hS).R a a c).trace • rightDim (S c) := by
  let := balancedOfBraidedPivotal C
  have hθ : e.inv ≫ BalancedCategory.twist.inv.app (S b) ≫ e.hom =
      BalancedCategory.twist.inv.app ((S a)ᘁ : C) := by
    rw [Iso.inv_comp_eq]
    simpa only [Functor.id_map] using (BalancedCategory.twist.inv.naturality e.hom).symm
  rw [← φ.rightTrace_braiding_inv_eq_sum_rSymbols hS, rightTrace_braiding_inv, ← hθ,
    leftTrace_conj, BalancedCategory.twist_inv_app_eq_twistScalar_inv_smul
      (hS.bijective_algebraMap b), leftTrace_smul, leftTrace_id, leftDim_congr e,
    leftDim_rightDual]

end FusionBasis

namespace FSymbols.IsDuality

variable {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (φ : FusionBasis R S N)
  (hS : IsSplitSimpleFamily R S) (hP : φ.fSymbols hS = P)

/-- **The twist is determined by the data.** With the zigzag scalars `s` of the F-symbols and the
scalars `t` of the pivotal structure, `θ_a = t_a⁻¹ s_a ∑_c tr((R^{aa}_c)⁻¹) t_c s_c⁻¹`. -/
theorem twistScalar_eq_sum_rSymbols (a : ι) :
    letI := balancedOfBraidedPivotal C
    (BalancedCategory.twistScalar (hS.bijective_algebraMap a) : R) =
      ↑(((h.pivotalEquiv φ hS hP T).val a)⁻¹ * h.scalar a) *
        ∑ c, ((φ.rSymbols hS).Rinv a a c).trace *
          ↑((h.pivotalEquiv φ hS hP T).val c * (h.scalar c)⁻¹) := by
  let := balancedOfBraidedPivotal C
  have key := φ.twistScalar_smul_rightDim_eq_sum_rSymbols hS a
  simp only [h.rightDim_eq_smul φ hS hP, smul_smul, ← Finset.sum_smul] at key
  rw [← hS.injective_smul_id_tensorUnit a key, mul_left_comm, ← Units.val_mul, mul_mul_mul_comm,
    inv_mul_cancel, mul_inv_cancel, one_mul, Units.val_one, mul_one]

/-- **The inverse twist is determined by the data.** With the zigzag scalars `s` of the F-symbols
and the scalars `t` of the pivotal structure,
`θ_a⁻¹ = t_a s_ā ∑_c tr(R^{aa}_c) (t_c s_{bar c})⁻¹`. -/
theorem twistScalar_inv_eq_sum_rSymbols (a : ι) :
    letI := balancedOfBraidedPivotal C
    (↑(BalancedCategory.twistScalar (hS.bijective_algebraMap a))⁻¹ : R) =
      ↑((h.pivotalEquiv φ hS hP T).val a * h.scalar (bar a)) *
        ∑ c, ((φ.rSymbols hS).R a a c).trace *
          ↑((h.pivotalEquiv φ hS hP T).val c * h.scalar (bar c))⁻¹ := by
  let := balancedOfBraidedPivotal C
  have key := φ.twistScalar_inv_smul_leftDim_eq_sum_rSymbols hS a
  simp only [h.leftDim_eq_smul φ hS hP, smul_smul, ← Finset.sum_smul] at key
  rw [← hS.injective_smul_id_tensorUnit a key, mul_left_comm, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

end FSymbols.IsDuality

end TauCeti
