/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.PSL2R
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# `PSL(2, ℝ) ≃ₜ* PU(1, 1)` through the Cayley transform

Conjugation by the Cayley matrix `C = [[i, i], [1, -1]]` gives the continuous homomorphism
`TauCeti.Matrix.cayleyHom : SL(2, ℝ) →* U(1, 1)`, `M ↦ C⁻¹ M C`. Its composition with the quotient
map onto `PU(1, 1)` has kernel the centre `{± 1}` of `SL(2, ℝ)`. It is surjective: for
`g ∈ U(1, 1)` take a square root `μ` of `det g`, so `|μ| = 1` and `μ⁻¹ g` has determinant one, and
so is in the image of `cayleyHom`. A continuous surjective homomorphism of a σ-compact group onto
a locally compact Hausdorff group is open, so the induced map
`TauCeti.Matrix.pslEquivProjectiveIndefiniteUnitaryGroup : PSL(2, ℝ) ≃ₜ* PU(1, 1)` is an
isomorphism of topological groups.

The isomorphism intertwines the action of `PU(1, 1)` on the unit disc, through
`TauCeti.Matrix.GeneralLinearGroup.ballMap`, with the Möbius action of `PSL(2, ℝ)` on the upper
half-plane, through the Cayley transform `w ↦ i (1 + w) / (1 - w)` of the disc onto the upper
half-plane, whose inverse is `z ↦ (z - i) / (z + i)`. The reason is that `C⁻¹ (z, 1)` is a
multiple of `(1, (z - i) / (z + i))`.

The rotation `w ↦ -w` of the disc corresponds to the inversion `z ↦ -1 / z`: the image under
`cayleyHom` of `[[0, -1], [1, 0]]` is `i • diag(1, -1)`.

## Main definitions

* `TauCeti.Matrix.pslEquivProjectiveIndefiniteUnitaryGroup`: the isomorphism of topological
  groups `PSL(2, ℝ) ≃ₜ* PU(1, 1)` induced by `TauCeti.Matrix.cayleyHom`.

## Main statements

* `TauCeti.Matrix.continuous_cayleyHom`: `cayleyHom` is continuous.
* `TauCeti.Matrix.exists_eq_scalarHom_mul_cayleyHom`: every element of `U(1, 1)` is a unit
  scalar times an element of the image of `cayleyHom`.
* `TauCeti.Matrix.pslEquivProjectiveIndefiniteUnitaryGroup_mk`: the isomorphism sends the class
  of `M` to the class of `cayleyHom M`.
* `TauCeti.Matrix.ballMap_apply_zero_of_mk_eq`: if `h ∈ U(1, 1)` represents the image of
  `g ∈ PSL(2, ℝ)`, then `h` sends `(z - i) / (z + i)` to `(g • z - i) / (g • z + i)`.
* `TauCeti.Matrix.I_mul_one_add_ballMap_div_one_sub_ballMap`: the same statement through the
  Cayley transform `w ↦ i (1 + w) / (1 - w)`.
* `TauCeti.Matrix.ballMap_cayleyHom_eq_neg`: the image of `[[0, -1], [1, 0]]` acts on the
  disc by `w ↦ -w`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Complex LieAlgebra.Orthogonal Matrix UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.Matrix

/-- The homomorphism `M ↦ C⁻¹ M C` from `SL(2, ℝ)` to `U(1, 1)` is continuous. -/
theorem continuous_cayleyHom : Continuous cayleyHom := by
  have h : Continuous fun M : SL(2, ℝ) =>
      ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
    simp_rw [coe_cayleyHom_apply]
    fun_prop
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h, ?_⟩)
  simpa only [Function.comp_def, ← Subgroup.coe_inv, ← map_inv] using h.comp continuous_inv

/-- The kernel of `cayleyHom` followed by the quotient map onto `PU(1, 1)` is the centre of
`SL(2, ℝ)`. -/
theorem ker_mk_comp_cayleyHom :
    ((QuotientGroup.mk' (Subgroup.center (indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ))).comp
      cayleyHom).ker = Subgroup.center SL(2, ℝ) := by
  ext M
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, cayleyHom_mem_center_iff]

/-- Every element of `U(1, 1)` is a unit scalar times an element of the image of `cayleyHom`. -/
theorem exists_eq_scalarHom_mul_cayleyHom (g : indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) :
    ∃ (u : unitary ℂ) (M : SL(2, ℝ)),
      g = unitaryGroupOf.scalarHom (indefiniteDiagonal (Fin 1) (Fin 1) ℂ) u * cayleyHom M := by
  -- Divide `g` by a square root `μ` of its determinant; `|μ| = 1`.
  obtain ⟨μ, hμ⟩ := Complex.isSquare
    ((g : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).det
  have hnorm : ‖μ‖ = 1 := by
    have h := Matrix.norm_det_eq_one_of_mem_unitaryGroupOf isUnit_indefiniteDiagonal g.property
    rw [hμ, norm_mul, ← sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) two_ne_zero).mp h
  obtain ⟨u, rfl⟩ : ∃ u : unitary ℂ, (u : ℂ) = μ :=
    ⟨⟨μ, Unitary.mem_iff_star_mul_self.mpr <| by rw [Complex.star_def, conj_mul', hnorm]; simp⟩,
      Subtype.coe_mk _ _⟩
  obtain ⟨M, hM⟩ := exists_cayleyHom_eq_of_det_eq_one
    (g := unitaryGroupOf.scalarHom (indefiniteDiagonal (Fin 1) (Fin 1) ℂ) (star u) * g) <| by
      rw [Subgroup.coe_mul, Units.val_mul, unitaryGroupOf.val_scalarHom, det_mul, scalar_apply,
        det_diagonal, Finset.prod_const, Finset.card_univ, hμ, Unitary.coe_star]
      simp only [Fintype.card_sum, Fintype.card_unique, Nat.reduceAdd]
      linear_combination (star (u : ℂ) * u + 1) * Unitary.coe_star_mul_self u
  exact ⟨u, M, by rw [hM, ← mul_assoc, ← map_mul, Unitary.mul_star_self, map_one, one_mul]⟩

/-- `cayleyHom` followed by the quotient map onto `PU(1, 1)` is surjective. -/
theorem surjective_mk_cayleyHom :
    Function.Surjective fun M : SL(2, ℝ) =>
      (cayleyHom M : ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, M, rfl⟩ := exists_eq_scalarHom_mul_cayleyHom g
  refine ⟨M, ?_⟩
  have hu : unitaryGroupOf.scalarHom (indefiniteDiagonal (Fin 1) (Fin 1) ℂ) u ∈
      Subgroup.center (indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) := by
    rw [indefiniteUnitaryGroup.center_eq_range_scalarHom]
    exact ⟨u, rfl⟩
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hu, one_mul]

/-- `cayleyHom` followed by the quotient map onto `PU(1, 1)` is an open map. -/
theorem isOpenMap_mk_cayleyHom :
    IsOpenMap fun M : SL(2, ℝ) =>
      (cayleyHom M : ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) :=
  ((QuotientGroup.mk' _).comp cayleyHom).isOpenMap_of_sigmaCompact surjective_mk_cayleyHom
    (QuotientGroup.continuous_mk.comp continuous_cayleyHom)

/-- The isomorphism of topological groups `PSL(2, ℝ) ≃ₜ* PU(1, 1)` induced by conjugation by the
Cayley matrix, `[M] ↦ [C⁻¹ M C]`. -/
noncomputable def pslEquivProjectiveIndefiniteUnitaryGroup :
    PSL(2, ℝ) ≃ₜ* ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ :=
  (MulEquiv.ofBijective (QuotientGroup.lift _ _ ker_mk_comp_cayleyHom.ge)
    ⟨(QuotientGroup.injective_lift_iff _ _ _).2 ker_mk_comp_cayleyHom.symm, fun x => by
      obtain ⟨M, hM⟩ := surjective_mk_cayleyHom x
      refine ⟨M, ?_⟩
      rw [QuotientGroup.lift_mk, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      exact hM⟩).toContinuousMulEquiv fun s => by
    rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage, ← Set.preimage_comp]
    exact (IsOpenQuotientMap.mk surjective_mk_cayleyHom
      (QuotientGroup.continuous_mk.comp continuous_cayleyHom)
      isOpenMap_mk_cayleyHom).isQuotientMap.isOpen_preimage

/-- The isomorphism `PSL(2, ℝ) ≃ₜ* PU(1, 1)` sends the class of `M` to the class of
`cayleyHom M`. -/
@[simp]
theorem pslEquivProjectiveIndefiniteUnitaryGroup_mk (M : SL(2, ℝ)) :
    pslEquivProjectiveIndefiniteUnitaryGroup (M : PSL(2, ℝ)) =
      (cayleyHom M : ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) := by
  rw [pslEquivProjectiveIndefiniteUnitaryGroup, MulEquiv.toContinuousMulEquiv_apply]
  -- `MulEquiv.ofBijective f _` applies `f` (`MulEquiv.ofBijective_apply`, which `rw` cannot match
  -- here through the coercion of `MulEquiv`), and `QuotientGroup.lift_mk` computes `f`.
  refine (QuotientGroup.lift_mk (Subgroup.center SL(2, ℝ)) ker_mk_comp_cayleyHom.ge M).trans ?_
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply]

/-- `C⁻¹ M C` sends the vector `(1, (z - i) / (z + i))` to a multiple of
`(M • z + i, M • z - i)`. -/
theorem cayleyHom_mulVec_sumElim (M : SL(2, ℝ)) (z : ℍ) {w : Fin 1 → ℂ}
    (hw : w 0 = ((z : ℂ) - I) / (z + I)) :
    ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *ᵥ
        Sum.elim 1 w =
      (denom (SpecialLinearGroup.mapGL ℝ M) z / (z + I)) •
        Sum.elim (fun _ => ((M • z : ℍ) : ℂ) + I) (fun _ => ((M • z : ℍ) : ℂ) - I) := by
  -- `finSumFinEquiv` sends `Sum.inl 0` to `0` and `Sum.inr 0` to `1`
  have e0 : (finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) : Fin (1 + 1)) = 0 := (rfl)
  have e1 : (finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) : Fin (1 + 1)) = 1 := (rfl)
  have hz : (z : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hden : denom (SpecialLinearGroup.mapGL ℝ M) z = ((M 1 0 : ℝ) : ℂ) * z + (M 1 1 : ℝ) := by
    simp only [denom, Fin.isValue, SpecialLinearGroup.mapGL_coe_matrix, Algebra.algebraMap_self,
      SpecialLinearGroup.map_id, MonoidHom.id_apply]
  have hd : ((M 1 0 : ℝ) : ℂ) * z + (M 1 1 : ℝ) ≠ 0 := hden ▸ denom_ne_zero _ z
  rw [hden, coe_cayleyHom_apply, coe_cayleyMatrix_inv, coe_cayleyMatrix, ← mulVec_mulVec,
    ← mulVec_mulVec, coe_specialLinearGroup_apply]
  ext (i | i)
  all_goals
    rw [Unique.eq_default i]
    simp only [mulVec, dotProduct, scalar_apply, Fin.default_eq_zero, Fin.isValue,
      Matrix.smul_apply, smul_eq_mul, Nat.reduceAdd, reindex_apply, Equiv.symm_symm, map_apply,
      submatrix_apply, Fintype.sum_sum_type, Finset.univ_unique, Sum.elim_inl, Pi.one_apply,
      mul_one, Finset.sum_singleton, Sum.elim_inr, hw, fromBlocks_apply₁₁, fromBlocks_apply₁₂, e0,
      diagonal_apply_eq, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, neg_mul, e1,
      one_apply_eq, one_mul, mul_neg, Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply,
      Finset.sum_neg_distrib]
    field_simp
    ring_nf
    simp only [I_sq]
    have hd' : (z : ℂ) * (M 1 0 : ℝ) + (M 1 1 : ℝ) ≠ 0 := by rwa [mul_comm]
    field_simp
    ring

/-- `cayleyHom M` acts on the unit disc as `M` acts on the upper half-plane, through
`z ↦ (z - i) / (z + i)`. -/
theorem ballMap_cayleyHom_apply_zero (M : SL(2, ℝ)) (z : ℍ) {w : EuclideanSpace ℂ (Fin 1)}
    (hw : w 0 = ((z : ℂ) - I) / (z + I)) :
    GeneralLinearGroup.ballMap (cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) w 0 =
      (((M • z : ℍ) : ℂ) - I) / ((M • z : ℍ) + I) := by
  rw [GeneralLinearGroup.ballMap_apply, GeneralLinearGroup.ballMapDenom_def,
    cayleyHom_mulVec_sumElim M z hw]
  simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
  exact mul_div_mul_left _ _
    (div_ne_zero (denom_ne_zero _ z) (add_I_ne_zero_of_im_nonneg z.im_pos.le))

/-- **Intertwining.** If `h ∈ U(1, 1)` represents the image of `g ∈ PSL(2, ℝ)` in `PU(1, 1)`,
then `h` sends the point `(z - i) / (z + i)` of the unit disc to `(g • z - i) / (g • z + i)`. -/
theorem ballMap_apply_zero_of_mk_eq {g : PSL(2, ℝ)}
    {h : indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ}
    (hh : (h : ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) =
      pslEquivProjectiveIndefiniteUnitaryGroup g)
    (z : ℍ) {w : EuclideanSpace ℂ (Fin 1)} (hw : w 0 = ((z : ℂ) - I) / (z + I)) :
    GeneralLinearGroup.ballMap (h : GL (Fin 1 ⊕ Fin 1) ℂ) w 0 =
      (((g • z : ℍ) : ℂ) - I) / ((g • z : ℍ) + I) := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pslEquivProjectiveIndefiniteUnitaryGroup_mk] at hh
  have hwb : w ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sqrt_sq (norm_nonneg _), hw]
    exact (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg z.im_pos.le)).mpr z.im_pos
  rw [indefiniteUnitaryGroup.eqOn_ballMap_ball_iff.mpr hh hwb,
    ballMap_cayleyHom_apply_zero M z hw, pslMk_smul]

/-- **Intertwining through the Cayley transform.** If `h ∈ U(1, 1)` represents the image of
`g ∈ PSL(2, ℝ)` in `PU(1, 1)` and `z = i (1 + w) / (1 - w)`, then the Cayley transform of the
image of `w` under `h` is `g • z`. -/
theorem I_mul_one_add_ballMap_div_one_sub_ballMap {g : PSL(2, ℝ)}
    {h : indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ}
    (hh : (h : ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) =
      pslEquivProjectiveIndefiniteUnitaryGroup g)
    (z : ℍ) {w : EuclideanSpace ℂ (Fin 1)} (hz : (z : ℂ) = I * (1 + w 0) / (1 - w 0)) :
    I * (1 + GeneralLinearGroup.ballMap (h : GL (Fin 1 ⊕ Fin 1) ℂ) w 0) /
        (1 - GeneralLinearGroup.ballMap (h : GL (Fin 1 ⊕ Fin 1) ℂ) w 0) = ((g • z : ℍ) : ℂ) := by
  have hw1 : w 0 ≠ 1 := by
    rintro h1
    have h0 : (z : ℂ).im = 0 := by rw [hz, h1, sub_self, div_zero, zero_im]
    exact z.im_pos.ne' h0
  rw [ballMap_apply_zero_of_mk_eq hh z
      (by rw [hz, sub_I_div_add_I_I_mul_one_add_div_one_sub hw1]),
    I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg (g • z).im_pos.le)]

/-- The image under `cayleyHom` of `[[0, -1], [1, 0]]` is `i • diag(1, -1)`. -/
theorem coe_cayleyHom_eq_I_smul_indefiniteDiagonal {M : SL(2, ℝ)}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0]) :
    ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      I • indefiniteDiagonal (Fin 1) (Fin 1) ℂ := by
  have e0 : (finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) : Fin (1 + 1)) = 0 := (rfl)
  have e1 : (finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) : Fin (1 + 1)) = 1 := (rfl)
  rw [coe_cayleyHom_apply, coe_cayleyMatrix_inv, coe_cayleyMatrix, hM]
  ext (i | i) (j | j)
  all_goals
    rw [Unique.eq_default i, Unique.eq_default j]
    simp only [scalar_apply, Nat.reduceAdd, reindex_apply, Equiv.symm_symm, Algebra.smul_mul_assoc,
      Fin.default_eq_zero, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply, map_apply,
      submatrix_apply, of_apply, cons_val', cons_val_fin_one, Fintype.sum_sum_type,
      Finset.univ_unique, fromBlocks_apply₁₁, Finset.sum_singleton, diagonal_apply_eq, e0,
      cons_val_zero, neg_mul, fromBlocks_apply₁₂, one_apply_eq, e1, cons_val_one, one_mul,
      smul_eq_mul, ofReal_zero, mul_zero, neg_zero, ofReal_one, zero_add, mul_one,
      fromBlocks_apply₂₁, ofReal_neg, mul_neg, neg_neg, add_zero, indefiniteDiagonal, Sum.elim_inl,
      fromBlocks_apply₂₂, Matrix.neg_apply, Finset.sum_neg_distrib, add_neg_cancel, ne_eq,
      reduceCtorEq, not_false_eq_true, diagonal_apply_ne, neg_add_cancel, Sum.elim_inr]
  all_goals ring_nf

/-- The image under `cayleyHom` of `[[0, -1], [1, 0]]`, which acts on the upper half-plane
by `z ↦ -1 / z`, acts on the unit disc by `w ↦ -w`. -/
theorem ballMap_cayleyHom_eq_neg {M : SL(2, ℝ)}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0]) (w : EuclideanSpace ℂ (Fin 1)) :
    GeneralLinearGroup.ballMap (cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) w = -w := by
  ext i
  rw [GeneralLinearGroup.ballMap_apply, GeneralLinearGroup.ballMapDenom_def,
    coe_cayleyHom_eq_I_smul_indefiniteDiagonal hM]
  simp only [mulVec, dotProduct, indefiniteDiagonal, Unique.eq_default i, Fin.default_eq_zero,
    Fin.isValue, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Finset.univ_unique, ne_eq,
    reduceCtorEq, not_false_eq_true, diagonal_apply_ne, mul_zero, Sum.elim_inl, Pi.one_apply,
    mul_one, Finset.sum_const_zero, Sum.elim_inr, Finset.sum_singleton, diagonal_apply_eq, mul_neg,
    neg_mul, zero_add, zero_mul, add_zero, div_I, neg_neg, PiLp.neg_apply]
  linear_combination w 0 * I_sq

end TauCeti.Matrix
