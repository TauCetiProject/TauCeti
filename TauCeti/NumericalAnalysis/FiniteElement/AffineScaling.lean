/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
import Mathlib.Analysis.Calculus.FDeriv.Affine
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.BallBound
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine scaling between the reference simplex and a cell

A cell of a simplicial mesh of `ℝⁿ` is an `n`-simplex `K` of `EuclideanSpace ℝ (Fin n)`. Its cell
map `F_K x = J_K x + v₀` carries the reference simplex `K̂ = TauCeti.fullSimplex n` onto the closed
cell. This file collects the facts with which estimates are transferred between `K̂` and `K`:

* `Affine.Simplex.cellJacobian K`, the Jacobian `J_K`, the linear part of the cell map, as a
  continuous linear equivalence of `ℝⁿ`, so that the cell map is `‖J_K‖`-Lipschitz
  (`Affine.Simplex.lipschitzWith_cellMap`) and `‖J_K⁻¹‖`-antilipschitz
  (`Affine.Simplex.antilipschitzWith_cellMap`);
* the bounds `‖J_K‖ ≤ n h_K` (`Affine.Simplex.norm_cellJacobian_le`) and
  `‖J_K⁻¹‖ ≤ 4 diam K̂ / ρ_K` (`Affine.Simplex.norm_cellJacobian_symm_le`), where `h_K` is the
  diameter of the cell and `ρ_K` that of its inscribed ball, and the resulting two-sided bounds
  `(ρ_K / (4 diam K̂))ⁿ ≤ |det J_K| ≤ (n h_K)ⁿ` on its determinant, and the growth bound
  `μH[s](F_K t) ≤ (n h_K)ˢ μH[s](t)` for Hausdorff measures
  (`Affine.Simplex.hausdorffMeasure_cellMap_image_le`);
* the change of variables `‖g ∘ F_K‖_{Lᵖ(K̂)} = |det J_K|^(-1/p) ‖g‖_{Lᵖ(K)}` for every function
  `g` (`Affine.Simplex.eLpNorm_comp_cellMap`), its inverse form, and the corresponding formula
  `∫_K g = |det J_K| ∫_K̂ g ∘ F_K` (`Affine.Simplex.setIntegral_closedInterior_eq`);
* the change of variables for surface integrals over a simplex of any codimension
  (`Affine.Simplex.setIntegral_euclideanHausdorffMeasure_closedInterior`);
* the comparison of iterated derivatives, `‖Dⁱ(v ∘ F_K)(x)‖ ≤ ‖J_K‖ⁱ ‖Dⁱ v (F_K x)‖` and
  `‖Dⁱ v (F_K x)‖ ≤ ‖J_K⁻¹‖ⁱ ‖Dⁱ(v ∘ F_K)(x)‖`, for every function `v`.

Under shape regularity `h_K ≤ σ ρ_K` the Jacobian bounds give `‖J_K‖ ≲ h_K`, `‖J_K⁻¹‖ ≲ h_K⁻¹`
and `|det J_K| ≈ h_Kⁿ`, with constants depending only on `n` and `σ`
(`Affine.Simplex.norm_cellJacobian_symm_le_of_cellDiam_le`,
`Affine.Simplex.cellDiam_pow_le_mul_abs_det_cellJacobian`,
`Affine.Simplex.inv_abs_det_cellJacobian_le`). This is how local estimates
on the reference simplex become estimates on a cell with explicit powers of `h_K`.

The size `|K| ^ (1 / n)` of a cell (`Affine.Simplex.cellSize`) is then comparable to its diameter
(`Affine.Simplex.exists_cellSize_le_and_cellDiam_le`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Lemma 11.1 and Lemma 11.7.
* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, North-Holland, 1978,
  Theorem 3.1.2 and Theorem 3.1.3.
-/

public section

open Metric Set MeasureTheory TauCeti
open scoped ENNReal

namespace Affine.Simplex

variable {n : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)

/-- The Jacobian `J_K` of an `n`-simplex `K` of `ℝⁿ`: the linear part of its cell map, which is
bijective because the simplex spans the space, as a continuous linear equivalence. -/
noncomputable def cellJacobian : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofBijective K.cellMap.linear <| K.cellMap.linear_bijective_iff.2 <|
    K.cellMap_bijective <| K.affineSpan_eq_top (finrank_euclideanSpace_fin)).toContinuousLinearEquiv

@[simp]
theorem cellJacobian_apply (x : EuclideanSpace ℝ (Fin n)) :
    K.cellJacobian x = K.cellMap.linear x := by
  simp [cellJacobian]

/-- The cell map is the Jacobian followed by the translation by the vertex `v₀`. -/
theorem cellMap_eq_cellJacobian_add (x : EuclideanSpace ℝ (Fin n)) :
    K.cellMap x = K.cellJacobian x + K.points 0 := by
  rw [cellJacobian_apply, cellMap_linear_apply, cellMap_apply, vadd_eq_add]

/-- The inverse of the cell map is `y ↦ J_K⁻¹ (y - v₀)`. -/
theorem cellMap_cellJacobian_symm_sub (y : EuclideanSpace ℝ (Fin n)) :
    K.cellMap (K.cellJacobian.symm (y - K.points 0)) = y := by
  rw [cellMap_eq_cellJacobian_add, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

/-- The cell map is the Jacobian followed by the translation by the vertex `v₀`. -/
theorem coe_cellMap_eq_comp :
    ⇑K.cellMap = (· + K.points 0) ∘ K.cellJacobian :=
  funext K.cellMap_eq_cellJacobian_add

/-- The cell map sends the open reference simplex into the open cell. -/
theorem mapsTo_cellMap_cellOpen :
    MapsTo K.cellMap (TauCeti.refSimplex n).cellOpen K.cellOpen := by
  rw [coe_cellOpen, coe_cellOpen, closedInterior_refSimplex]
  exact (K.cellMap.isOpenMap K.cellMap.continuous_of_finiteDimensional
    (K.cellMap_bijective (K.affineSpan_eq_top finrank_euclideanSpace_fin)).surjective)
    |>.mapsTo_interior (K.cellMap_image_fullSimplex ▸ mapsTo_image _ _)

/-- The cell map is `‖J_K‖`-Lipschitz. -/
theorem lipschitzWith_cellMap :
    LipschitzWith ‖(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊
      K.cellMap :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [cellMap_eq_cellJacobian_add] using K.cellJacobian.lipschitzWith.dist_le_mul x y

/-- The cell map is `‖J_K⁻¹‖`-antilipschitz. -/
theorem antilipschitzWith_cellMap :
    AntilipschitzWith
      ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊
      K.cellMap :=
  AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    simpa [cellMap_eq_cellJacobian_add] using K.cellJacobian.antilipschitzWith.le_mul_dist x y

/-- A function is `Cᵏ` iff its composition with the cell map is. -/
theorem contDiff_comp_cellMap_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : EuclideanSpace ℝ (Fin n) → F} {k : WithTop ℕ∞} :
    ContDiff ℝ k (v ∘ K.cellMap) ↔ ContDiff ℝ k v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv : v = (v ∘ K.cellMap) ∘ fun y ↦ K.cellJacobian.symm (y - K.points 0) :=
      funext fun y ↦ by rw [Function.comp_apply, Function.comp_apply, cellMap_cellJacobian_symm_sub]
    rw [hv]
    exact h.comp (K.cellJacobian.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  · rw [coe_cellMap_eq_comp]
    exact h.comp ((contDiff_id.add contDiff_const).comp K.cellJacobian.contDiff)

/-- The reference simplex is the preimage of the closed cell under the cell map. -/
theorem preimage_cellMap_closedInterior : K.cellMap ⁻¹' K.closedInterior = fullSimplex n := by
  rw [← K.cellMap_image_fullSimplex, K.cellMap_injective.preimage_image]

/-- **Jacobian bound.** `‖J_K‖ ≤ n h_K`: the columns `vᵢ₊₁ - v₀` of the Jacobian are edges of the
cell, of length at most its diameter. -/
theorem norm_cellJacobian_le :
    ‖(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      n * K.cellDiam := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [K.cellDiam_nonneg]) fun x ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe, cellJacobian_apply, cellMap_linear_apply]
  calc ‖∑ i, x i • (K.points i.succ -ᵥ K.points 0)‖
      ≤ ∑ i : Fin n, ‖x i • (K.points i.succ -ᵥ K.points 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, K.cellDiam * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, ← dist_eq_norm_vsub, mul_comm]
        exact mul_le_mul
          (K.dist_le_cellDiam (K.point_mem_closedInterior _) (K.point_mem_closedInterior _))
          (PiLp.norm_apply_le x i) (norm_nonneg _) K.cellDiam_nonneg
    _ = n * K.cellDiam * ‖x‖ := by simp [mul_assoc]

/-- The cell map enlarges `s`-dimensional Hausdorff measure by at most `(n h_K) ^ s`, since it is
`‖J_K‖`-Lipschitz with `‖J_K‖ ≤ n h_K`. -/
theorem hausdorffMeasure_cellMap_image_le {s : ℝ} (hs : 0 ≤ s)
    (t : Set (EuclideanSpace ℝ (Fin n))) :
    μH[s] (K.cellMap '' t) ≤ ENNReal.ofReal ((n * K.cellDiam) ^ s) * μH[s] t := by
  refine (K.lipschitzWith_cellMap.hausdorffMeasure_image_le hs t).trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
    (by simpa using K.norm_cellJacobian_le) hs)

/-- **Bound on the inverse Jacobian.** `‖J_K⁻¹‖ ≤ 4 diam K̂ / ρ_K`: the inverse of the cell map
carries the closed inscribed ball of the cell, of radius `ρ_K / 2`, into the reference simplex
`K̂`, whose points have norm at most `diam K̂`. Ciarlet's Theorem 3.1.3 has the constant `1` in
place of `4`; only the scaling in `ρ_K` matters for the estimates transferred by the cell map. -/
theorem norm_cellJacobian_symm_le [NeZero n] :
    ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      4 * diam (fullSimplex n) / K.cellInball := by
  have hr := K.inradius_pos
  have hball : closedBall K.incenter K.inradius ⊆ K.closedInterior := by
    rw [← closure_ball _ hr.ne']
    exact closure_minimal
      (K.ball_subset_and_starConvex (K.affineSpan_eq_top finrank_euclideanSpace_fin)).1
      K.isClosed_closedInterior
  -- `J_K⁻¹` maps the closed ball of radius `ρ_K / 2` about `c - v₀` into `K̂`.
  have h := ContinuousLinearMap.opNorm_le_of_forall_mem_closedBall_norm_apply_le
    (f := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (d := K.incenter - K.points 0) (A := diam (fullSimplex n)) hr fun w hw ↦ by
      have hw' : w + K.points 0 ∈ closedBall K.incenter K.inradius := by
        rw [mem_closedBall, dist_eq_norm] at hw ⊢
        rwa [show w + K.points 0 - K.incenter = w - (K.incenter - K.points 0) by abel]
      obtain ⟨z, hz, hzw⟩ := K.cellMap_image_fullSimplex ▸ hball hw'
      have hJz : K.cellJacobian.symm w = z := (ContinuousLinearEquiv.symm_apply_eq _).2
        (add_right_cancel (hzw.symm.trans (K.cellMap_eq_cellJacobian_add z)))
      rw [ContinuousLinearEquiv.coe_coe, hJz, ← dist_zero_right]
      exact dist_le_diam_of_mem (isCompact_fullSimplex n).isBounded hz (zero_mem_fullSimplex n)
  refine h.trans_eq ?_
  rw [cellInball_def]
  field_simp
  ring

/-- **Determinant bound.** `|det J_K| ≤ (n h_K)ⁿ`. -/
theorem abs_det_cellJacobian_le :
    |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ≤
      (n * K.cellDiam) ^ n := by
  refine ((Real.norm_eq_abs _).ge.trans (ContinuousLinearMap.norm_det_le_opNorm_pow _)).trans ?_
  rw [finrank_euclideanSpace_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) K.norm_cellJacobian_le n

/-- **Lower determinant bound.** `(ρ_K / (4 diam K̂))ⁿ ≤ |det J_K|`. -/
theorem div_pow_le_abs_det_cellJacobian [NeZero n] :
    (K.cellInball / (4 * diam (fullSimplex n))) ^ n ≤
      |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| := by
  have h := ContinuousLinearMap.inv_pow_le_abs_det_of_comp_eq_id
    (f := (K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (ContinuousLinearMap.ext fun x ↦ by simp) K.norm_cellJacobian_symm_le
  rwa [finrank_euclideanSpace_fin, ← inv_pow, inv_div] at h

/-- The determinant of the Jacobian of a cell has positive absolute value. -/
theorem abs_det_cellJacobian_pos :
    0 < |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| :=
  abs_pos.2 (LinearEquiv.isUnit_det' K.cellJacobian.toLinearEquiv).ne_zero

/-- **Inverse Jacobian bound under shape regularity.** If `h_K ≤ σ ρ_K`, then
`‖J_K⁻¹‖ ≤ 4 diam K̂ σ / h_K`. -/
theorem norm_cellJacobian_symm_le_of_cellDiam_le [NeZero n] {σ : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) :
    ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      4 * diam (fullSimplex n) * σ / K.cellDiam := by
  have hρ := K.cellInball_pos
  refine K.norm_cellJacobian_symm_le.trans ?_
  rw [div_le_div_iff₀ hρ K.cellDiam_pos]
  calc 4 * diam (fullSimplex n) * K.cellDiam
      ≤ 4 * diam (fullSimplex n) * (σ * K.cellInball) :=
        mul_le_mul_of_nonneg_left hK (by positivity [diam_nonneg (s := fullSimplex n)])
    _ = 4 * diam (fullSimplex n) * σ * K.cellInball := by ring

/-- **Lower determinant bound under shape regularity.** If `h_K ≤ σ ρ_K`, then
`h_Kⁿ ≤ (4 diam K̂ σ)ⁿ |det J_K|`. -/
theorem cellDiam_pow_le_mul_abs_det_cellJacobian [NeZero n] {σ : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) :
    K.cellDiam ^ n ≤ (4 * diam (fullSimplex n) * σ) ^ n *
      |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| := by
  have hδ := diam_fullSimplex_pos n
  have hσ := K.pos_of_cellDiam_le_mul_cellInball hK
  calc K.cellDiam ^ n ≤ (σ * K.cellInball) ^ n := pow_le_pow_left₀ K.cellDiam_nonneg hK n
    _ = (4 * diam (fullSimplex n) * σ) ^ n * (K.cellInball / (4 * diam (fullSimplex n))) ^ n := by
        rw [← mul_pow]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left K.div_pow_le_abs_det_cellJacobian
        (pow_nonneg (by positivity) n)

/-- **Inverse determinant bound under shape regularity.** If `h_K ≤ σ ρ_K`, then
`|det J_K|⁻¹ ≤ (4 diam K̂ σ)ⁿ / h_Kⁿ`. -/
theorem inv_abs_det_cellJacobian_le [NeZero n] {σ : ℝ} (hK : K.cellDiam ≤ σ * K.cellInball) :
    |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|⁻¹ ≤
      (4 * diam (fullSimplex n) * σ) ^ n / K.cellDiam ^ n := by
  have hc : 0 < 4 * diam (fullSimplex n) * σ :=
    mul_pos (mul_pos four_pos (diam_fullSimplex_pos n)) (K.pos_of_cellDiam_le_mul_cellInball hK)
  rw [inv_le_comm₀ K.abs_det_cellJacobian_pos (div_pos (pow_pos hc n) (pow_pos K.cellDiam_pos n)),
    inv_div, div_le_iff₀' (pow_pos hc n)]
  exact K.cellDiam_pow_le_mul_abs_det_cellJacobian hK

/-- On a shape-regular cell of dimension `m + 1`, the ratio of the upper facet scaling
factor `‖J_K‖ ^ m` to the volume scaling factor `|det J_K|` is bounded by a constant
depending on `m` and `σ` times the inverse cell diameter. -/
theorem pow_norm_cellJacobian_mul_inv_abs_det_le {m : ℕ}
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) {σ : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) :
    ‖K.cellJacobian.toContinuousLinearMap‖ ^ m * |K.cellJacobian.toContinuousLinearMap.det|⁻¹ ≤
      ((m + 1 : ℕ) : ℝ) ^ m * (4 * diam (fullSimplex (m + 1)) * |σ|) ^ (m + 1) * K.cellDiam⁻¹ := by
  calc
    _ ≤ (((m + 1 : ℕ) : ℝ) * K.cellDiam) ^ m *
        ((4 * diam (fullSimplex (m + 1)) * |σ|) ^ (m + 1) / K.cellDiam ^ (m + 1)) := by
          refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) K.norm_cellJacobian_le _) ?_
            (by positivity) (by positivity [K.cellDiam_nonneg])
          rw [abs_of_pos (K.pos_of_cellDiam_le_mul_cellInball hK)]
          exact K.inv_abs_det_cellJacobian_le hK
    _ = _ := by
      rw [mul_pow, pow_succ K.cellDiam]
      field_simp [K.cellDiam_pos.ne']

/-- **Change of variables on a cell.** For every function `g` on `ℝⁿ`, the `Lᵖ` seminorm of
`g ∘ F_K` on the reference simplex is `|det J_K|^(-1/p)` times the `Lᵖ` seminorm of `g` on the
closed cell. -/
theorem eLpNorm_comp_cellMap {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (g : EuclideanSpace ℝ (Fin n) → G) (p : ℝ≥0∞) :
    eLpNorm (g ∘ K.cellMap) p (volume.restrict (fullSimplex n)) =
      ENNReal.ofReal |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).det⁻¹| ^ (1 / p).toReal *
        eLpNorm g p (volume.restrict K.closedInterior) := by
  have htr := (measurePreserving_add_right volume (K.points 0)).eLpNorm_comp_restrict_preimage
    (Homeomorph.addRight (K.points 0)).measurableEmbedding g p K.closedInterior
  -- Write `F_K = (· + v₀) ∘ J_K` and change variables in the two factors in turn.
  rw [← K.preimage_cellMap_closedInterior, coe_cellMap_eq_comp, ← Function.comp_assoc,
    preimage_comp, Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage, htr]
  simp only [ContinuousLinearMap.det, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]

/-- **Change of variables on a cell**, inverse form: for every function `g` on `ℝⁿ`, the `Lᵖ`
seminorm of `g` on the closed cell is `|det J_K|^(1/p)` times the `Lᵖ` seminorm of `g ∘ F_K` on the
reference simplex. -/
theorem eLpNorm_restrict_closedInterior_eq {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (g : EuclideanSpace ℝ (Fin n) → G) (p : ℝ≥0∞) :
    eLpNorm g p (volume.restrict K.closedInterior) =
      ENNReal.ofReal |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).det| ^ (1 / p).toReal *
        eLpNorm (g ∘ K.cellMap) p (volume.restrict (fullSimplex n)) := by
  have hdet : (K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' K.cellJacobian.toLinearEquiv).ne_zero
  have h1 : ENNReal.ofReal |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).det| ^ (1 / p).toReal *
      ENNReal.ofReal |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).det⁻¹| ^ (1 / p).toReal = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← abs_mul, mul_inv_cancel₀ hdet]
    simp
  rw [eLpNorm_comp_cellMap, ← mul_assoc, h1, one_mul]

/-- **Change of variables on a cell** for integrals: for every function `g` on `ℝⁿ`, the integral of
`g` over the closed cell is `|det J_K|` times the integral of `g ∘ F_K` over the reference
simplex. -/
theorem setIntegral_closedInterior_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : EuclideanSpace ℝ (Fin n) → G) :
    ∫ y in K.closedInterior, g y =
      |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| •
        ∫ x in fullSimplex n, g (K.cellMap x) := by
  have hmap : ⇑K.cellMap = fun x ↦ K.points 0 + K.cellJacobian x :=
    funext fun x ↦ by rw [cellMap_eq_cellJacobian_add, add_comm]
  rw [← K.cellMap_image_fullSimplex, hmap, ← integral_smul]
  exact LinearMap.integral_image_affine (K.cellJacobian.toLinearEquiv : _ →ₗ[ℝ] _) (K.points 0) g
    (fullSimplex n) volume

/-- Composing with the cell map is translating by `v₀`, then composing with the Jacobian. -/
theorem comp_cellJacobian_eq_comp_cellMap {F : Type*} (v : EuclideanSpace ℝ (Fin n) → F) :
    (fun z ↦ v (z + K.points 0)) ∘ K.cellJacobian = v ∘ K.cellMap :=
  funext fun x ↦ by simp [cellMap_eq_cellJacobian_add]

/-- The `i`-th derivative of `v ∘ F_K` at `x` is bounded by `‖J_K‖ⁱ` times the `i`-th derivative of
`v` at `F_K x`. No differentiability of `v` is needed. -/
theorem norm_iteratedFDeriv_comp_cellMap_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (v ∘ K.cellMap) x‖ ≤
      ‖(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ i *
        ‖iteratedFDeriv ℝ i v (K.cellMap x)‖ := by
  have h := K.cellJacobian.norm_iteratedFDeriv_comp_right_le (fun z ↦ v (z + K.points 0)) x i
  rwa [K.comp_cellJacobian_eq_comp_cellMap, iteratedFDeriv_comp_add_right,
    ← cellMap_eq_cellJacobian_add] at h

/-- The `i`-th derivative of `v` at `F_K x` is bounded by `‖J_K⁻¹‖ⁱ` times the `i`-th derivative of
`v ∘ F_K` at `x`. No differentiability of `v` is needed. -/
theorem norm_iteratedFDeriv_le_pow_mul_norm_iteratedFDeriv_comp_cellMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    ‖iteratedFDeriv ℝ i v (K.cellMap x)‖ ≤
      ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ i *
        ‖iteratedFDeriv ℝ i (v ∘ K.cellMap) x‖ := by
  have h := K.cellJacobian.norm_iteratedFDeriv_le_pow_mul_norm_iteratedFDeriv_comp_right
    (fun z ↦ v (z + K.points 0)) x i
  rwa [K.comp_cellJacobian_eq_comp_cellMap, iteratedFDeriv_comp_add_right,
    ← cellMap_eq_cellJacobian_add] at h

/-- The volume of a cell is `|det J_K|` times the volume of the reference simplex. -/
theorem measureReal_closedInterior_eq :
    volume.real K.closedInterior =
      |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| *
        volume.real (fullSimplex n) := by
  simpa using K.setIntegral_closedInterior_eq fun _ ↦ (1 : ℝ)

/-- The size `|K| ^ (1 / n)` of an `n`-simplex `K` of `ℝⁿ`. Under shape regularity it is comparable
to the diameter (`Affine.Simplex.exists_cellSize_le_and_cellDiam_le`); unlike the diameter, it is
divided by `2 ^ (1 / n)` by every bisection of the cell. -/
noncomputable def cellSize : ℝ :=
  volume.real K.closedInterior ^ (n : ℝ)⁻¹

theorem cellSize_def : K.cellSize = volume.real K.closedInterior ^ (n : ℝ)⁻¹ :=
  (rfl)

/-- The size of a cell is positive. -/
theorem cellSize_pos : 0 < K.cellSize := by
  refine Real.rpow_pos_of_pos ?_ _
  rw [measureReal_closedInterior_eq]
  exact mul_pos K.abs_det_cellJacobian_pos (ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior _ (nonempty_interior_fullSimplex n)).ne'
    (isCompact_fullSimplex n).measure_lt_top.ne)

/-- The size of a cell is nonnegative. -/
theorem cellSize_nonneg : 0 ≤ K.cellSize :=
  K.cellSize_pos.le

/-- The `n`-th power of the size of an `n`-simplex of `ℝⁿ` is its volume. -/
@[simp]
theorem cellSize_pow : K.cellSize ^ n = volume.real K.closedInterior := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- In dimension zero the simplex is the whole space, a point of volume one.
    simp [volume_euclideanSpace_eq_dirac, Subsingleton.elim (K.points 0) 0]
  · exact Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'

/-- **Size and diameter of a cell are comparable.** For every real `σ` there is `C ≥ 0` such that
`|K| ^ (1 / n) ≤ C h_K` and `h_K ≤ C |K| ^ (1 / n)` for every `n`-simplex `K` of `ℝⁿ`, `n ≥ 1`, with
`h_K ≤ σ ρ_K`. -/
theorem exists_cellSize_le_and_cellDiam_le (n : ℕ) [NeZero n] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      K.cellDiam ≤ σ * K.cellInball →
        K.cellSize ≤ C * K.cellDiam ∧ K.cellDiam ≤ C * K.cellSize := by
  have hn : n ≠ 0 := NeZero.ne n
  set V := volume.real (fullSimplex n)
  have hV : 0 < V := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior _ (nonempty_interior_fullSimplex n)).ne'
    (isCompact_fullSimplex n).measure_lt_top.ne
  -- The `n`-th root `t` of the volume of the reference simplex.
  set t := V ^ (n : ℝ)⁻¹
  have _ : 0 < t := Real.rpow_pos_of_pos hV _
  have htn : t ^ n = V := Real.rpow_inv_natCast_pow hV.le hn
  set c := 4 * diam (fullSimplex n) * |σ|
  have _ : 0 ≤ c := by positivity [diam_nonneg (s := fullSimplex n)]
  refine ⟨max (n * t) (c / t), by positivity, fun K hK ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) K.cellDiam_nonneg)
    refine le_of_pow_le_pow_left₀ hn (by positivity [K.cellDiam_nonneg]) ?_
    rw [cellSize_pow, measureReal_closedInterior_eq, mul_right_comm, mul_pow, htn]
    exact mul_le_mul_of_nonneg_right K.abs_det_cellJacobian_le hV.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) K.cellSize_nonneg)
    refine le_of_pow_le_pow_left₀ hn (by positivity [K.cellSize_nonneg]) ?_
    rw [mul_pow, cellSize_pow, measureReal_closedInterior_eq, div_pow, htn, div_mul_eq_mul_div,
      mul_comm |_| V, mul_left_comm, mul_div_cancel_left₀ _ hV.ne']
    have h := K.cellDiam_pow_le_mul_abs_det_cellJacobian hK
    rwa [← abs_of_pos (K.pos_of_cellDiam_le_mul_cellInball hK)] at h

/-- **Change of variables from the reference simplex**, for surface integrals: the integral over a
closed `n`-simplex in a Euclidean space of any dimension is the Jacobian of the map from the
reference simplex times the integral of the composition. -/
theorem setIntegral_euclideanHausdorffMeasure_closedInterior {ι G : Type*} [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    (g : EuclideanSpace ℝ ι → G) :
    ∫ x in K.closedInterior, g x ∂μHE[n] =
      K.cellMap.linear.normDet • ∫ x in fullSimplex n, g (K.cellMap x) := by
  obtain ⟨L, hL⟩ := K.cellMap.lipschitzWith_of_finiteDimensional
  let F : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] EuclideanSpace ℝ ι :=
    ⟨K.cellMap, K.cellMap.continuous_of_finiteDimensional⟩
  have hderiv (x : EuclideanSpace ℝ (Fin n)) :
      (fderiv ℝ K.cellMap x).toLinearMap.normDet = K.cellMap.linear.normDet :=
    congrArg (fun T ↦ T.toLinearMap.normDet) (F.fderiv (x := x))
  have h := hL.integral_image_eq_integral_normDet_fderiv_smul
    (isClosed_fullSimplex n).measurableSet K.cellMap_injective.injOn g
  simpa only [finrank_euclideanSpace_fin, K.cellMap_image_fullSimplex, hderiv,
    integral_smul] using h

end Affine.Simplex
