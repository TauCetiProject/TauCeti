/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.BallBound
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.FullSimplex
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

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
* the bound `ρ_K⁻¹` on the gradients of the barycentric coordinates
  (`Affine.Simplex.norm_linear_coord_le`), and the resulting bound on the gradient of a quadratic
  form in them (`Affine.Simplex.norm_gradient_le_of_eqOn_sum_coord_mul_coord`);
* the change of variables `‖g ∘ F_K‖_{Lᵖ(K̂)} = |det J_K|^(-1/p) ‖g‖_{Lᵖ(K)}` for every function
  `g` (`Affine.Simplex.eLpNorm_comp_cellMap`), its inverse form, and the corresponding formula
  `∫_K g = |det J_K| ∫_K̂ g ∘ F_K` (`Affine.Simplex.setIntegral_closedInterior_eq`), with the lower
  bound `∫_K λₐ λ_b ≥ m |K|` for products of barycentric coordinates, where `m > 0` depends only on
  `n` (`Affine.Simplex.exists_mul_volume_le_setIntegral_coord_mul_coord`);
* the change of variables for surface integrals over a simplex of any codimension
  (`Affine.Simplex.setIntegral_euclideanHausdorffMeasure_closedInterior`);
* the comparison of iterated derivatives, `‖Dⁱ(v ∘ F_K)(x)‖ ≤ ‖J_K‖ⁱ ‖Dⁱ v (F_K x)‖` and
  `‖Dⁱ v (F_K x)‖ ≤ ‖J_K⁻¹‖ⁱ ‖Dⁱ(v ∘ F_K)(x)‖`, for every function `v`;
* the contravariant pullback `J_K⁻¹ (u ∘ F_K)` of a vector field, with its derivative
  `J_K⁻¹ ∘ Du(F_K x) ∘ J_K` (`Affine.Simplex.fderiv_cellJacobian_symm_comp_cellMap`) and the bound
  of the integral over `K̂` of its norm plus that of its pointwise Fréchet derivative
  (`Affine.Simplex.setIntegral_norm_add_norm_fderiv_cellJacobian_symm_comp_cellMap_le`).

Under shape regularity `h_K ≤ σ ρ_K` the Jacobian bounds give `‖J_K‖ ≲ h_K`, `‖J_K⁻¹‖ ≲ h_K⁻¹`
and `|det J_K| ≈ h_Kⁿ`, with constants depending only on `n` and `σ`
(`Affine.Simplex.norm_cellJacobian_symm_le_of_cellDiam_le`,
`Affine.Simplex.norm_cellJacobian_mul_norm_symm_le`,
`Affine.Simplex.cellDiam_pow_le_mul_abs_det_cellJacobian`,
`Affine.Simplex.inv_abs_det_cellJacobian_le`). The values of a linear map on spanning edges of the
cell then control `h_K` times its norm
(`Affine.Simplex.exists_sq_cellDiam_mul_sq_opNorm_le_mul_sum_sq`). This is how local estimates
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
open scoped ENNReal Gradient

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

/-- **Gradient bound for the barycentric coordinates.** The linear part of a barycentric coordinate
of a cell has norm at most `ρ_K⁻¹`: the coordinate has values in `[0, 1]` on the inscribed ball, of
diameter `ρ_K`. -/
theorem norm_linear_coord_le [NeZero n]
    (hK : affineSpan ℝ (range K.points) = ⊤) (a : Fin (n + 1)) :
    ‖((K.affineBasis hK).coord a).linear.toContinuousLinearMap‖ ≤ K.cellInball⁻¹ := by
  have hsub := K.ball_subset_and_starConvex hK
  have h := ContinuousLinearMap.opNorm_le_diam_div_of_mapsTo_ball
    (f := ((K.affineBasis hK).coord a).linear.toContinuousLinearMap)
    (b := (K.affineBasis hK).coord a 0) (s := Icc (0 : ℝ) 1) (y := K.incenter) K.inradius_pos
    (isBounded_Icc 0 1) fun x hx ↦ by
      have hc := (K.mem_closedInterior_iff_coord_nonneg hK).1 (hsub.1 hx)
      have he : ((K.affineBasis hK).coord a).linear.toContinuousLinearMap x +
          (K.affineBasis hK).coord a 0 = (K.affineBasis hK).coord a x := by
        rw [LinearMap.coe_toContinuousLinearMap']
        exact (congrFun ((K.affineBasis hK).coord a).decomp x).symm
      dsimp only
      rw [he]
      exact ⟨hc a, (K.affineBasis hK).sum_coord_apply_eq_one x ▸
        Finset.single_le_sum (fun b _ ↦ hc b) (Finset.mem_univ a)⟩
  rwa [Real.diam_Icc zero_le_one, sub_zero, ← cellInball_def, one_div] at h

/-- The gradient of `∑ₐ ∑_b cₐ_b λₐ λ_b` in the interior of a cell is at most
`2 (n + 1)² ρ_K⁻¹ max |cₐ_b|`. -/
theorem norm_gradient_le_of_eqOn_sum_coord_mul_coord [NeZero n]
    (hK : affineSpan ℝ (range K.points) = ⊤)
    {c : Fin (n + 1) → Fin (n + 1) → ℝ} {B : ℝ} (hc : ∀ a b, |c a b| ≤ B)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x ∈ K.closedInterior, f x = ∑ a, ∑ b,
      c a b * ((K.affineBasis hK).coord a x * (K.affineBasis hK).coord b x))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior K.closedInterior) :
    ‖∇ f x‖ ≤ 2 * (n + 1) ^ 2 * B * K.cellInball⁻¹ := by
  let l := (K.affineBasis hK).coord
  have hl (a : Fin (n + 1)) : HasFDerivAt (l a) (l a).linear.toContinuousLinearMap x :=
    ContinuousAffineMap.hasFDerivAt ⟨l a, (l a).continuous_of_finiteDimensional⟩
  have hd : HasFDerivAt f (∑ a, ∑ b, c a b • (l a x • (l b).linear.toContinuousLinearMap +
      l b x • (l a).linear.toContinuousLinearMap)) x := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hx) hf)
    exact HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
      ((hl a).mul (hl b)).const_mul (c a b)
  have hx0 := (K.mem_closedInterior_iff_coord_nonneg hK).1 (interior_subset hx)
  have hx1 (a : Fin (n + 1)) : ‖l a x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hx0 a), ← (K.affineBasis hK).sum_coord_apply_eq_one x]
    exact Finset.single_le_sum (fun b _ ↦ hx0 b) (Finset.mem_univ a)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0 0)
  have hterm (a b : Fin (n + 1)) : ‖l a x • (l b).linear.toContinuousLinearMap‖ ≤
      K.cellInball⁻¹ := by
    rw [norm_smul]
    exact (mul_le_mul (hx1 a) (K.norm_linear_coord_le hK b) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [gradient, LinearIsometryEquiv.norm_map, hd.fderiv]
  calc _ ≤ ∑ _a : Fin (n + 1), ∑ _b : Fin (n + 1), B * (K.cellInball⁻¹ + K.cellInball⁻¹) :=
        norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ by
          rw [norm_smul]
          exact mul_le_mul (hc a b) (norm_add_le_of_le (hterm a b) (hterm b a)) (norm_nonneg _) hB
    _ = _ := by simp; ring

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

/-- **Condition number of the Jacobian under shape regularity.** If `h_K ≤ σ ρ_K`, then
`‖J_K‖ ‖J_K⁻¹‖ ≤ 4 n diam K̂ σ`, whatever the size of the cell. -/
theorem norm_cellJacobian_mul_norm_symm_le [NeZero n] {σ : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) :
    ‖(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
        ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      n * (4 * diam (fullSimplex n) * σ) := by
  have hh := K.cellDiam_pos
  refine (mul_le_mul K.norm_cellJacobian_le (K.norm_cellJacobian_symm_le_of_cellDiam_le hK)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- On a cell with `h_K ≤ σ ρ_K`, the values of a continuous linear map on the vectors along a
spanning set of edges control `h_K` times its norm, with a constant depending only on the dimension,
the target space and `σ`. -/
theorem exists_sq_cellDiam_mul_sq_opNorm_le_mul_sum_sq [NeZero n] (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℝ G] (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      K.cellDiam ≤ σ * K.cellInball → ∀ s : Finset (Fin (n + 1) × Fin (n + 1)),
      Submodule.span ℝ ((fun e : Fin (n + 1) × Fin (n + 1) ↦
        K.points e.1 - K.points e.2) '' s) = ⊤ →
      ∀ D : EuclideanSpace ℝ (Fin n) →L[ℝ] G,
        K.cellDiam ^ 2 * ‖D‖ ^ 2 ≤ C * ∑ e ∈ s, ‖D (K.points e.1 - K.points e.2)‖ ^ 2 := by
  obtain ⟨C, hC, hCs⟩ := exists_sq_opNorm_le_mul_sum_sq (𝕜 := ℝ) (G := G)
    fun e : Fin (n + 1) × Fin (n + 1) ↦ (refSimplex n).points e.1 - (refSimplex n).points e.2
  let δ := 4 * Metric.diam (fullSimplex n) * σ
  refine ⟨(δ ^ 2 + 1) * C, by positivity, fun K hK s hs D ↦ ?_⟩
  have hJ (e : Fin (n + 1) × Fin (n + 1)) :
      K.cellJacobian ((refSimplex n).points e.1 - (refSimplex n).points e.2) =
        K.points e.1 - K.points e.2 := by
    rw [cellJacobian_apply, ← vsub_eq_sub, AffineMap.linear_apply_vsub,
      cellMap_refSimplex_points, cellMap_refSimplex_points, vsub_eq_sub]
  have hs' : Submodule.span ℝ ((fun e : Fin (n + 1) × Fin (n + 1) ↦
      (refSimplex n).points e.1 - (refSimplex n).points e.2) '' s) = ⊤ := by
    have h := congrArg (Submodule.map K.cellJacobian.symm.toLinearEquiv.toLinearMap) hs
    rw [Submodule.map_span, ← image_comp, Submodule.map_top, LinearEquiv.range] at h
    rw [← h]
    refine congrArg _ (image_congr fun e _ ↦ ?_)
    exact ((ContinuousLinearEquiv.symm_apply_eq _).2 (hJ e).symm).symm
  have h := hCs s hs' (D.comp K.cellJacobian.toContinuousLinearMap)
  have hD : K.cellDiam * ‖D‖ ≤ δ * ‖D.comp K.cellJacobian.toContinuousLinearMap‖ := by
    have h1 : (D.comp K.cellJacobian.toContinuousLinearMap).comp
        K.cellJacobian.symm.toContinuousLinearMap = D := by
      ext; simp
    have h2 := ContinuousLinearMap.opNorm_comp_le (D.comp K.cellJacobian.toContinuousLinearMap)
      K.cellJacobian.symm.toContinuousLinearMap
    rw [h1] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (K.norm_cellJacobian_symm_le_of_cellDiam_le hK)
      (norm_nonneg _))
    rw [mul_div_assoc', le_div_iff₀ K.cellDiam_pos] at h3
    linarith
  calc K.cellDiam ^ 2 * ‖D‖ ^ 2 = (K.cellDiam * ‖D‖) ^ 2 := by ring
    _ ≤ (δ * ‖D.comp K.cellJacobian.toContinuousLinearMap‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity [K.cellDiam_nonneg]) hD 2
    _ ≤ (δ ^ 2 + 1) * ‖D.comp K.cellJacobian.toContinuousLinearMap‖ ^ 2 := by
        nlinarith [sq_nonneg ‖D.comp K.cellJacobian.toContinuousLinearMap‖]
    _ ≤ (δ ^ 2 + 1) * (C * ∑ e ∈ s, ‖D (K.points e.1 - K.points e.2)‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (by positivity)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hJ]
    _ = _ := (mul_assoc ..).symm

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

/-- The volume of a cell is `|det J_K|` times the volume of the reference simplex. -/
theorem measureReal_closedInterior_eq :
    volume.real K.closedInterior =
      |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| *
        volume.real (fullSimplex n) := by
  simpa using K.setIntegral_closedInterior_eq fun _ ↦ (1 : ℝ)

/-- The integral over a cell of a product of two barycentric coordinates is at least a multiple of
the volume of the cell, with a positive factor depending only on the dimension. -/
theorem exists_mul_volume_le_setIntegral_coord_mul_coord (n : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
      (hK : affineSpan ℝ (range K.points) = ⊤) (a b : Fin (n + 1)),
      m * volume.real K.closedInterior ≤
        ∫ x in K.closedInterior, (K.affineBasis hK).coord a x * (K.affineBasis hK).coord b x := by
  obtain rfl | hn := eq_or_ne n 0
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨1, one_pos, fun K hK a b ↦ ?_⟩
    simp only [AffineBasis.coe_coord_of_subsingleton_eq_one, Pi.one_apply, mul_one, one_mul,
      setIntegral_const, smul_eq_mul, le_refl]
  have : NeZero n := ⟨hn⟩
  have hR := (refSimplex n).affineSpan_eq_top finrank_euclideanSpace_fin
  have hcont (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hK) (a : Fin (n + 1)) :
      Continuous ((K.affineBasis hK).coord a) := AffineMap.continuous_of_finiteDimensional _
  let I (a b : Fin (n + 1)) : ℝ := ∫ x in fullSimplex n,
    ((refSimplex n).affineBasis hR).coord a x * ((refSimplex n).affineBasis hR).coord b x
  have hpos {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
      (h0 : ∀ x ∈ (refSimplex n).closedInterior, 0 ≤ f x)
      (h1 : ∀ x ∈ (refSimplex n).interior, 0 < f x) : 0 < ∫ x in fullSimplex n, f x := by
    rw [← closedInterior_refSimplex, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem (refSimplex n).isClosed_closedInterior.measurableSet).mono h0)
      (hf.continuousOn.integrableOn_compact (refSimplex n).isCompact_closedInterior)]
    refine ((refSimplex n).cellOpen.isOpen.measure_pos volume
      ((refSimplex n).cellOpen_nonempty hR)).trans_le (measure_mono fun x hx ↦ ?_)
    refine ⟨?_, (refSimplex n).cellOpen_subset_closedInterior hx⟩
    rw [(refSimplex n).coe_cellOpen_eq_interior hR] at hx
    exact (h1 x hx).ne'
  have hI (a b) : 0 < I a b := hpos ((hcont _ hR a).mul (hcont _ hR b))
    (fun x hx ↦ by
      have := (mem_closedInterior_iff_coord_nonneg _ hR).1 hx
      exact mul_nonneg (this a) (this b))
    (fun x hx ↦ by
      have := (mem_interior_iff_coord_pos _ hR).1 hx
      exact mul_pos (this a) (this b))
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
    (fun p ↦ I p.1 p.2) Finset.univ_nonempty
  have hV := volume_real_fullSimplex_pos n
  refine ⟨I p.1 p.2 / volume.real (fullSimplex n), div_pos (hI _ _) hV, fun K hK a b ↦ ?_⟩
  rw [K.setIntegral_closedInterior_eq, K.measureReal_closedInterior_eq, smul_eq_mul]
  simp only [K.coord_cellMap hK]
  calc _ = |K.cellJacobian.toContinuousLinearMap.det| * I p.1 p.2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp (a, b) (Finset.mem_univ _)) (abs_nonneg _)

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
  exact mul_pos K.abs_det_cellJacobian_pos (volume_real_fullSimplex_pos n)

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
every `n`-simplex `K` of `ℝⁿ`, `n ≥ 1`, satisfies `|K| ^ (1 / n) ≤ C h_K`, and also
`h_K ≤ C |K| ^ (1 / n)` if `h_K ≤ σ ρ_K`. -/
theorem exists_cellSize_le_and_cellDiam_le (n : ℕ) [NeZero n] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      K.cellSize ≤ C * K.cellDiam ∧
        (K.cellDiam ≤ σ * K.cellInball → K.cellDiam ≤ C * K.cellSize) := by
  have hn : n ≠ 0 := NeZero.ne n
  set V := volume.real (fullSimplex n)
  have hV : 0 < V := volume_real_fullSimplex_pos n
  -- The `n`-th root `t` of the volume of the reference simplex.
  set t := V ^ (n : ℝ)⁻¹
  have _ : 0 < t := Real.rpow_pos_of_pos hV _
  have htn : t ^ n = V := Real.rpow_inv_natCast_pow hV.le hn
  set c := 4 * diam (fullSimplex n) * |σ|
  have _ : 0 ≤ c := by positivity [diam_nonneg (s := fullSimplex n)]
  refine ⟨max (n * t) (c / t), by positivity, fun K ↦ ⟨?_, fun hK ↦ ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) K.cellDiam_nonneg)
    refine le_of_pow_le_pow_left₀ hn (by positivity [K.cellDiam_nonneg]) ?_
    rw [cellSize_pow, measureReal_closedInterior_eq, mul_right_comm, mul_pow, htn]
    exact mul_le_mul_of_nonneg_right K.abs_det_cellJacobian_le hV.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) K.cellSize_nonneg)
    refine le_of_pow_le_pow_left₀ hn (by positivity [K.cellSize_nonneg]) ?_
    have h := K.cellDiam_pow_le_mul_abs_det_cellJacobian hK
    rw [← abs_of_pos (K.pos_of_cellDiam_le_mul_cellInball hK)] at h
    have hvol : volume.real K.closedInterior = |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).det| * V := K.measureReal_closedInterior_eq
    -- The volume `V` of the reference simplex cancels.
    calc K.cellDiam ^ n ≤ c ^ n * |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n)).det| := h
      _ = (c / t * K.cellSize) ^ n := by
        rw [mul_pow (c / t), div_pow c, htn, cellSize_pow, hvol]
        field_simp

/-- **Change of variables from the reference simplex**, for surface integrals: the integral over a
closed `n`-simplex in a finite-dimensional inner product space is the Jacobian of the map from the
reference simplex times the integral of the composition. -/
theorem setIntegral_euclideanHausdorffMeasure_closedInterior {V G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] [NormedAddCommGroup G] [NormedSpace ℝ G] (K : Simplex ℝ V n) (g : V → G) :
    ∫ x in K.closedInterior, g x ∂μHE[n] =
      K.cellMap.linear.normDet • ∫ x in fullSimplex n, g (K.cellMap x) := by
  obtain ⟨L, hL⟩ := K.cellMap.lipschitzWith_of_finiteDimensional
  let F : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] V :=
    ⟨K.cellMap, K.cellMap.continuous_of_finiteDimensional⟩
  have hderiv (x : EuclideanSpace ℝ (Fin n)) :
      (fderiv ℝ K.cellMap x).toLinearMap.normDet = K.cellMap.linear.normDet :=
    congrArg (fun T ↦ T.toLinearMap.normDet) (F.fderiv (x := x))
  have h := hL.integral_image_eq_integral_normDet_fderiv_smul
    (isClosed_fullSimplex n).measurableSet K.cellMap_injective.injOn g
  simpa only [finrank_euclideanSpace_fin, K.cellMap_image_fullSimplex, hderiv,
    integral_smul] using h

/-! ### The contravariant pullback of a vector field

The pullback `w = J_K⁻¹ (u ∘ F_K)` of a vector field `u` is its contravariant Piola transform up to
the constant factor `det J_K`. -/

section Pullback

variable {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}

/-- The pullback `J_K⁻¹ (u ∘ F_K)` is `Cᵏ` at `x` if `u` is `Cᵏ` at `F_K x`. -/
theorem contDiffAt_cellJacobian_symm_comp_cellMap {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k u (K.cellMap x)) :
    ContDiffAt ℝ k (fun z ↦ K.cellJacobian.symm (u (K.cellMap z))) x :=
  K.cellJacobian.symm.contDiff.contDiffAt.comp x
    (hu.comp x (K.contDiff_comp_cellMap_iff.2 contDiff_id).contDiffAt)

/-- The derivative at `x` of the pullback `J_K⁻¹ (u ∘ F_K)` is `J_K⁻¹ ∘ Du(F_K x) ∘ J_K`. No
differentiability is needed, since `F_K` is an affine equivalence. -/
theorem fderiv_cellJacobian_symm_comp_cellMap (u : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ K.cellJacobian.symm (u (K.cellMap z))) x =
      (K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
        fderiv ℝ u (K.cellMap x) ∘L
          (K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  have h : (fun z ↦ K.cellJacobian.symm (u (K.cellMap z))) =
      K.cellJacobian.symm ∘ (fun y ↦ u (y + K.points 0)) ∘ K.cellJacobian := by
    rw [K.comp_cellJacobian_eq_comp_cellMap]
    rfl
  rw [h, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    fderiv_comp_add_right, ← cellMap_eq_cellJacobian_add]

/-- The derivative of a function that is `C¹` on the closed cell, transported by the cell map, is
continuous on the reference simplex. -/
theorem continuousOn_fderiv_comp_cellMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : EuclideanSpace ℝ (Fin n) → F} (hv : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 v x) :
    ContinuousOn (fun y ↦ fderiv ℝ v (K.cellMap y)) (fullSimplex n) := fun _ hy ↦
  (((hv _ (K.cellMap_image_fullSimplex ▸ mem_image_of_mem _ hy)).continuousAt_fderiv
    one_ne_zero).comp (f := K.cellMap)
      K.cellMap.continuous_of_finiteDimensional.continuousAt).continuousWithinAt

/-- For the pullback `w = J_K⁻¹ (u ∘ F_K)` of a field `u` with `u ∘ F_K` almost everywhere strongly
measurable on the reference simplex `K̂`, the integral `∫_K̂ (‖w‖ + ‖Dw‖)` is at most
`‖J_K⁻¹‖ (∫_K̂ ‖u ∘ F_K‖ + ‖J_K‖ ∫_K̂ ‖Du ∘ F_K‖)`. Here `D` is the pointwise Fréchet derivative,
which is `0` where the field is not differentiable. If `u` is `C¹` on the closed cell, the left-hand
side is the `W^{1,1}` norm of `w` on `K̂`. -/
theorem setIntegral_norm_add_norm_fderiv_cellJacobian_symm_comp_cellMap_le
    (hu : AEStronglyMeasurable (u ∘ K.cellMap) (volume.restrict (fullSimplex n))) :
    ∫ y in fullSimplex n, (‖K.cellJacobian.symm (u (K.cellMap y))‖ +
        ‖fderiv ℝ (fun z ↦ K.cellJacobian.symm (u (K.cellMap z))) y‖) ≤
      ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
        ((∫ y in fullSimplex n, ‖u (K.cellMap y)‖) +
          ‖(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
            ∫ y in fullSimplex n, ‖fderiv ℝ u (K.cellMap y)‖) := by
  set J := (K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  set J' := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  set w := fun z ↦ K.cellJacobian.symm (u (K.cellMap z))
  by_cases hw : IntegrableOn (fun y ↦ ‖w y‖ + ‖fderiv ℝ w y‖) (fullSimplex n)
  swap
  · rw [integral_undef hw]
    positivity
  have hF : Continuous K.cellMap := K.cellMap.continuous_of_finiteDimensional
  have hD (y) : fderiv ℝ w y = J' ∘L fderiv ℝ u (K.cellMap y) ∘L J :=
    K.fderiv_cellJacobian_symm_comp_cellMap u y
  -- If the left-hand side is finite, then so are both integrals on the right-hand side.
  have hbi : IntegrableOn (fun y ↦ ‖u (K.cellMap y)‖) (fullSimplex n) := by
    refine (hw.const_mul ‖J‖).mono' hu.norm (.of_forall fun y ↦ ?_)
    rw [norm_norm]
    calc ‖u (K.cellMap y)‖ = ‖J (w y)‖ := by simp [J, w]
      _ ≤ ‖J‖ * (‖w y‖ + ‖fderiv ℝ w y‖) := (J.le_opNorm _).trans (by gcongr; simp)
  have hci : IntegrableOn (fun y ↦ ‖fderiv ℝ u (K.cellMap y)‖) (fullSimplex n) := by
    refine (hw.const_mul (‖J‖ * ‖J'‖)).mono'
      ((measurable_fderiv ℝ u).comp hF.measurable).norm.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [norm_norm]
    calc ‖fderiv ℝ u (K.cellMap y)‖ = ‖J ∘L fderiv ℝ w y ∘L J'‖ := by
          rw [hD]
          congr 1
          ext1 v
          simp [J, J']
      _ ≤ ‖J‖ * (‖fderiv ℝ w y‖ * ‖J'‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖J‖ * ‖J'‖ * (‖w y‖ + ‖fderiv ℝ w y‖) := by
          rw [mul_comm ‖fderiv ℝ w y‖, ← mul_assoc]
          gcongr
          simp
  rw [mul_add, ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hbi.const_mul _) (hci.const_mul _)]
  refine integral_mono hw ((hbi.const_mul _).add (hci.const_mul _)) fun y ↦
    add_le_add (J'.le_opNorm _) ?_
  rw [hD, mul_assoc, mul_comm ‖J‖]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  exact ContinuousLinearMap.opNorm_comp_le _ _

end Pullback

section

variable {d m : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Suppose `h_K ≤ σ ρ_K` and `f` is square integrable on the image of the `m`-simplex
`S` under the cell map `F_K`, with `∫_{F_K(S)} ‖f‖² ≤ h_K^m B²` for `B ≥ 0`. Then
`x ↦ J_K⁻¹ f(F_K x)` is integrable on `S` with L¹ norm at most `‖J_K⁻¹‖ C B`, where
`C` depends only on `S`, `σ` and the dimensions. This pullback omits the determinant
factor of the Piola transform. -/
theorem exists_integral_norm_pullback_le (S : Simplex ℝ E m) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ E d, K.cellDiam ≤ σ * K.cellInball →
      ∀ (f : E → E) (B : ℝ), 0 ≤ B →
      MemLp f 2 (μHE[m].restrict (K.cellMap '' S.closedInterior)) →
      (∫ x in K.cellMap '' S.closedInterior, ‖f x‖ ^ 2 ∂μHE[m]) ≤ K.cellDiam ^ m * B ^ 2 →
      IntegrableOn (fun x ↦ K.cellJacobian.symm (f (K.cellMap x))) S.closedInterior μHE[m] ∧
      (∫ x in S.closedInterior, ‖K.cellJacobian.symm (f (K.cellMap x))‖ ∂μHE[m]) ≤
        ‖K.cellJacobian.symm.toContinuousLinearMap‖ * (C * B) := by
  let A := 4 * Metric.diam (fullSimplex d) * |σ|
  refine ⟨√(μHE[m].real S.closedInterior) * √(A ^ m), by positivity, fun K hK f B hB hf hb ↦ ?_⟩
  let J := K.cellJacobian.symm.toContinuousLinearMap
  have h := (K.antilipschitzWith_cellMap.domRestrict S.closedInterior)
    |>.eLpNorm_comp_restrict_euclideanHausdorffMeasure_le (g := f) m
      K.cellMap.continuous_of_finiteDimensional.aemeasurable 2
  have ht := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (y := (1 / 2 : ℝ≥0∞).toReal)
    ENNReal.toReal_nonneg
    (ENNReal.rpow_ne_top_of_nonneg m.cast_nonneg (ENNReal.coe_ne_top (r := ‖J‖₊))))
    hf.eLpNorm_ne_top
  have hm : MemLp (f ∘ K.cellMap) 2 (μHE[m].restrict S.closedInterior) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ht.lt_top)
  have hfin := Measure.euclideanHausdorffMeasure_lt_top_iff.2
    (S.hausdorffMeasure_closedInterior_lt_top le_rfl)
  let := isFiniteMeasure_restrict.mpr hfin.ne
  have hi := hm.integrable (by norm_num)
  have hj := J.integrable_comp hi
  refine ⟨hj, (integral_mono hj.norm (hi.norm.const_mul ‖J‖) (fun x ↦ J.le_opNorm _)).trans ?_⟩
  rw [integral_const_mul, mul_assoc _ _ B]
  refine mul_le_mul_of_nonneg_left ((setIntegral_norm_le_sqrt_mul_sqrt hfin.ne
    (Set.Subset.refl _) ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hh := K.cellDiam_pos
  have hJ : ‖J‖ * K.cellDiam ≤ A := by
    refine ((le_div_iff₀ hh).1 (K.norm_cellJacobian_symm_le_of_cellDiam_le hK)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hm.aestronglyMeasurable,
    Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable] at hb
  have hr := ENNReal.toReal_mono ht h
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnNorm,
    Real.rpow_natCast, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow] at hr
  refine hr.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by
    rw [← mul_assoc, ← mul_pow]
    gcongr)

end

end Affine.Simplex
