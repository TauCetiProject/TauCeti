/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Module.Bases.NormBounds
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Lie.Exponential.LocalInverse

/-!
# Differentiability from derivatives along exponential lines

Let `G` be a finite-dimensional real Lie group and `f : G → F` a map to a normed space. If `f` is
differentiable at `g`, its derivative along the exponential line `t ↦ g * exp (t • X)` is linear in
`X`. This file proves a converse, the analogue for Lie groups of the criterion by continuous partial
derivatives: if near `g` the derivatives of `f` along all exponential lines exist, are linear in
the direction and are continuous at `g`, then `f` is differentiable at `g`.

This is how one proves that a map given by a group action is differentiable, since only its
behaviour along one-parameter subgroups is known at first.

## Main results

* `TauCeti.hasDerivAt_comp_mul_mulInvariantExp_smul_of_zero`: a derivative along an exponential line
  starting at a point of the line is the derivative along the line at that point.
* `TauCeti.mdifferentiableAt_of_hasDerivAt_mul_mulInvariantExp`: the criterion.
-/

public section

open Asymptotics Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : G → F} {f' : G → GroupLieAlgebra I G →ₗ[ℝ] F} {g : G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- **Shifting the time along an exponential line.** If `s ↦ f (g * exp (t • X) * exp (s • X))` has
derivative `d` at `0`, then `s ↦ f (g * exp (s • X))` has derivative `d` at `t`. -/
theorem hasDerivAt_comp_mul_mulInvariantExp_smul_of_zero [CompleteSpace E] {X : GroupLieAlgebra I G}
    {t : ℝ} {d : F}
    (h : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      HasDerivAt (fun s : ℝ ↦
        f (g * mulInvariantExp (I := I) (t • X) * mulInvariantExp (I := I) (s • X))) d 0) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun s : ℝ ↦ f (g * mulInvariantExp (I := I) (s • X))) d t := by
  intro _
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  simp only [mul_assoc, ← mulInvariantExp_add_smul, add_sub_cancel]

/-- The mean value inequality along the exponential line of `X`: if the derivatives of `f` along
exponential lines differ on this line by at most `δ` from those at `g` in the directions of a basis,
the linear approximation has an error of at most `δ` times the sum of the coordinates of `X`. -/
private theorem norm_sub_sub_le {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) {δ : ℝ} (X : GroupLieAlgebra I G)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ f (g * mulInvariantExp (I := I) (t • X) * mulInvariantExp (I := I) (s • X)))
      (f' (g * mulInvariantExp (I := I) (t • X)) X) 0)
    (hδ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j,
      ‖f' (g * mulInvariantExp (I := I) (t • X)) (b j) - f' g (b j)‖ ≤ δ) :
    ‖f (g * mulInvariantExp (I := I) X) - f g - f' g X‖ ≤ δ * ∑ j, ‖b.repr X j‖ := by
  let φ (t : ℝ) : F := f (g * mulInvariantExp (I := I) (t • X)) - t • f' g X
  have hφ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt φ (f' (g * mulInvariantExp (I := I) (t • X)) X - f' g X) t := by
    refine (hasDerivAt_comp_mul_mulInvariantExp_smul_of_zero (hf t ht)).sub ?_
    simpa using (hasDerivAt_id t).smul_const (f' g X)
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖f' (g * mulInvariantExp (I := I) (t • X)) X - f' g X‖ ≤ δ * ∑ j, ‖b.repr X j‖ := by
    have h := b.norm_apply_le_mul_sum_norm_repr
      (f' (g * mulInvariantExp (I := I) (t • X)) - f' g) (hδ t ht) X
    rwa [Finsupp.sum_fintype _ _ fun _ ↦ norm_zero, LinearMap.sub_apply] at h
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hφ t ht).hasDerivWithinAt) fun t ht ↦ hbound t ⟨ht.1, ht.2.le⟩
  have h₁ : φ 1 = f (g * mulInvariantExp (I := I) X) - f' g X := by simp only [φ, one_smul]
  have h₀ : φ 0 = f g := by simp only [φ, zero_smul, mulInvariantExp_zero, mul_one, sub_zero]
  rwa [h₁, h₀, sub_right_comm] at h

/-- In the exponential coordinates `v ↦ g * exp v` the function `f` has derivative `f' g`. -/
private theorem hasFDerivAt_comp_mul_mulInvariantExp
    (hf : ∀ᶠ y in 𝓝 g, ∀ X : GroupLieAlgebra I G,
      HasDerivAt (fun t : ℝ ↦ f (y * mulInvariantExp (I := I) (t • X))) (f' y X) 0)
    (hc : ∀ X, ContinuousAt (fun y ↦ f' y X) g) :
    HasFDerivAt (fun v : E ↦ f (g * mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)))
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (f' g)) 0 := by
  let b : Module.Basis _ ℝ (GroupLieAlgebra I G) := Module.finBasis ℝ (GroupLieAlgebra I G)
  -- The coordinates of `v` are bounded by a multiple of `‖v‖`.
  obtain ⟨K, hK₀, hK⟩ : ∃ K > 0, ∀ v : E, ∑ j, ‖b.repr v j‖ ≤ K * ‖v‖ := by
    let bE : Module.Basis _ ℝ E := b
    let L := bE.equivFunL.toContinuousLinearMap
    refine ⟨Module.finrank ℝ (GroupLieAlgebra I G) * ‖L‖ + 1, by positivity, fun v ↦ ?_⟩
    calc ∑ j, ‖b.repr v j‖ ≤ Finset.univ.card • (‖L‖ * ‖v‖) :=
          Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ bE.norm_repr_le_opNorm_equivFunL_mul j v
      _ ≤ _ := by
        rw [Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v)
  refine .of_isLittleO <| isLittleO_iff.2 fun c hc₀ ↦ ?_
  -- Close to `g` the derivatives along all lines differ little from those at `g`.
  have hnear := hf.and <| eventually_all.2 fun j ↦
    ((tendsto_iff_norm_sub_tendsto_zero.1 (hc (b j))).eventually_lt_const
      (div_pos hc₀ hK₀)).mono fun _ h ↦ h.le
  have hexp : Tendsto (fun v : E ↦ g * mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G))
      (𝓝 0) (𝓝 g) := by
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    have h := (continuous_const (y := g)).mul
      (contMDiff_mulInvariantExp (I := I) (G := G)).continuous
    exact (h.tendsto 0).trans_eq
      (congrArg 𝓝 ((congrArg (g * ·) (mulInvariantExp_zero (I := I))).trans (mul_one g)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hexp.eventually hnear)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with v hv
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • v ∈ Metric.ball (0 : E) r := by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have h := norm_sub_sub_le b (v : GroupLieAlgebra I G) (fun t ht ↦ (hball _ (hmem t ht)).1 v)
    fun t ht ↦ (hball _ (hmem t ht)).2
  have h₀ : g * mulInvariantExp (I := I) ((0 : E) : GroupLieAlgebra I G) = g :=
    (congrArg (g * ·) mulInvariantExp_zero).trans (mul_one g)
  rw [h₀, sub_zero]
  refine h.trans ((mul_le_mul_of_nonneg_left (hK v) (div_pos hc₀ hK₀).le).trans_eq ?_)
  field_simp

/-- **Differentiability from derivatives along exponential lines.** Suppose that for all `y` near
`g` the function `f` has derivatives `f' y X` along the exponential lines `t ↦ y * exp (t • X)`,
that they are linear in `X`, and that `y ↦ f' y X` is continuous at `g` for every `X`. Then `f` is
differentiable at `g`. -/
theorem mdifferentiableAt_of_hasDerivAt_mul_mulInvariantExp
    (hf : ∀ᶠ y in 𝓝 g, ∀ X : GroupLieAlgebra I G,
      HasDerivAt (fun t : ℝ ↦ f (y * mulInvariantExp (I := I) (t • X))) (f' y X) 0)
    (hc : ∀ X, ContinuousAt (fun y ↦ f' y X) g) : MDifferentiableAt I 𝓘(ℝ, F) f g := by
  -- The exponential is a local diffeomorphism at `0`, so `f` is differentiable at `g` since it is
  -- differentiable in the coordinates `v ↦ g * exp v`.
  have he := isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero (I := I) (G := G)
  have h₀ : mulInvariantExp (I := I) (G := G) ((0 : E) : GroupLieAlgebra I G) = 1 :=
    mulInvariantExp_zero
  have hinv := he.localInverse_eventuallyEq_right
  have hlog := he.mdifferentiableAt_localInverse (by simp)
  have hlog₀ := he.localInverse_left_inv he.localInverse_mem_target
  rw [h₀] at hinv hlog hlog₀
  have hg : MDifferentiableAt I I (fun y ↦ g⁻¹ * y) g := mdifferentiableAt_mul_left
  have hg₀ : Tendsto (fun y ↦ g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    simpa using hg.continuousAt.tendsto
  have h := (hasFDerivAt_comp_mul_mulInvariantExp hf hc).differentiableAt.mdifferentiableAt
  refine ((h.comp_of_eq _ hlog hlog₀).comp_of_eq _ hg (inv_mul_cancel g)).congr_of_eventuallyEq ?_
  filter_upwards [hg₀.eventually hinv] with y hy
  rw [Function.comp_apply, id_eq] at hy
  simp only [Function.comp_apply, hy, mul_inv_cancel_left]

end TauCeti
