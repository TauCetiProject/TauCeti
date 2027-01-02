/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Smooth maps with a prescribed derivative at a point

Every continuous linear map `L` from a normed space `V` with smooth bump functions into the tangent
space at an interior point `p` of a manifold `M` is the derivative at `0` of a smooth map
`f : V → M`, defined on all of `V`, with `f 0 = p`
(`TauCeti.Manifold.exists_contMDiff_mfderiv_eq`). In the chart at `p` it is `v ↦ p + L (κ v)`, where
`κ` is a smooth map of `V` into a small ball which is the identity near `0`.

For `V = ℝ` this is the existence of a smooth curve with a given velocity
(`TauCeti.Manifold.exists_contMDiff_curveVelocity_eq`). For `V = ℝ × ℝ` it gives a smooth map of the
plane with two given partial derivatives.

## Main results

* `TauCeti.Manifold.exists_contMDiff_mfderiv_eq`: a smooth map with prescribed value and derivative.
-/

public section

open Set Metric
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Smooth maps with a prescribed derivative.** Every continuous linear map `L` from a normed
space `V` with smooth bump functions into the tangent space at an interior point `p` of a manifold
is the derivative at `0` of a map `f : V → M` with `f 0 = p` which is `C^n` on all of `V`. -/
theorem exists_contMDiff_mfderiv_eq [HasContDiffBump V] {n : ℕ∞} [IsManifold I n M]
    (p : M) (hp : I.IsInteriorPoint p) (L : V →L[ℝ] TangentSpace I p) :
    ∃ f : V → M, f 0 = p ∧ ContMDiff 𝓘(ℝ, V) I n f ∧
      ∀ v : V, mfderiv 𝓘(ℝ, V) I f 0 v = L v := by
  let c := extChartAt I p
  have htarget : c.target ∈ 𝓝 (c p) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hp)
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 htarget
  -- Use the model-space instances for `L`, rather than the fibre instances.
  let L' : V →L[ℝ] E := L
  have hL₁ : 0 < ‖L'‖ + 1 := by positivity
  obtain ⟨κ, hκ, hκid, hκr, -⟩ :=
    exists_contDiff_eventuallyEq_id_forall_mem_ball (E := V) (div_pos hr hL₁)
  have hκ0 : κ 0 = 0 := hκid.self_of_nhds
  let l : V → E := fun v ↦ c p + L' (κ v)
  have hl : ContDiff ℝ n l :=
    contDiff_const.add (L'.contDiff.comp (hκ.of_le (by exact_mod_cast le_top)))
  have hl0 : l 0 = c p := by simp only [l, hκ0, map_zero, add_zero]
  have hlT (v : V) : l v ∈ c.target := by
    refine hrT ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    calc ‖L' (κ v)‖ ≤ ‖L'‖ * ‖κ v‖ := L'.le_opNorm _
      _ ≤ ‖L'‖ * (r / (‖L'‖ + 1)) :=
        mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 (hκr v)).le (norm_nonneg _)
      _ < (‖L'‖ + 1) * (r / (‖L'‖ + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hr hL₁)
      _ = r := mul_div_cancel₀ r hL₁.ne'
  have hl' : HasFDerivAt l L' 0 := by
    have hκ' : HasFDerivAt κ (ContinuousLinearMap.id ℝ V) 0 :=
      (hasFDerivAt_id (0 : V)).congr_of_eventuallyEq hκid
    have h := (L'.hasFDerivAt.comp (0 : V) hκ').const_add (c p)
    rwa [ContinuousLinearMap.comp_id] at h
  have hf0 : (c.symm ∘ l) 0 = p := by
    rw [Function.comp_apply, hl0]
    exact extChartAt_to_inv p
  have hfd : MDifferentiableAt 𝓘(ℝ, V) I (c.symm ∘ l) 0 :=
    (((contMDiffWithinAt_extChartAt_symm_target_self (n := 1) p).contMDiffAt
      htarget).mdifferentiableAt one_ne_zero).comp_of_eq (0 : V)
      hl'.differentiableAt.mdifferentiableAt hl0
  -- The derivative at `0` is that of the reading `l` in the chart at `p`.
  have h₁ := hfd.hasMFDerivAt.hasFDerivAt_extChartAt_comp_of_eq hf0
  have h₂ : HasFDerivAt (c ∘ (c.symm ∘ l)) L' 0 :=
    hl'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ c.right_inv (hlT v))
  -- The tangent spaces are by definition the model spaces, so the derivative of `c.symm ∘ l` is
  -- compared with `L` as a continuous linear map from `V` to `E`.
  have hderiv : (mfderiv 𝓘(ℝ, V) I (c.symm ∘ l) 0 : V →L[ℝ] E) = L' :=
    HasFDerivAt.unique (𝕜 := ℝ) (E := V) (F := E) h₁ h₂
  exact ⟨c.symm ∘ l, hf0, (contMDiffOn_extChartAt_symm p).comp_contMDiff hl.contMDiff hlT,
    fun v ↦ DFunLike.congr_fun hderiv v⟩

end TauCeti.Manifold
