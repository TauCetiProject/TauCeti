/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Derivative bound for Lipschitz maps into Riemannian manifolds

A Lipschitz bound on a neighborhood of a point bounds the operator norm of the
manifold derivative there. This gives pointwise bounds on parametric energy
and area densities in terms of the Lipschitz constant.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Bundle ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- A map that is Lipschitz on a neighborhood has manifold derivative bounded by its
Lipschitz constant in the Riemannian tangent norm. -/
theorem _root_.LipschitzOnWith.norm_mfderiv_apply_le {f : F → M} {x : F} {s : Set F}
    {K : ℝ≥0} (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) (v : F) :
    ‖mfderiv 𝓘(ℝ, F) I f x v‖ ≤ (K : ℝ) * ‖v‖ := by
  have hcont : ContinuousAt f x := (hf.continuousOn x (mem_of_mem_nhds hs)).continuousAt hs
  let p := f x
  let T := trivializationAt E (TangentSpace I) p
  let A := (T.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt' p)).symm
  have hA : A.toContinuousLinearMap = T.symmL ℝ p :=
    Trivialization.symm_continuousLinearEquivAt_eq' T _
  let j : M → TangentSpace I p := A ∘ extChartAt I p
  let D : F →L[ℝ] TangentSpace I p := mfderiv 𝓘(ℝ, F) I f x
  have hj : fderiv ℝ (j ∘ f) x = D := by
    unfold j
    rw [Function.comp_assoc, ContinuousLinearEquiv.comp_fderiv]
    ext w
    rw [ContinuousLinearMap.comp_apply, hA]
    exact ContinuousAt.symmL_fderiv_extChartAt_comp_apply hcont
      (mem_of_mem_nhds (extChartAt_source_mem_nhds (I := I) p)) w
  have hD : ‖D‖ ≤ (K : ℝ) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let r : ℝ := 1 + ε / ((K : ℝ) + 1)
    have hpos : 0 < (K : ℝ) + 1 := by positivity
    have hr : 1 < r := lt_add_of_pos_right 1 (div_pos hε hpos)
    let r' : ℝ≥0 := r.toNNReal
    have hr' : 1 < r' := Real.one_lt_toNNReal.mpr hr
    obtain ⟨U, hU, hpU, hLip⟩ := exists_open_lipschitzOnWith_extChartAt_tangentSpace (I := I) p hr'
    have hjLip : LipschitzOnWith r' j U := by
      have heq : j = fun y ↦ T.symmL ℝ p (extChartAt I p y) := by
        funext y
        exact congrArg (fun L : E →L[ℝ] TangentSpace I p ↦ L (extChartAt I p y)) hA
      rw [heq]
      exact hLip
    let V := s ∩ f ⁻¹' U
    have hV : V ∈ 𝓝 x := inter_mem hs (hcont.preimage_mem_nhds (hU.mem_nhds hpU))
    have hL : LipschitzOnWith (r' * K) (j ∘ f) V :=
      hjLip.comp (hf.mono inter_subset_left) inter_subset_right
    rw [← hj]
    calc
      ‖fderiv ℝ (j ∘ f) x‖ ≤ r * (K : ℝ) := by
        simpa only [NNReal.coe_mul, r', Real.coe_toNNReal _ (zero_le_one.trans hr.le)] using
          norm_fderiv_le_of_lipschitzOn ℝ hV hL
      _ ≤ (K : ℝ) + ε := by
        dsimp [r]
        rw [add_mul, one_mul, div_mul_eq_mul_div]
        have hfrac : ε * (K : ℝ) / ((K : ℝ) + 1) ≤ ε := by
          apply (div_le_iff₀ hpos).2
          nlinarith only [hε]
        exact add_le_add (le_refl _) hfrac
  exact (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v))

end TauCeti.Manifold

end
