/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.ODE.Nonautonomous
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Bounded velocity fields on closed time slabs

A bounded velocity field on a closed time slab `[a, b]`, continuous in time and Lipschitz in space
on each closed ball uniformly in time, has material curves `x' = v (t, x)` defined on the whole
slab through every state at every time of the slab, including both endpoints. The special case of
a locally Lipschitz field on a proper space is the form used to propagate quantities transported
by a flow, such as the entropy of a classical solution of the full compressible Euler system,
which is constant along material curves running back to the initial slice.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014; arXiv:1212.2867, the bounded-characteristic argument for entropy
  propagation in the introduction.
-/

public section

open Set Metric
open scoped NNReal

namespace ODE

/-- A bounded field on a closed time slab, continuous in time at each state and Lipschitz in
space on each closed ball uniformly in time, has a material curve on the entire slab through any
state at any prescribed time of the slab. -/
theorem exists_eq_forall_mem_Icc_hasDerivWithinAt_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ × E → E} {a b t₀ : ℝ} (hvc : ∀ x, ContinuousOn (fun t ↦ v (t, x)) (Icc a b))
    (hvL : ∀ r, ∃ L, ∀ t ∈ Icc a b, LipschitzOnWith L (fun x ↦ v (t, x)) (closedBall 0 r))
    (ht₀ : t₀ ∈ Icc a b) (M : ℝ≥0) (hM : ∀ t ∈ Icc a b, ∀ x, ‖v (t, x)‖ ≤ M) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (v (t, x t)) (Icc a b) t := by
  have hab := ht₀.1.trans ht₀.2
  let R := ‖x₀‖ + (M : ℝ) * (b - a)
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (mul_nonneg M.coe_nonneg (sub_nonneg.mpr hab))
  obtain ⟨L, hL⟩ := hvL R
  let cl (t : ℝ) : ℝ := projIcc a b hab t
  have hcl (t : ℝ) : cl t ∈ Icc a b := (projIcc a b hab t).property
  let w (t : ℝ) (x : E) := v (cl t, TauCeti.radialRetraction R x)
  have hwc (x : E) : Continuous (fun t ↦ w t x) :=
    (hvc _).comp_continuous (continuous_subtypeVal.comp continuous_projIcc) hcl
  have hwL (t : ℝ) : LipschitzWith (L * 2) (w t) :=
    (hL (cl t) (hcl t)).comp_radialRetraction hR
  let x := ODE.nonautonomousSolution w hwc hwL t₀ x₀
  have hx₀ : x t₀ = x₀ := ODE.nonautonomousSolution_self w hwc hwL t₀ x₀
  have hx (t : ℝ) : HasDerivAt x (w t (x t)) t :=
    ODE.hasDerivAt_nonautonomousSolution w hwc hwL t₀ x₀ t
  have hLip : LipschitzWith M x := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hx t).differentiableAt)
    intro t
    rw [(hx t).deriv, ← NNReal.coe_le_coe]
    exact hM _ (hcl t) _
  refine ⟨x, hx₀, fun t ht ↦ ?_⟩
  have hΔ : dist t t₀ ≤ b - a := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hball : ‖x t‖ ≤ R := calc
    ‖x t‖ ≤ ‖x₀‖ + dist (x t) x₀ := by
      rw [dist_eq_norm]
      simpa [add_comm] using (norm_add_le (x t - x₀) x₀)
    _ ≤ R := by
      have hd' : dist (x t) x₀ ≤ (M : ℝ) * (b - a) := by
        rw [← hx₀]
        exact (hLip.dist_le_mul t t₀).trans (mul_le_mul_of_nonneg_left hΔ M.coe_nonneg)
      exact add_le_add_right hd' _
  have he : w t (x t) = v (t, x t) := by
    simp [w, cl, projIcc_of_mem hab ht, TauCeti.radialRetraction_of_norm_le hball]
  exact (he ▸ hx t).hasDerivWithinAt

end ODE

namespace LocallyLipschitzOn

/-- A bounded, locally Lipschitz field on a closed time slab of a proper space has a material
curve on the entire slab through any state at any prescribed time of the slab. -/
theorem exists_eq_forall_mem_Icc_hasDerivWithinAt_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {v : ℝ × E → E} {a b t₀ : ℝ}
    (hv : LocallyLipschitzOn (Icc a b ×ˢ (univ : Set E)) v) (ht₀ : t₀ ∈ Icc a b) (M : ℝ≥0)
    (hM : ∀ t ∈ Icc a b, ∀ x, ‖v (t, x)‖ ≤ M) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (v (t, x t)) (Icc a b) t := by
  refine ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_bounded (fun x ↦ ?_) (fun r ↦ ?_)
    ht₀ M hM x₀
  · exact hv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, mem_univ _⟩
  · have hsub : Icc a b ×ˢ closedBall (0 : E) r ⊆ Icc a b ×ˢ univ :=
      prod_mono_right (subset_univ _)
    obtain ⟨L, hL⟩ := (hv.mono hsub).exists_lipschitzOnWith_of_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))
    refine ⟨L, fun t ht ↦ ?_⟩
    have h := hL.comp (LipschitzWith.prodMk_left t).lipschitzOnWith fun x hx ↦ ⟨ht, hx⟩
    rwa [mul_one] at h

end LocallyLipschitzOn
