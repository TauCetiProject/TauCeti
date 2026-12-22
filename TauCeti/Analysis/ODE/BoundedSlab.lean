/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Bounded velocity fields on closed time slabs

A bounded velocity field on a closed time slab `[a, b]`, continuous in time and Lipschitz in space
on each closed ball uniformly in time, has material curves `x' = v (t, x)` defined on the whole
slab through every state at every time of the slab, including both endpoints. The special cases of
a locally Lipschitz or a `C¹` field on a proper space are the forms used to propagate quantities
transported by a flow, such as the entropy of a classical solution of the full compressible Euler
system, which is constant along material curves running back to the initial slice.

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
  let ρ : ℝ≥0 := M * (b - a).toNNReal
  have hρ : (ρ : ℝ) = M * (b - a) := by simp [ρ, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  obtain ⟨L, hL⟩ := hvL (‖x₀‖ + ρ)
  have hball : closedBall x₀ ρ ⊆ closedBall 0 (‖x₀‖ + ρ) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm])
  have hPL : IsPicardLindelof (fun t x ↦ v (t, x)) (⟨t₀, ht₀⟩ : Icc a b) x₀ ρ 0 M L :=
    { lipschitzOnWith := fun t ht ↦ (hL t ht).mono hball
      continuousOn := fun x _ ↦ hvc x
      norm_le := fun t ht x _ ↦ hM t ht x
      mul_max_le := by
        rw [NNReal.coe_zero, sub_zero, hρ]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2]))
          M.coe_nonneg }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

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

namespace ContDiffOn

/-- A bounded `C¹` field on a closed time slab of a proper space has a material curve on the entire
slab through any state at any prescribed time of the slab. -/
theorem exists_eq_forall_mem_Icc_hasDerivWithinAt_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {v : ℝ × E → E} {a b t₀ : ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b ×ˢ (univ : Set E))) (ht₀ : t₀ ∈ Icc a b) (M : ℝ≥0)
    (hM : ∀ t ∈ Icc a b, ∀ x, ‖v (t, x)‖ ≤ M) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (v (t, x t)) (Icc a b) t :=
  (hv.locallyLipschitzOn ((convex_Icc a b).prod convex_univ))
    |>.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_bounded ht₀ M hM x₀

end ContDiffOn
