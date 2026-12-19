/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Differentiability on compact sets

Local eventual `C^n` regularity admits a common eventual threshold on a compact set
(`IsCompact.eventually_forall_contDiffAt_of_eventually_contDiffOn`). A map that is `C^n`,
`1 ≤ n`, at every point of a compact set has bounded derivative on it
(`IsCompact.exists_norm_fderiv_le`).

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter Metric
open scoped Topology NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞}

/-- A compact subset admits one eventual threshold for pointwise `C^n` regularity when each
point has an eventually `C^n` neighborhood. -/
theorem IsCompact.eventually_forall_contDiffAt_of_eventually_contDiffOn
    {K : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → F} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ k in l, ContDiffOn 𝕜 n (f k) V) :
    ∀ᶠ k in l, ∀ x ∈ K, ContDiffAt 𝕜 n (f k) x := by
  refine hK.induction_on (p := fun S ↦ ∀ᶠ k in l,
    ∀ x ∈ S, ContDiffAt 𝕜 n (f k) x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (by simp)
  · intro S T hST hT
    exact hT.mono fun _ hk x hx ↦ hk x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with k hkS hkT x hx
    exact hx.elim (hkS x) (hkT x)
  · intro x hx
    obtain ⟨V, hV, hxV, hVsmooth⟩ := hlocal x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
      hVsmooth.mono fun _ hk _ hy ↦ hk.contDiffAt (hV.mem_nhds hy)⟩

/-- The derivative of a map that is `C^n`, with `1 ≤ n`, at every point of a compact set `K` is
bounded on `K` by a single constant. -/
theorem IsCompact.exists_norm_fderiv_le {f : E → F} {K : Set E}
    (hK : IsCompact K) (hn : 1 ≤ n) (hf : ∀ x ∈ K, ContDiffAt 𝕜 n f x) :
    ∃ M : ℝ≥0, ∀ x ∈ K, ‖fderiv 𝕜 f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    ((hf x hx).continuousAt_fderiv (zero_lt_one.trans_le hn).ne').continuousWithinAt
  exact ⟨M.toNNReal, fun x hx ↦ (hM x hx).trans (Real.le_coe_toNNReal M)⟩

/-- **Uniform bounds on the first two derivatives near a compact set.** If `f` is `C^n`, with
`2 ≤ n`, on an open set `Ω` containing a compact set `K`, then there are `δ > 0` and a constant
`M` such that the `δ`-thickening of `K` lies in `Ω` and both `‖fderiv 𝕜 f‖` and
`‖iteratedFDeriv 𝕜 2 f‖` are at most `M` on it. -/
theorem IsCompact.exists_thickening_subset_and_norm_fderiv_le_and_norm_iteratedFDeriv_le
    {f : E → F} {Ω K : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hn : 2 ≤ n)
    (hf : ContDiffOn 𝕜 n f Ω) :
    ∃ δ > 0, ∃ M : ℝ≥0, thickening δ K ⊆ Ω ∧
      ∀ y ∈ thickening δ K, ‖fderiv 𝕜 f y‖ ≤ M ∧ ‖iteratedFDeriv 𝕜 2 f y‖ ≤ M := by
  have h₁ : ContinuousOn (fderiv 𝕜 f) Ω :=
    (hf.fderiv_of_isOpen hΩ (m := 1) (by exact_mod_cast hn)).continuousOn
  have h₂ : ContinuousOn (iteratedFDeriv 𝕜 2 f) Ω :=
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hn) hΩ.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen 2 hΩ hx).symm
  -- The sum `g` of the two norms is bounded by `M` on `K`, so `g < M + 1` on an open set
  -- containing `K`, which contains a thickening of `K`.
  set g : E → ℝ := fun y ↦ ‖fderiv 𝕜 f y‖ + ‖iteratedFDeriv 𝕜 2 f y‖
  have hg : ContinuousOn g Ω := h₁.norm.add h₂.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.mono hKΩ)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open
    (hg.isOpen_inter_preimage hΩ isOpen_Iio) fun x hx ↦
      ⟨hKΩ hx, (le_abs_self _).trans_lt ((hM x hx).trans_lt (lt_add_one M))⟩
  refine ⟨δ, hδ, (M + 1).toNNReal, fun y hy ↦ (hδU hy).1, fun y hy ↦ ?_⟩
  have hy : g y < M + 1 := (hδU hy).2
  have hM' := Real.le_coe_toNNReal (M + 1)
  exact ⟨by linarith [norm_nonneg (iteratedFDeriv 𝕜 2 f y)],
    by linarith [norm_nonneg (fderiv 𝕜 f y)]⟩
