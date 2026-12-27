/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Group.UniformContinuity
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# The largest increment of a process along fine grids

Let `X` be a process with values in a normed group whose paths are almost surely uniformly
continuous on a set `K` of times, for example with continuous paths and `K` compact. If the paths
are dominated on `K` by a function in `Lᵖ`, then the largest norm of the increments of `X` over
finitely many pairs of times in `K` tends to zero in `Lᵖ` as the distances of the pairs tend to zero
uniformly. The number of pairs may grow, as for the cells of finer and finer grids. The pathwise
statement is `UniformContinuousOn.tendsto_norm_sub_of_dist_le`.

## Main results

* `MeasureTheory.tendsto_integral_norm_sub_pow_of_dist_le`: the convergence in `Lᵖ`, for natural
  numbers `p ≠ 0`, in terms of the integral of the `p`-th power.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- Let the paths of a process `X` be almost surely uniformly continuous on a set `K` of times and
dominated on `K` by a function `g` in `Lᵖ`, where `p ≠ 0` is a natural number. For finite families
of pairs `(x k i, y k i)` of times in `K` whose distances tend to zero uniformly in `i`, the
integral of the `p`-th power of the largest norm of the increments `X (y k i) - X (x k i)` tends to
zero. -/
theorem tendsto_integral_norm_sub_pow_of_dist_le {T Ω E ι : Type*} [PseudoMetricSpace T]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] {X : T → Ω → E} {K : Set T}
    (hX : ∀ t ∈ K, AEStronglyMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, UniformContinuousOn (X · ω) K) {p : ℕ} (hp : p ≠ 0) {g : Ω → ℝ}
    (hg : MemLp g p P) (hb : ∀ᵐ ω ∂P, ∀ t ∈ K, ‖X t ω‖ ≤ g ω) {l : Filter ι}
    {n : ι → ℕ} {x y : ∀ k, Fin (n k) → T} {δ : ι → ℝ}
    (hx : ∀ᶠ k in l, ∀ i, x k i ∈ K) (hy : ∀ᶠ k in l, ∀ i, y k i ∈ K)
    (hxy : ∀ᶠ k in l, ∀ i, dist (y k i) (x k i) ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, ‖fun i ↦ X (y k i) ω - X (x k i) ω‖ ^ p ∂P) l (𝓝 0) := by
  -- pass to a larger filter which is countably generated, for dominated convergence
  let S := {k | (∀ i, x k i ∈ K) ∧ (∀ i, y k i ∈ K) ∧ ∀ i, dist (y k i) (x k i) ≤ δ k}
  have hS : ∀ᶠ k in comap δ (𝓝 0) ⊓ 𝓟 S, k ∈ S := mem_inf_of_right (mem_principal_self S)
  have hl : l ≤ comap δ (𝓝 0) ⊓ 𝓟 S :=
    le_inf hδ.le_comap (le_principal_iff.2 (hx.and (hy.and hxy)))
  replace hx := hS.mono fun _ h ↦ h.1
  replace hy := hS.mono fun _ h ↦ h.2.1
  replace hxy := hS.mono fun _ h ↦ h.2.2
  replace hδ : Tendsto δ (comap δ (𝓝 0) ⊓ 𝓟 S) (𝓝 0) := tendsto_comap.mono_left inf_le_left
  rw [← integral_zero Ω ℝ (μ := P)]
  refine Tendsto.mono_left ?_ hl
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖2 * g ω‖ ^ p) ?_ ?_
    ((hg.const_mul 2).integrable_norm_pow hp) ?_
  · filter_upwards [hx, hy] with k h1 h2
    exact (AEStronglyMeasurable.of_eval fun i ↦ (hX _ (h2 i)).sub (hX _ (h1 i))).norm.pow p
  · filter_upwards [hx, hy] with k h1 h2
    filter_upwards [hb] with ω h
    rw [norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ p
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    exact (norm_sub_le_of_le (h _ (h2 i)) (h _ (h1 i))).trans
      ((two_mul (g ω)).symm.trans_le (Real.le_norm_self _))
  · filter_upwards [hc] with ω h
    simpa only [zero_pow hp] using (h.tendsto_norm_sub_of_dist_le hx hy hxy hδ).pow p

end MeasureTheory
