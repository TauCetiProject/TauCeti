/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Thickening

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

open Set Filter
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

/-- A map that is `C^n` at every point of `Metric.sphere 0 r` (`r > 0`) in a proper real normed
space is `C^n` on a closed spherical shell `r - δ ≤ ‖x‖ ≤ r + δ` with `0 < δ ≤ r / 2`. -/
theorem TauCeti.exists_shell_contDiffAt_of_sphere {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} (hk : k ≠ (⊤ : ℕ∞)) {f : E → F} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Metric.sphere (0 : E) r, ContDiffAt ℝ k f x) :
    ∃ δ > 0, δ ≤ r / 2 ∧ ∀ x, r - δ ≤ ‖x‖ → ‖x‖ ≤ r + δ → ContDiffAt ℝ k f x := by
  have hU : IsOpen {x : E | ContDiffAt ℝ k f x} :=
    isOpen_iff_mem_nhds.2 fun x hx ↦ hx.eventually hk
  obtain ⟨δ₀, hδ₀, hthick⟩ := (isCompact_sphere (0 : E) r).exists_thickening_subset_open hU hf
  refine ⟨min (δ₀ / 2) (r / 2), lt_min (by positivity) (by positivity), min_le_right _ _,
    fun x h1 h2 ↦ ?_⟩
  have hδr : min (δ₀ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
  have hx0 : 0 < ‖x‖ := by linarith
  let y : E := (r / ‖x‖) • x
  have hy : y ∈ Metric.sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hx0.ne']
  have hxy : dist x y < δ₀ := by
    have hsub : x - y = (1 - r / ‖x‖) • x := by simp [y, sub_smul]
    have hprod : |1 - r / ‖x‖| * ‖x‖ = |‖x‖ - r| := by
      calc |1 - r / ‖x‖| * ‖x‖ = |1 - r / ‖x‖| * |‖x‖| := by rw [abs_of_pos hx0]
        _ = |(1 - r / ‖x‖) * ‖x‖| := (abs_mul _ _).symm
        _ = |‖x‖ - r| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hprod, abs_lt]
    have : min (δ₀ / 2) (r / 2) < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    constructor <;> linarith
  exact hthick (Metric.mem_thickening_iff.2 ⟨y, hy, hxy⟩)
