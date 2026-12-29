/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrals of large factors supported in shrinking balls

In a real normed space of finite dimension at least two, a ball of radius `r ≤ 1` has Haar measure
`O(r²)`. So factors of size `O(r⁻²)` supported in balls of radius `2r` about a point have bounded
integrals as `r → 0`, and their integrals against a function tending to zero at that point tend to
zero. Laplacians of cutoffs at a point are such factors, and this is how the errors they cause are
seen to vanish in the limit.

## Main results

* `MeasureTheory.Measure.tendsto_integral_smul_of_norm_le_div_sq`: the integrals of `f i • u` tend
  to zero when `u → 0` at `p` and `f i`, bounded by `K / (r i)²`, vanishes off
  `closedBall p (2 * r i)`, with `r → 0`.
-/

public section

open Filter MeasureTheory Metric Topology

/-- **Errors in shrinking balls.** In dimension at least two, let `u` tend to zero at `p`, let
`r → 0`, and let `f i` be bounded by `K / (r i)²` and vanish off the ball of radius `2 r i` about
`p`, as the Laplacian of a cutoff at scale `r i` does. Then `∫ f i • u → 0`. -/
theorem MeasureTheory.Measure.tendsto_integral_smul_of_norm_le_div_sq
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hE : 2 ≤ Module.finrank ℝ E) {l : Filter ι} {u : E → F} {p : E}
    (hu : Tendsto u (𝓝 p) (𝓝 0)) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hr0 : Tendsto r l (𝓝 0))
    {f : ι → E → ℝ} {K : ℝ}
    (hf : ∀ i x, ‖f i x‖ ≤ K / r i ^ 2) (hf0 : ∀ i x, 2 * r i < dist x p → f i x = 0) :
    Tendsto (fun i ↦ ∫ x, f i x • u x ∂μ) l (𝓝 0) := by
  set A := 2 ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1)
  have hA : 0 ≤ A := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (|K| * A + 1) := by positivity
  obtain ⟨δ, hδ, hδu⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hu.norm.eventually (ge_mem_nhds (by rwa [norm_zero])))
  have h2r : Tendsto (fun i ↦ 2 * r i) l (𝓝 0) := by simpa using hr0.const_mul 2
  filter_upwards [h2r.eventually (gt_mem_nhds hδ), hr0.eventually (gt_mem_nhds one_pos)]
    with i hi hi1
  have hri := hr i
  have hsupp : ∀ x ∉ closedBall p (2 * r i), f i x • u x = 0 := fun x hx ↦ by
    rw [hf0 i x (by simpa using hx), zero_smul]
  have hball : μ.real (closedBall p (2 * r i)) ≤ A * r i ^ 2 := by
    rw [Measure.addHaar_real_closedBall _ _ (by positivity), mul_pow]
    calc 2 ^ Module.finrank ℝ E * r i ^ Module.finrank ℝ E * μ.real (ball 0 1)
        ≤ 2 ^ Module.finrank ℝ E * r i ^ 2 * μ.real (ball 0 1) := by
          have := pow_le_pow_of_le_one hri.le hi1.le hE
          gcongr
      _ = A * r i ^ 2 := by ring
  rw [dist_zero_right, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  calc ‖∫ x in closedBall p (2 * r i), f i x • u x ∂μ‖
      ≤ |K| / r i ^ 2 * (ε / (|K| * A + 1)) * μ.real (closedBall p (2 * r i)) := by
        refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun x hx ↦ ?_
        rw [norm_smul]
        exact mul_le_mul ((hf i x).trans (by gcongr; exact le_abs_self K))
          (hδu (closedBall_subset_closedBall hi.le hx)) (norm_nonneg _) (by positivity)
    _ ≤ |K| / r i ^ 2 * (ε / (|K| * A + 1)) * (A * r i ^ 2) := by gcongr
    _ = |K| * A / (|K| * A + 1) * ε := by field_simp
    _ < 1 * ε := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith
    _ = ε := one_mul ε
