/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Oscillation bounds pass from mollifications to the function

Let `u` be locally integrable on an open set containing the ball `B(z, r)`. If the mollifications
of `u`, cut off outside a smaller concentric ball, satisfy `‖v x - v y‖ ≤ N` on still smaller balls
with the same `N`, then `‖u x - u y‖ ≤ N` for almost all `x, y ∈ B(z, r)`. This reduces
oscillation estimates for weakly differentiable functions to smooth functions, for instance
Morrey's inequality and estimates by Riesz potentials of the derivative.

## Main declarations

* `TauCeti.ae_ae_enorm_sub_le_of_forall_normed_convolution`: the passage to the limit.

## References

* L. C. Evans, *Partial Differential Equations*, Appendix C.4 (mollifiers).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ENNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : E → F} {U : Set E}

/-- Two points of `B(z, r)` lie in `B(z, r - 2 / (k + 1))` for some `k`. -/
private theorem exists_mem_ball_sub_two_mul_one_div {X : Type*} [PseudoMetricSpace X] {z x y : X}
    {r : ℝ} (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    ∃ k : ℕ, x ∈ ball z (r - 2 * (1 / ((k : ℝ) + 1))) ∧
      y ∈ ball z (r - 2 * (1 / ((k : ℝ) + 1))) := by
  have hlim : Tendsto (fun k : ℕ => r - 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (r - 2 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_sub r
  rw [mul_zero, sub_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (max_lt hx hy))).exists
  exact ⟨k, (le_max_left _ _).trans_lt hk, (le_max_right _ _).trans_lt hk⟩

/-- **Oscillation bounds pass from mollifications to the function.** Let `u` be locally integrable
on a set `U` containing `ball z r`. Suppose that for every radius `t` and every bump `ψ` of outer
radius at most `(r - t) / 2` the mollification by `ψ` of `u`, cut off outside
`ball z ((r + t) / 2)`, has oscillation at most `N` on `ball z t`. Then `‖u x - u y‖ ≤ N` for almost
all `x, y ∈ ball z r`. -/
theorem ae_ae_enorm_sub_le_of_forall_normed_convolution (hu : LocallyIntegrableOn u U μ) {z : E}
    {r : ℝ} (hz : ball z r ⊆ U) {N : ℝ≥0∞}
    (h : ∀ (ψ : ContDiffBump (0 : E)) (t : ℝ), ψ.rOut ≤ (r - t) / 2 →
      ∀ x ∈ ball z t, ∀ y ∈ ball z t,
        ‖(ψ.normed μ ⋆[lsmul ℝ ℝ, μ] (ball z ((r + t) / 2)).indicator u) x -
          (ψ.normed μ ⋆[lsmul ℝ ℝ, μ] (ball z ((r + t) / 2)).indicator u) y‖ₑ ≤ N) :
    ∀ᵐ x ∂μ.restrict (ball z r), ∀ᵐ y ∂μ.restrict (ball z r), ‖u x - u y‖ₑ ≤ N := by
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ : Tendsto (fun i => (ρ i).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking one_pos
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k => Nat.one_div_pos_of_nat
  have hmid : ∀ k, (r + (r - 2 * δ k)) / 2 = r - δ k := fun k => by ring
  have hclosed : ∀ k, closedBall z (r - δ k) ⊆ U := fun k =>
    (closedBall_subset_ball (by linarith [hδ k])).trans hz
  have hloc : ∀ k, LocallyIntegrable ((ball z (r - δ k)).indicator u) μ := fun k =>
    ((integrable_indicator_iff measurableSet_ball).2
      ((hu.integrableOn_compact_subset (hclosed k)
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)).locallyIntegrable
  -- Almost everywhere, the mollifications of all the truncations of `u` converge.
  have hconv : ∀ᵐ x ∂μ, ∀ k : ℕ, Tendsto (fun i => ((ρ i).normed μ
      ⋆[lsmul ℝ ℝ, μ] (ball z (r - δ k)).indicator u) x) atTop
        (𝓝 ((ball z (r - δ k)).indicator u x)) :=
    ae_all_iff.2 fun k => ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ
      (.of_forall fun i => (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos i).le) (hloc k)
  have hgood := (ae_restrict_of_ae hconv).and (ae_restrict_mem (μ := μ) (s := ball z r)
    measurableSet_ball)
  filter_upwards [hgood] with x ⟨hx, hxr⟩
  filter_upwards [hgood] with y ⟨hy, hyr⟩
  obtain ⟨k, hxk, hyk⟩ := exists_mem_ball_sub_two_mul_one_div hxr hyr
  have hsub : ball z (r - 2 * δ k) ⊆ ball z (r - δ k) := ball_subset_ball (by linarith [hδ k])
  have hxy := ((hx k).sub (hy k)).eNorm
  rw [indicator_of_mem (hsub hxk), indicator_of_mem (hsub hyk)] at hxy
  refine le_of_tendsto hxy ?_
  filter_upwards [hρ.eventually (ge_mem_nhds (hδ k))] with i hi
  simpa only [hmid] using h (ρ i) (r - 2 * δ k) (by linarith) x hxk y hyk

end TauCeti
