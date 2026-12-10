/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Convex
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Sobolev.LipschitzDomain.SegmentChain

/-!
# The Poincaré–Wirtinger inequality at `p = ∞` with an explicit constant

Let `Ω` be an open subset of a finite-dimensional real inner product space, and suppose `D`
bounds the oscillation on `Ω` of every function that is `L`-Lipschitz along the segments
contained in `Ω` by `D L`; that is, the inner diameter of `Ω`, measured along polygonal paths
in `Ω`, is at most `D`. The precise representative `ū` of `u ∈ W^{1,∞}(Ω)` is
`‖∇u‖_∞`-Lipschitz on every segment of `Ω`
(`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`), so

`|ū(x) - ū(y)| ≤ D ‖∇u‖_∞` for all `x, y ∈ Ω`

(`TauCeti.W1p.dist_preciseRepresentative_le_of_dist_le_on_segment`), and averaging over any set
`S ⊆ Ω` of positive measure gives the Poincaré–Wirtinger inequality

`‖u - ⨍_S u‖_{L^∞(Ω)} ≤ D ‖∇u‖_∞`

(`TauCeti.W1p.eLpNorm_top_value_sub_setAverage_le_of_dist_le_on_segment`). The constant `D`
does not depend on `S`, on the measure, or on the dimension, and no boundary regularity is
assumed. Applied to the function `x ↦ dist x y`, the hypothesis also shows that `Ω` is bounded.

On a bounded convex domain one may take `D = diam Ω`
(`TauCeti.W1p.eLpNorm_top_value_sub_setAverage_le_of_convex`), and the constant cannot be
improved: for `u(x) = x` on `(0, 1)` and `S` a short interval at `0`, the deviation from the mean
over `S` tends to `diam Ω ‖∇u‖_∞ = 1`. On a bounded connected Lipschitz domain such a `D` exists,
by a finite chain of chart steps (`Set.IsLipschitzDomain.exists_dist_le_of_dist_le_on_segment`),
so the oscillation of the precise representative of every `u ∈ W^{1,∞}(Ω)` is bounded by a
constant multiple of `‖∇u‖_∞`
(`TauCeti.W1p.exists_dist_preciseRepresentative_le_of_isLipschitzDomain`). This is the `p = ∞`
case of the Poincaré–Wirtinger inequality proved by a chart-chain argument from the local
Lipschitz representative, rather than by the compactness argument of
`TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomain`, and it holds at every
point of `Ω` rather than almost everywhere.

## Main declarations

* `TauCeti.W1p.dist_preciseRepresentative_le_of_dist_le_on_segment`: the oscillation of the
  precise representative is at most `D ‖∇u‖_∞`.
* `TauCeti.W1p.eLpNorm_top_value_sub_setAverage_le_of_dist_le_on_segment`: the
  Poincaré–Wirtinger inequality at `p = ∞` with constant `D`.
* `TauCeti.W1p.eLpNorm_top_value_sub_setAverage_le_of_convex`: the same on a bounded convex
  domain with constant `diam Ω`.
* `TauCeti.W1p.exists_dist_preciseRepresentative_le_of_isLipschitzDomain`: the oscillation bound on
  a bounded connected Lipschitz domain.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.1, Theorem 1, and §5.8.2.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **The oscillation of a `W^{1,∞}` function.** If every real function that is `L`-Lipschitz
along the segments contained in `Ω` has oscillation at most `D L` on `Ω`, then the precise
representative of `u ∈ W^{1,∞}(Ω)` satisfies `|ū(x) - ū(y)| ≤ D ‖∇u‖_∞` for all `x, y ∈ Ω`. -/
theorem W1p.dist_preciseRepresentative_le_of_dist_le_on_segment {D : ℝ≥0}
    (hD : ∀ (f : E → ℝ) (L : ℝ≥0), (∀ a b, segment ℝ a b ⊆ Ω → dist (f a) (f b) ≤ L * dist a b) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist (f x) (f y) ≤ D * L)
    (u : W1p μ Ω ∞) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    dist (preciseRepresentative μ (W1p.value u) x) (preciseRepresentative μ (W1p.value u) y) ≤
      D * ‖W1p.gradient u‖ :=
  hD _ ‖W1p.gradient u‖₊ (fun a b hab ↦
    (W1p.lipschitzOnWith_preciseRepresentative_of_convex u (convex_segment a b) hab).dist_le_mul
      a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)) x hx y hy

/-- **The Poincaré–Wirtinger inequality at `p = ∞` with an explicit constant.** If every real
function that is `L`-Lipschitz along the segments contained in `Ω` has oscillation at most `D L`
on `Ω`, then every `u ∈ W^{1,∞}(Ω)` deviates from its mean over any `S ⊆ Ω` of positive measure
by at most `D ‖∇u‖_∞`, almost everywhere on `Ω`. -/
theorem W1p.eLpNorm_top_value_sub_setAverage_le_of_dist_le_on_segment {D : ℝ≥0}
    (hD : ∀ (f : E → ℝ) (L : ℝ≥0), (∀ a b, segment ℝ a b ⊆ Ω → dist (f a) (f b) ≤ L * dist a b) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist (f x) (f y) ≤ D * L)
    {S : Set E} (hS : S ⊆ Ω) (hS0 : μ S ≠ 0) (u : W1p μ Ω ∞) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ) ∞ (μ.restrict Ω) ≤
      D * ‖W1p.gradient u‖ₑ := by
  set ū := preciseRepresentative μ (W1p.value u)
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hS0
  -- The distance to `z` is `1`-Lipschitz, so `Ω` lies in the closed ball of radius `D` about `z`.
  have hSb : S ⊆ closedBall z D := fun x hx ↦ by
    simpa using hD (dist · z) 1 (fun a b _ ↦ by simpa [Real.dist_eq] using abs_dist_sub_le a b z)
      x (hS hx) z (hS hz)
  have hSfin : μ S ≠ ∞ := (measure_mono hSb).trans_lt measure_closedBall_lt_top |>.ne
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hint : IntegrableOn (W1p.value u) S μ :=
    ((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hS le_rfl)).integrable le_top
  have hae : ∀ᵐ y ∂μ.restrict Ω, W1p.value u y = ū y ∧ y ∈ Ω :=
    (W1p.ae_eq_preciseRepresentative u).and (ae_restrict_mem Ω.isOpen.measurableSet)
  have hmeas : AEStronglyMeasurable (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ)
      (μ.restrict Ω) := (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  rw [eLpNorm_exponent_top hmeas]
  refine (eLpNormEssSup_le_of_ae_bound (C := D * ‖W1p.gradient u‖) ?_).trans_eq ?_
  · filter_upwards [hae] with x ⟨hxu, hx⟩
    -- The mean over `S` lies in the closed ball of radius `D ‖∇u‖_∞` about `ū x`.
    have hmem : ⨍ y in S, W1p.value u y ∂μ ∈ closedBall (ū x) (D * ‖W1p.gradient u‖) := by
      refine (convex_closedBall _ _).set_average_mem isClosed_closedBall hS0 hSfin ?_ hint
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hae] with y ⟨hyu, hy⟩
      rw [mem_closedBall, hyu, dist_comm]
      exact W1p.dist_preciseRepresentative_le_of_dist_le_on_segment hD u hx hy
    rw [hxu, ← dist_eq_norm]
    exact mem_closedBall'.1 hmem
  · rw [ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]

/-- **The Poincaré–Wirtinger inequality at `p = ∞` on a bounded convex domain.** Every
`u ∈ W^{1,∞}(Ω)` deviates from its mean over any `S ⊆ Ω` of positive measure by at most
`diam Ω ‖∇u‖_∞`, almost everywhere on `Ω`. -/
theorem W1p.eLpNorm_top_value_sub_setAverage_le_of_convex (hconv : Convex ℝ (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {S : Set E} (hS : S ⊆ Ω) (hS0 : μ S ≠ 0) (u : W1p μ Ω ∞) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ) ∞ (μ.restrict Ω) ≤
      ENNReal.ofReal (diam (Ω : Set E)) * ‖W1p.gradient u‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal diam_nonneg]
  refine W1p.eLpNorm_top_value_sub_setAverage_le_of_dist_le_on_segment
    (fun f L hf x hx y hy ↦ ?_) hS hS0 u
  calc dist (f x) (f y) ≤ L * dist x y := hf x y (hconv.segment_subset hx hy)
    _ ≤ L * diam (Ω : Set E) := by gcongr; exact dist_le_diam_of_mem hb hx hy
    _ = _ := mul_comm _ _

/-- **The oscillation of a `W^{1,∞}` function on a Lipschitz domain.** On a bounded connected
Lipschitz domain `Ω` there is a constant `D`, depending only on `Ω`, such that the precise
representative of every `u ∈ W^{1,∞}(Ω)` satisfies `|ū(x) - ū(y)| ≤ D ‖∇u‖_∞` for all
`x, y ∈ Ω`. The constant comes from a finite chain of chart steps
(`Set.IsLipschitzDomain.exists_dist_le_of_dist_le_on_segment`). -/
theorem W1p.exists_dist_preciseRepresentative_le_of_isLipschitzDomain {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hc : IsPreconnected (Ω : Set E)) :
    ∃ D : ℝ≥0, ∀ u : W1p μ Ω ∞, ∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (preciseRepresentative μ (W1p.value u) x) (preciseRepresentative μ (W1p.value u) y) ≤
        D * ‖W1p.gradient u‖ := by
  obtain ⟨D, hD⟩ := hΩ.exists_dist_le_of_dist_le_on_segment hb hc
  exact ⟨D, fun u x hx y hy ↦
    W1p.dist_preciseRepresentative_le_of_dist_le_on_segment (fun _ _ hf ↦ hD hf) u hx hy⟩

end TauCeti
