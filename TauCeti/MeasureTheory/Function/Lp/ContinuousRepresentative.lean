/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuous representatives of `Lᵖ` classes pass to limits

Let `ι : W → Lp E p μ` and `T : W → X →ᵇ F` be continuous maps, and `e : S → W` a map with dense
range. If, for every `ξ : S`, the class `ι (e ξ)`, read through a continuous map `π : E → F`,
agrees almost everywhere with the bounded continuous function `T (e ξ)` along `φ : α → X`, then the
same holds for every point of `W` (`TauCeti.ae_comp_eq_of_denseRange`).

Indeed every point `x` of `W` is the limit of a sequence `e (ξ n)`. Convergence in `Lᵖ` gives a
subsequence along which the representatives of `ι (e (ξ n))` converge almost everywhere to those
of `ι x`, while `T (e (ξ n))` converges uniformly, hence pointwise, to `T x`.

This is how a Sobolev embedding into bounded continuous functions, defined by extension from a
dense subspace of smooth sections, is shown to be the continuous representative of the value of
every element of the Sobolev space.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti

/-- **Continuous representatives pass to limits in `Lᵖ`.** Let `ι : W → Lp E p μ` and
`T : W → X →ᵇ F` be continuous, and `e : S → W` have dense range. If, for every `ξ : S`, the class
`ι (e ξ)` read through the continuous map `π` agrees almost everywhere with `T (e ξ)` along `φ`,
then so does `ι x` with `T x`, for every `x : W`. -/
theorem ae_comp_eq_of_denseRange {α S W X E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [MetricSpace F] [TopologicalSpace W] [FrechetUrysohnSpace W]
    [TopologicalSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {e : S → W} (he : DenseRange e)
    {ι : W → Lp E p μ} (hι : Continuous ι) {T : W → X →ᵇ F} (hT : Continuous T) {π : E → F}
    (hπ : Continuous π) {φ : α → X}
    (h : ∀ ξ : S, (fun a ↦ π (ι (e ξ) a)) =ᵐ[μ] fun a ↦ T (e ξ) (φ a)) (x : W) :
    (fun a ↦ π (ι x a)) =ᵐ[μ] fun a ↦ T x (φ a) := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (he x)
  choose ξ hξ using hy
  have hx : Tendsto (fun n ↦ e (ξ n)) atTop (𝓝 x) := by simpa only [hξ] using hlim
  -- The classes converge in `Lᵖ`, so a subsequence of their representatives converges a.e.
  obtain ⟨ns, hmono, hns⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hι.tendsto x).comp hx)).exists_seq_tendsto_ae
  -- The bounded continuous functions converge uniformly, so pointwise.
  have hT' := ((hT.tendsto x).comp hx).comp hmono.tendsto_atTop
  filter_upwards [hns, ae_all_iff.2 fun n ↦ h (ξ (ns n))] with a ha han
  refine tendsto_nhds_unique ((hπ.tendsto _).comp ha) ?_
  exact (((continuous_eval_const (φ a)).tendsto _).comp hT').congr fun n ↦ (han n).symm

end TauCeti
