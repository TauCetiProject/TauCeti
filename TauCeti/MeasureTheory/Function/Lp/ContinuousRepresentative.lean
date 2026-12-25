/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuous representatives of `Lᵖ` classes pass to limits

Let `W` be a sequential space, `ι : W → Lp E p μ` a continuous map, `T : W → α → F` a family of
functions with values in a Hausdorff space such that `x ↦ T x a` is continuous for every `a : α`,
and `e : S → W` a map with dense range. If, for every `ξ : S`, the class `ι (e ξ)`, read through a
continuous map `π : E → F`, agrees almost everywhere with `T (e ξ)`, then the same holds for every
point of `W` (`TauCeti.ae_comp_eq_of_denseRange`).

Indeed the points of `W` where this holds form a sequentially closed set, hence a closed one, as
`W` is sequential; it contains the dense range of `e`. If it holds at every `y n` and `y n` tends
to `w`, convergence in `Lᵖ` gives a subsequence along which the representatives of `ι (y n)`
converge almost everywhere to those of `ι w`, while `T (y n)` converges pointwise to `T w`.

This is how a Sobolev embedding into bounded continuous functions, defined by extension from a
dense subspace of smooth sections, is shown to be the continuous representative of the value of
every element of the Sobolev space.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

/-- **Continuous representatives pass to limits in `Lᵖ`.** Let `W` be a sequential space,
`ι : W → Lp E p μ` continuous, `T : W → α → F` a family of functions into a Hausdorff space with
`x ↦ T x a` continuous for every `a`, and `e : S → W` with dense range. If, for every `ξ : S`, the
class `ι (e ξ)` read through the continuous map `π` agrees almost everywhere with `T (e ξ)`, then
so does `ι x` with `T x`, for every `x : W`. -/
theorem ae_comp_eq_of_denseRange {α S W E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [TopologicalSpace F] [T2Space F] [TopologicalSpace W]
    [SequentialSpace W] {p : ℝ≥0∞} [Fact (1 ≤ p)] {e : S → W} (he : DenseRange e)
    {ι : W → Lp E p μ} (hι : Continuous ι) {T : W → α → F} (hT : ∀ a, Continuous fun x ↦ T x a)
    {π : E → F} (hπ : Continuous π) (h : ∀ ξ : S, (fun a ↦ π (ι (e ξ) a)) =ᵐ[μ] T (e ξ))
    (x : W) :
    (fun a ↦ π (ι x a)) =ᵐ[μ] T x := by
  -- The points where the conclusion holds form a sequentially closed set: let `y n → w`.
  refine he.induction_on x (IsSeqClosed.isClosed fun y w hy hw ↦ ?_) h
  -- The classes converge in `Lᵖ`, so a subsequence of their representatives converges a.e.
  obtain ⟨ns, hmono, hns⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hι.tendsto w).comp hw)).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun n ↦ hy (ns n)] with a ha han
  refine tendsto_nhds_unique ((hπ.tendsto _).comp ha) ?_
  -- Along the subsequence, `T (y (ns n)) a` tends to `T w a` and equals `π (ι (y (ns n)) a)`.
  exact (((hT a).tendsto w).comp (hw.comp hmono.tendsto_atTop)).congr fun n ↦ (han n).symm

end TauCeti
