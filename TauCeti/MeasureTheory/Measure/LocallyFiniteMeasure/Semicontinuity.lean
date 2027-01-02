/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Polish
import TauCeti.MeasureTheory.Measure.Vague

/-!
# Lower semicontinuity of integrals in the vague topology

Let `S` and `T` be locally compact, second countable spaces with their Borel σ-algebras, where `S`
is an `R1Space` (for instance a Hausdorff or a pseudometrizable space) and `T` is Hausdorff. For a
lower semicontinuous kernel `F : S × T → ℝ≥0∞`, the double integral `∫⁻ x, ∫⁻ y, F (x, y) ∂ν ∂μ` is
a jointly lower semicontinuous function of the locally finite measures `μ` on `S` and `ν` on `T`,
for the vague topology. Mass escaping to infinity, or
concentrating where `F` is infinite, can only make the double integral drop in the limit. The
mutual energy of two measures for a nonnegative lower semicontinuous kernel is of this form.

## Main declarations

* `LowerSemicontinuous.lintegral_prodMk_locallyFiniteMeasure`: the integral of `F (x, ·)` against
  `μ` is jointly lower semicontinuous in `x` and `μ`.
* `LowerSemicontinuous.lintegral_lintegral_locallyFiniteMeasure`: the double integral of `F` is
  jointly lower semicontinuous in the two measures.
* `LowerSemicontinuous.le_liminf_lintegral_lintegral_of_tendsto_integral_compactlySupported`: the
  `liminf` inequality for double integrals along two vaguely convergent families of measures.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Lemma 0.1, p. 8, and Chapter I, §4,
  (1.4.4)–(1.4.5), p. 78.
-/

public section

open Filter MeasureTheory TauCeti Topology TopologicalSpace
open scoped CompactlySupported ENNReal

namespace LowerSemicontinuous

variable {S T : Type*} [TopologicalSpace S] [R1Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]

/-- Integration of a lower semicontinuous integrand is jointly lower semicontinuous in a parameter
of the integrand and the locally finite measure, for the vague topology. -/
theorem lintegral_prodMk_locallyFiniteMeasure {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {F : X × S → ℝ≥0∞} (hF : LowerSemicontinuous F) :
    LowerSemicontinuous fun p : X × LocallyFiniteMeasure S ↦
      ∫⁻ y, F (p.1, y) ∂(p.2 : Measure S) := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let : PseudoMetricSpace S := pseudoMetrizableSpacePseudoMetric S
  exact lowerSemicontinuous_iff_le_liminf.2 fun p ↦
    le_liminf_lintegral_prodMk_of_tendsto_integral_compactlySupported hF
      (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.1 continuous_snd.continuousAt)
      continuous_fst.continuousAt

/-- The double integral of a lower semicontinuous kernel is jointly lower semicontinuous in the two
locally finite measures, for the vague topology. -/
theorem lintegral_lintegral_locallyFiniteMeasure {F : S × T → ℝ≥0∞}
    (hF : LowerSemicontinuous F) :
    LowerSemicontinuous fun p : LocallyFiniteMeasure S × LocallyFiniteMeasure T ↦
      ∫⁻ x, ∫⁻ y, F (x, y) ∂(p.2 : Measure T) ∂(p.1 : Measure S) :=
  -- The inner integral is lower semicontinuous in the point `x` and the measure on `T`, and the
  -- measures on `T` form a metrizable space of parameters for the outer integral.
  (hF.lintegral_prodMk_locallyFiniteMeasure.comp
    continuous_swap).lintegral_prodMk_locallyFiniteMeasure.comp continuous_swap

/-- **Fatou's lemma for double integrals under vague convergence.** If the locally finite measures
`μs i` converge vaguely to `μ` and `νs i` converge vaguely to `ν`, then the double integral of a
lower semicontinuous kernel `F` against `μ` and `ν` is at most the lower limit of its double
integrals against `μs i` and `νs i`. -/
theorem le_liminf_lintegral_lintegral_of_tendsto_integral_compactlySupported {ι : Type*}
    {l : Filter ι} {μs : ι → Measure S} {μ : Measure S} {νs : ι → Measure T} {ν : Measure T}
    [∀ i, IsLocallyFiniteMeasure (μs i)] [IsLocallyFiniteMeasure μ]
    [∀ i, IsLocallyFiniteMeasure (νs i)] [IsLocallyFiniteMeasure ν]
    {F : S × T → ℝ≥0∞} (hF : LowerSemicontinuous F)
    (hμ : ∀ f : C_c(S, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)))
    (hν : ∀ f : C_c(T, ℝ), Tendsto (fun i ↦ ∫ y, f y ∂νs i) l (𝓝 (∫ y, f y ∂ν))) :
    ∫⁻ x, ∫⁻ y, F (x, y) ∂ν ∂μ ≤ liminf (fun i ↦ ∫⁻ x, ∫⁻ y, F (x, y) ∂νs i ∂μs i) l := by
  have hμ' : Tendsto (fun i ↦ LocallyFiniteMeasure.mk (μs i)) l (𝓝 (.mk μ)) :=
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.2 (by simpa using hμ)
  have hν' : Tendsto (fun i ↦ LocallyFiniteMeasure.mk (νs i)) l (𝓝 (.mk ν)) :=
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.2 (by simpa using hν)
  simpa [Function.comp_def] using
    (hF.lintegral_lintegral_locallyFiniteMeasure.le_liminf (.mk μ, .mk ν)).trans
      (hμ'.prodMk_nhds hν').liminf_le_liminf_comp

end LowerSemicontinuous
