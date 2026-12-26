/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.Topology.Compactness.Sequential

/-!
# Compactness in the vague topology

Let `S` be a locally compact, second countable Hausdorff space with its Borel σ-algebra. The
measures on `S` that are finite on compact sets are determined by their integrals of a single
sequence of compactly supported continuous functions
(`TauCeti.exists_seq_compactlySupported_forall_integral_eq_imp_eq`).

So the vague topology on `TauCeti.LocallyFiniteMeasure S` is finer than a metrizable one, and
sequentially compact sets of locally finite measures are compact in the vague topology
(`TauCeti.LocallyFiniteMeasure.isCompact_of_isSeqCompact`). This turns statements about vaguely
convergent subsequences into statements about compact sets.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, §4.1.
-/

public section

open MeasureTheory

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S]

/-- **Sequentially compact sets of locally finite measures are vaguely compact**, on a locally
compact, second countable Hausdorff space. -/
theorem LocallyFiniteMeasure.isCompact_of_isSeqCompact [MeasurableSpace S] [BorelSpace S]
    {s : Set (LocallyFiniteMeasure S)} (hs : IsSeqCompact s) : IsCompact s := by
  obtain ⟨g, hg⟩ := exists_seq_compactlySupported_forall_integral_eq_imp_eq S
  refine hs.isCompact_of_injOn
    (f := fun (μ : LocallyFiniteMeasure S) n ↦ ∫ y, g n y ∂(μ : Measure S))
    (continuous_pi fun n ↦ continuous_integral (g n)).continuousOn
    fun μ _ ν _ h ↦ ext (hg (congrFun h))

end TauCeti
