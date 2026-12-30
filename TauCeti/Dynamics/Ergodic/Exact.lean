/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import Mathlib.Dynamics.Ergodic.Ergodic
import TauCeti.MeasureTheory.MeasurableSpace.Iterate
import TauCeti.Probability.Martingale.Convergence

/-!
# Exact endomorphisms

A map `T : X → X` preserving a measure `μ` is *exact* (`TauCeti.IsExact T μ`) when its tail
σ-algebra `⨅ n, MeasurableSpace.comap (T^[n]) mX` is trivial modulo `μ`: every set measurable for
it is null or conull. A set of the tail σ-algebra is, for every `n`, the preimage under `T^[n]` of
a measurable set, so it is an event that depends only on the far future of an orbit. Exactness is
the analogue for noninvertible maps of the K-property (`TauCeti.IsKSystem`).

A strictly invariant measurable set `s = T ⁻¹' s` is the preimage of itself under every iterate,
so it lies in the tail σ-algebra: exact maps are ergodic (`TauCeti.IsExact.ergodic`). For a
probability measure, Lévy's downward theorem along the decreasing σ-algebras
`MeasurableSpace.comap (T^[n]) mX` shows that every measurable set `A` is asymptotically
independent of `T^[n] ⁻¹' B`, so exact maps are strongly mixing
(`TauCeti.IsExact.isMixingOfOrder_one`). The Gauss map is the main example: see
`TauCeti.isExact_gaussMap`.

## Main definitions

* `TauCeti.IsExact T μ`: `T` preserves `μ` and its tail σ-algebra is trivial modulo `μ`.

## Main statements

* `TauCeti.IsExact.measure_eq_zero_or_one`: for a probability measure, the tail events of an
  exact map have measure `0` or `1`.
* `TauCeti.IsExact.ergodic`: exact maps are ergodic.
* `TauCeti.IsExact.isMixingOfOrder_one`: exact maps of a probability space are strongly mixing.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  Appendix A.2.
* V. A. Rokhlin, *Exact endomorphisms of a Lebesgue space*, Izv. Akad. Nauk SSSR Ser. Mat. 25
  (1961), 499–530.
-/

public section

open MeasureTheory Filter Topology

namespace TauCeti

variable {X : Type*} {mX : MeasurableSpace X} {T : X → X} {μ : Measure X}

/-- A map `T` is **exact** for a measure `μ` when it preserves `μ` and every set of its tail
σ-algebra `⨅ n, MeasurableSpace.comap (T^[n]) mX` is `μ`-null or `μ`-conull. -/
structure IsExact (T : X → X) (μ : Measure X) : Prop extends MeasurePreserving T μ μ where
  /-- The tail σ-algebra of `T` is trivial modulo `μ`. -/
  tail_trivial : ∀ ⦃s : Set X⦄, MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX] s →
    μ s = 0 ∨ μ sᶜ = 0

/-- The tail σ-algebra of a measurable map is a sub-σ-algebra. -/
private theorem iInf_comap_iterate_le (hT : Measurable T) :
    (⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX) ≤ mX :=
  (iInf_le _ 0).trans (hT.comap_iterate_le le_rfl 0)

namespace IsExact

/-- For a probability measure, every tail event of an exact map has measure `0` or `1`. -/
theorem measure_eq_zero_or_one [IsProbabilityMeasure μ] (h : IsExact T μ) {s : Set X}
    (hs : MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX] s) : μ s = 0 ∨ μ s = 1 := by
  rw [← prob_compl_eq_zero_iff (iInf_comap_iterate_le h.measurable _ hs)]
  exact h.tail_trivial hs

/-- **Exact maps are ergodic.** A strictly invariant measurable set is the preimage of itself
under every iterate, hence a tail event. -/
theorem ergodic (h : IsExact T μ) : Ergodic T μ := by
  refine Ergodic.of_preimage_eq h.toMeasurePreserving fun s hs hTs ↦ ?_
  have htail : MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX] s :=
    MeasurableSpace.measurableSet_iInf.2 fun n ↦ ⟨s, hs, Function.IsFixedPt.preimage_iterate hTs n⟩
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  exact h.tail_trivial htail

/-- **Exact maps are strongly mixing.** If `T` is exact for a probability measure `μ` (or
`μ = 0`), then `μ (A ∩ T^[n] ⁻¹' B) → μ A * μ B` for all measurable `A` and `B`, that is, `T` is
mixing of order `1`. -/
theorem isMixingOfOrder_one [IsZeroOrProbabilityMeasure μ] (h : IsExact T μ) :
    IsMixingOfOrder T μ 1 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact IsMixingOfOrder.zero_measure h.measurable 1
  refine isMixingOfOrder_one_iff_tendsto.2 ⟨h.toMeasurePreserving, fun A B hA hB ↦ ?_⟩
  have hanti : Antitone fun n : ℕ ↦ MeasurableSpace.comap (T^[n]) mX :=
    MeasurableSpace.antitone_comap_iterate h.measurable.comap_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- `A` decorrelates from every set of `comap (T^[N]) mX`, which contains `T^[n] ⁻¹' B` for
  -- `n ≥ N`.
  obtain ⟨N, hN⟩ := exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf
    hanti (h.measurable.comap_iterate_le le_rfl 0) (fun s hs ↦ h.measure_eq_zero_or_one hs) hA
    (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hBN : MeasurableSet[MeasurableSpace.comap (T^[N]) mX] (T^[n] ⁻¹' B) :=
    hanti hn _ ⟨B, hB, rfl⟩
  rw [Real.dist_eq, ← (h.iterate n).measureReal_preimage hB.nullMeasurableSet]
  exact (hN _ hBN).trans_lt (half_lt_self hε)

end IsExact

end TauCeti
