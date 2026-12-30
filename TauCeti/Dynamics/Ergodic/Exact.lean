/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import Mathlib.Dynamics.Ergodic.Ergodic
import TauCeti.Dynamics.Ergodic.MixingOfOrder.TrivialTail
import TauCeti.MeasureTheory.MeasurableSpace.Iterate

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
independent of `T^[n] ⁻¹' B`, and by induction exact maps are mixing of every order, in particular
strongly mixing (`TauCeti.IsExact.isMixingOfOrder`). The Gauss map is the main example: see
`TauCeti.isExact_gaussMap`.

## Main definitions

* `TauCeti.IsExact T μ`: `T` preserves `μ` and its tail σ-algebra is trivial modulo `μ`.

## Main statements

* `TauCeti.IsExact.measure_eq_zero_or_one`: for a probability measure (or `μ = 0`), the tail
  events of an exact map have measure `0` or `1`.
* `TauCeti.IsExact.ergodic`: exact maps are ergodic.
* `TauCeti.IsExact.isMixingOfOrder`: exact maps of a probability space are mixing of every order;
  order `1` is strong mixing.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  Appendix A.2.
* V. A. Rokhlin, *Exact endomorphisms of a Lebesgue space*, Izv. Akad. Nauk SSSR Ser. Mat. 25
  (1961), 499–530.
-/

public section

open MeasureTheory Filter

namespace TauCeti

variable {X : Type*} {mX : MeasurableSpace X} {T : X → X} {μ : Measure X}

/-- A map `T` is **exact** for a measure `μ` when it preserves `μ` and every set of its tail
σ-algebra `⨅ n, MeasurableSpace.comap (T^[n]) mX` is `μ`-null or `μ`-conull. -/
structure IsExact (T : X → X) (μ : Measure X) : Prop extends MeasurePreserving T μ μ where
  /-- The tail σ-algebra of `T` is trivial modulo `μ`. -/
  tail_trivial : ∀ ⦃s : Set X⦄, MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX] s →
    μ s = 0 ∨ μ sᶜ = 0

namespace IsExact

/-- For a probability measure (or `μ = 0`), every tail event of an exact map has measure `0` or
`1`. -/
theorem measure_eq_zero_or_one [IsZeroOrProbabilityMeasure μ] (h : IsExact T μ) {s : Set X}
    (hs : MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX] s) : μ s = 0 ∨ μ s = 1 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact Or.inl rfl
  rw [← prob_compl_eq_zero_iff (MeasurableSpace.iInf_comap_iterate_le T _ hs)]
  exact h.tail_trivial hs

/-- **Exact maps are ergodic.** A strictly invariant measurable set is the preimage of itself
under every iterate, hence a tail event. -/
theorem ergodic (h : IsExact T μ) : Ergodic T μ := by
  refine Ergodic.of_preimage_eq h.toMeasurePreserving fun s hs hTs ↦ ?_
  have htail : MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX] s :=
    MeasurableSpace.measurableSet_iInf.2 fun n ↦ ⟨s, hs, Function.IsFixedPt.preimage_iterate hTs n⟩
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  exact h.tail_trivial htail

/-- **Exact maps are mixing of all orders.** If `T` is exact for a probability measure `μ` (or
`μ = 0`), then `T` is mixing of every order `k`. Order `k = 1` is strong mixing:
`μ (A ∩ T^[n] ⁻¹' B) → μ A * μ B` for all measurable `A` and `B`
(`TauCeti.isMixingOfOrder_one_iff_tendsto`). -/
theorem isMixingOfOrder [IsZeroOrProbabilityMeasure μ] (h : IsExact T μ) (k : ℕ) :
    IsMixingOfOrder T μ k :=
  ⟨h.toMeasurePreserving, h.toMeasurePreserving.tendsto_measureReal_iInter_of_zero_or_one_iInf
    le_rfl h.measurable.comap_le (fun _ hs ↦ h.measure_eq_zero_or_one hs) k⟩

end IsExact

end TauCeti
