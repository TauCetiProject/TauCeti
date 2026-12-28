/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Reliability.AliveSet
import Mathlib.Data.Fintype.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The lifetime of a system

When component `i` of a system `W` has lifetime `x i`, a working set `P` stays alive until the
first of its components fails, and the system works as long as some working set is alive. The
lifetime of the system is therefore the supremum, over the working sets, of the infimum of the
lifetimes in the set. For a monotone system it exceeds `t` exactly when the set of components
alive at `t` is a working set. So for independent component lifetimes the survival function of the
system is the reliability function at the survival functions of the components.

## Main definitions

* `TauCeti.Reliability.lifetime`: the lifetime `⨆ P : W, ⨅ i : P, x i` of the system `W`.

## Main statements

* `TauCeti.Reliability.lt_lifetime_iff`: for a monotone system, `t < lifetime W x` if and only if
  `aliveSet t x ∈ W`.
* `TauCeti.Reliability.lifetime_singleton_univ`, `TauCeti.Reliability.lifetime_parallelSystem`:
  the lifetime of the series system is the infimum of the component lifetimes, and that of the
  parallel system is their supremum.
* `TauCeti.Reliability.measurable_lifetime`: the system lifetime is a measurable function of the
  component lifetimes.
* `TauCeti.Reliability.measureReal_map_lifetime_Ioi`: for a monotone system with independent
  component lifetimes of laws `ν i`, the survival function of the system lifetime at `t` is
  `reliability W fun i ↦ (ν i).real (Ioi t)`.

## References

* P. Y. Mteza, *Bounds for the reliability of binary coherent systems*, MSc dissertation,
  University of the Witwatersrand, 2013, http://hdl.handle.net/10539/13430:
  Section 2.9.
-/

public section

open MeasureTheory Set

namespace TauCeti.Reliability

variable {ι : Type*}

/-- The lifetime of the system `W` when component `i` has lifetime `x i`: the supremum, over
the working sets, of the infimum of the lifetimes in the set. For a monotone system the family of
working sets is nonempty and so is every working set, so the supremum is a maximum and the infima
are minima. -/
noncomputable def lifetime (W : Finset (Finset ι)) (x : ι → ℝ) : ℝ :=
  ⨆ P : W, ⨅ i : (P : Finset ι), x i

/-- Unfolding lemma for `lifetime`. -/
theorem lifetime_def (W : Finset (Finset ι)) (x : ι → ℝ) :
    lifetime W x = ⨆ P : W, ⨅ i : (P : Finset ι), x i :=
  (rfl)

/-- The lifetime of a system is a measurable function of the lifetimes of its components. -/
@[fun_prop]
theorem measurable_lifetime (W : Finset (Finset ι)) : Measurable (lifetime W) :=
  Measurable.iSup fun _ ↦ Measurable.iInf fun _ ↦ measurable_pi_apply _

/-- The lifetime of the series system is the infimum of the component lifetimes, which is their
minimum when there is at least one component. -/
@[simp]
theorem lifetime_singleton_univ [Fintype ι] (x : ι → ℝ) :
    lifetime ({Finset.univ} : Finset (Finset ι)) x = ⨅ i, x i := by
  rw [lifetime_def, ciSup_unique]
  exact (Equiv.subtypeUnivEquiv Finset.mem_univ).iInf_congr fun _ ↦ rfl

variable [Fintype ι] {W : Finset (Finset ι)}

/-- A monotone system outlives time `t` exactly when the components alive at `t` form a working
set. -/
theorem lt_lifetime_iff (hW : IsMonotoneSystem W) {x : ι → ℝ} {t : ℝ} :
    t < lifetime W x ↔ aliveSet t x ∈ W := by
  have : Nonempty W := ⟨⟨Finset.univ, hW.univ_mem⟩⟩
  rw [lifetime_def, lt_ciSup_iff (Set.finite_range _).bddAbove]
  have key (P : W) : t < ⨅ i : (P : Finset ι), x i ↔ (P : Finset ι) ⊆ aliveSet t x := by
    have : Nonempty (P : Finset ι) := (Finset.ne_empty_iff_nonempty.1 fun h ↦
      hW.empty_notMem (h ▸ P.property)).to_subtype
    simp [Finite.lt_ciInf_iff, Finset.subset_iff]
  simp only [key]
  exact ⟨fun ⟨P, hP⟩ ↦ hW.isUpperSet hP P.property, fun h ↦ ⟨⟨_, h⟩, subset_rfl⟩⟩

/-- A monotone system lives at least as long as its shortest-lived component. -/
theorem le_lifetime (hW : IsMonotoneSystem W) {x : ι → ℝ} {c : ℝ} (hx : ∀ i, c ≤ x i) :
    c ≤ lifetime W x := by
  refine le_of_forall_lt fun t ht ↦ (lt_lifetime_iff hW).2 ?_
  rw [show aliveSet t x = Finset.univ by ext i; simpa using ht.trans_le (hx i)]
  exact hW.univ_mem

/-- The lifetime of the parallel system is the supremum of the component lifetimes, which is their
maximum when there is at least one component. -/
@[simp]
theorem lifetime_parallelSystem (x : ι → ℝ) : lifetime (parallelSystem ι) x = ⨆ i, x i := by
  classical
  cases isEmpty_or_nonempty ι
  · have : IsEmpty (parallelSystem ι) := ⟨fun P ↦
      isEmptyElim (mem_parallelSystem.1 P.property).choose⟩
    simp [lifetime_def]
  · refine eq_of_forall_lt_iff fun t ↦ ?_
    rw [lt_lifetime_iff isCoherent_parallelSystem.isMonotoneSystem,
      lt_ciSup_iff (Set.finite_range _).bddAbove]
    simp [Finset.Nonempty]

/-- If no component of a monotone system can fail before time `c`, the system almost surely does
not fail before `c`. -/
theorem map_lifetime_Iio_eq_zero (hW : IsMonotoneSystem W) {ν : ι → Measure ℝ}
    [∀ i, SigmaFinite (ν i)] {c : ℝ} (hν : ∀ i, ν i (Iio c) = 0) :
    (Measure.pi ν).map (lifetime W) (Iio c) = 0 := by
  rw [Measure.map_apply (measurable_lifetime W) measurableSet_Iio]
  have h : ∀ᵐ x ∂Measure.pi ν, ∀ i, c ≤ x i :=
    Measure.ae_le_pi (f := fun _ _ ↦ c) (f' := fun _ ↦ id) fun i ↦
      (measure_eq_zero_iff_ae_notMem.1 (hν i)).mono fun _ ↦ not_lt.1
  exact measure_eq_zero_iff_ae_notMem.2 (h.mono fun _ hx ↦ (le_lifetime hW hx).not_gt)

/-- **Survival of a system.** For independent component lifetimes of laws `ν i`, the probability
that a monotone system outlives time `t` is its reliability function at the component survival
probabilities. -/
theorem measureReal_map_lifetime_Ioi [DecidableEq ι] (hW : IsMonotoneSystem W)
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (t : ℝ) :
    ((Measure.pi ν).map (lifetime W)).real (Ioi t) =
      reliability W fun i ↦ (ν i).real (Ioi t) := by
  rw [map_measureReal_apply (measurable_lifetime W) measurableSet_Ioi, ← measureReal_aliveSet_mem]
  simp only [preimage, mem_Ioi, lt_lifetime_iff hW]

end TauCeti.Reliability
