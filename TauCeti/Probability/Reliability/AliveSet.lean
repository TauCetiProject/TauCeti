/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Reliability.CoherentSystem

/-!
# The set of components alive at a time

When component `i` of a system has lifetime `x i`, the components alive at time `t` are those
with `t < x i`. For independent lifetimes of laws `ν i`, the probability that the set of alive
components is a working set of `W` is the reliability function of `W` at the survival
probabilities `(ν i).real (Ioi t)`.

## Main definitions

* `TauCeti.Reliability.aliveSet`: the set of components `i` with `t < x i`.

## Main statements

* `TauCeti.Reliability.aliveSet_preimage_singleton`: the lifetimes with alive set `s` form the box
  whose `i`-th side is `Ioi t` for `i ∈ s` and `Iic t` for `i ∉ s`.
* `TauCeti.Reliability.measureReal_aliveSet_mem`: under `Measure.pi ν`, the probability that
  `aliveSet t x ∈ W` is `reliability W fun i ↦ (ν i).real (Ioi t)`, for every family `W`.

## References

* P. Y. Mteza, *Bounds for the reliability of binary coherent systems*, MSc dissertation,
  University of the Witwatersrand, 2013, http://hdl.handle.net/10539/13430:
  Section 2.9.
-/

public section

open Finset MeasureTheory Set

namespace TauCeti.Reliability

variable {ι : Type*} [Fintype ι]

/-- The set of components alive at time `t` when component `i` has lifetime `x i`. -/
noncomputable def aliveSet (t : ℝ) (x : ι → ℝ) : Finset ι :=
  univ.filter fun i ↦ t < x i

/-- A component is alive at `t` exactly when its lifetime exceeds `t`. -/
@[simp]
theorem mem_aliveSet {t : ℝ} {x : ι → ℝ} {i : ι} : i ∈ aliveSet t x ↔ t < x i := by
  simp [aliveSet]

/-- The lifetimes whose alive set at `t` is `s` form a box. -/
theorem aliveSet_preimage_singleton [DecidableEq ι] (t : ℝ) (s : Finset ι) :
    aliveSet t ⁻¹' {s} = Set.univ.pi fun i ↦ if i ∈ s then Ioi t else Iic t := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Finset.ext_iff,
    mem_aliveSet]
  refine forall_congr' fun i ↦ ?_
  split_ifs with h <;> simp [h]

/-- With independent component lifetimes of laws `ν i`, the probability that the set of
components alive at `t` is a working set of `W` is the reliability function of `W` at the
component survival probabilities. -/
theorem measureReal_aliveSet_mem [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (W : Finset (Finset ι)) (t : ℝ) :
    (Measure.pi ν).real {x | aliveSet t x ∈ W} = reliability W fun i ↦ (ν i).real (Ioi t) := by
  have hbox (s : Finset ι) : MeasurableSet (aliveSet t ⁻¹' {s}) := by
    rw [aliveSet_preimage_singleton]
    refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iic
  have hset : {x | aliveSet t x ∈ W} = aliveSet t ⁻¹' (W : Set (Finset ι)) := by
    ext x
    simp
  rw [hset, ← sum_measureReal_preimage_singleton W fun s _ ↦ hbox s,
    reliability_eq_sum_prod_ite]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [aliveSet_preimage_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact (measureReal_def _ _).symm
  · rw [← measureReal_def, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]

end TauCeti.Reliability
