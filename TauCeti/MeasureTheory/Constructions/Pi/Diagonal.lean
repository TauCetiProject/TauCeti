/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod.Diagonal

/-!
# Coincidence of two coordinates is null under a finite product measure

Under a finite product of σ-finite measures on a common space, two distinct coordinates almost
surely differ as soon as the measure of one of them gives no mass to points. In particular, the
constant diagonal is null; for real coordinates it is the equality case of the Cauchy–Schwarz
inequality `(∑ k, x k) ^ 2 ≤ n * ∑ k, x k ^ 2`. If all the measures have null singletons, then
almost every point has pairwise distinct coordinates (`MeasureTheory.Measure.ae_injective_pi`).

## Main results

* `MeasureTheory.Measure.ae_eval_ne_eval`: for `i ≠ j`, almost every `x` under `Measure.pi μ`
  has `x i ≠ x j` when `μ j` has null singletons.
* `MeasureTheory.Measure.ae_injective_pi`: almost every `x` under `Measure.pi μ` is injective when
  every `μ i` has null singletons.
* `MeasureTheory.Measure.measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero`: the Cauchy–Schwarz equality
  event `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` is null under a product of at least two
  σ-finite real measures, one of which has null singletons.
-/

public section

namespace MeasureTheory.Measure

/-- Under a finite product of σ-finite measures on a common space, two distinct coordinates `i`
and `j` almost surely differ when `μ j` gives no mass to points. This compares two coordinates,
where Mathlib's `MeasureTheory.Measure.ae_eval_ne` compares one coordinate with a constant. -/
theorem ae_eval_ne_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableEq α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] {i j : ι} (hij : i ≠ j)
    [NullSingletonClass (μ j)] : ∀ᵐ x ∂Measure.pi μ, x i ≠ x j :=
  (quasiMeasurePreserving_eval_pair μ hij).ae (ae_fst_ne_snd_prod (μ i) (μ j))

/-- A finite product sample of σ-finite measures with null singletons has pairwise distinct
coordinates almost everywhere. That two given coordinates differ, which needs null singletons for
only one of the two measures, is `MeasureTheory.Measure.ae_eval_ne_eval`. -/
theorem ae_injective_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableEq α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ x ∂Measure.pi μ, Function.Injective x := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise]
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact .of_forall fun _ h ↦ (h hij).elim
  · exact (ae_eval_ne_eval μ hij).mono fun _ h _ ↦ h

/-- For at least two σ-finite real measures, one of which has null singletons, the Cauchy–Schwarz
equality event `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` (where all coordinates coincide)
has product measure zero. -/
theorem measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero {ι : Type*} [Fintype ι] [Nontrivial ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (i : ι) [NullSingletonClass (μ i)] :
    Measure.pi μ
      {x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2} = 0 := by
  obtain ⟨a, ha⟩ := exists_ne i
  refine measure_mono_null (fun x (hEq : (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2) ↦
    ?_) (ae_iff.mp (ae_eval_ne_eval μ ha))
  have hall := Multiset.eq_of_sq_sum_eq_card_mul_sum_sq (Finset.univ.val.map x) (by
    rw [Multiset.card_map, Multiset.map_map]
    simpa only [Finset.sum_eq_multiset_sum, ← Finset.card_univ, Finset.card_def,
      Function.comp_def] using hEq)
  exact not_not.mpr (hall (x a) (Multiset.mem_map_of_mem x (Finset.mem_univ a))
    (x i) (Multiset.mem_map_of_mem x (Finset.mem_univ i)))

end MeasureTheory.Measure
