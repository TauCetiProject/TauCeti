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
# The Cauchy–Schwarz equality event is null under a finite product measure

For real coordinates, equality in the Cauchy–Schwarz inequality
`(∑ k, x k) ^ 2 ≤ n * ∑ k, x k ^ 2` holds exactly on the constant diagonal. Under a finite product
of at least two σ-finite measures this event is null as soon as one of the measures gives no mass
to points. If all the measures give no mass to points, then almost every point even has pairwise
distinct coordinates (`TauCeti.Probability.ae_injective_pi`).

## Main results

* `MeasureTheory.Measure.measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero`: the Cauchy–Schwarz equality
  event `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` is null under a product of at least two
  σ-finite real measures, one of which has null singletons.
-/

public section

namespace MeasureTheory.Measure

/-- For at least two σ-finite real measures, one of which has null singletons, the Cauchy–Schwarz
equality event `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` (where all coordinates coincide)
has product measure zero. -/
theorem measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero {ι : Type*} [Fintype ι] [Nontrivial ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (i : ι) [NullSingletonClass (μ i)] :
    Measure.pi μ
      {x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2} = 0 := by
  obtain ⟨a, ha⟩ := exists_ne i
  refine measure_mono_null (fun x (hEq : (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2) ↦
    ?_) (ae_iff.mp ((quasiMeasurePreserving_eval_pair μ ha).ae (ae_fst_ne_snd_prod (μ a) (μ i))))
  have hall := Multiset.eq_of_sq_sum_eq_card_mul_sum_sq (Finset.univ.val.map x) (by
    rw [Multiset.card_map, Multiset.map_map]
    simpa only [Finset.sum_eq_multiset_sum, ← Finset.card_univ, Finset.card_def,
      Function.comp_def] using hEq)
  exact not_not.mpr (hall (x a) (Multiset.mem_map_of_mem x (Finset.mem_univ a))
    (x i) (Multiset.mem_map_of_mem x (Finset.mem_univ i)))

end MeasureTheory.Measure
