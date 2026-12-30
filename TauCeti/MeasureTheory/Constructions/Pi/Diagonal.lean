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
# Nullity of the constant diagonal under finite product measures

For a finite product of at least two σ-finite real measures with null singletons, the
Cauchy–Schwarz equality locus
`{x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2}` — where all coordinates
coincide — has product measure zero
(`TauCeti.measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero`).

## Main results

* `TauCeti.measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero`: under `Measure.pi μ` for σ-finite
  atomless real measures `μ : ι → Measure ℝ` with `2 ≤ Fintype.card ι`, the event
  `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` has measure zero.
-/

public section

open MeasureTheory

namespace TauCeti

/-- For at least two σ-finite real measures with null singletons, the Cauchy–Schwarz equality
event `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` (where all coordinates coincide) has
product measure zero. -/
theorem measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (h2 : 2 ≤ Fintype.card ι) :
    Measure.pi μ
      {x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2} = 0 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  have hne : ∀ᵐ x ∂Measure.pi μ, x a ≠ x b :=
    (Measure.quasiMeasurePreserving_eval_pair μ hab).ae (Measure.ae_fst_ne_snd_prod (μ a) (μ b))
  refine measure_mono_null (fun x (hEq : (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2) ↦
    ?_) (ae_iff.mp hne)
  have hall := Multiset.eq_of_sq_sum_eq_card_mul_sum_sq (Finset.univ.val.map x) (by
    rw [Multiset.card_map, Multiset.map_map]
    simpa only [Finset.sum_eq_multiset_sum, ← Finset.card_univ, Finset.card_def,
      Function.comp_def] using hEq)
  exact not_not.mpr (hall (x a) (Multiset.mem_map_of_mem x (Finset.mem_univ a))
    (x b) (Multiset.mem_map_of_mem x (Finset.mem_univ b)))

end TauCeti
