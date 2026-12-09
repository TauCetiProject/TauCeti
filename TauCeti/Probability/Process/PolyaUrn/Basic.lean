/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Data.Fintype.Fiber
public import TauCeti.Probability.Exchangeability.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite-colour Pólya urns

In a Pólya urn, each draw selects a colour with probability proportional to its current
weight and adds one to that weight. The law of the first `n` draws can be specified directly
by the probability of each word. The resulting probability is a quotient of rising factorials
and depends only on the number of occurrences of each colour, so the draws are exchangeable.

The two-colour word formula and exchangeability appear in R. Pemantle,
*A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
§2.2, equation (2.5) and Lemma 2.5.
-/

public section

noncomputable section

open Function (occCount)
open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The probability of an ordered word in the Pólya urn with initial weights `a`.
At position `i`, the numerator is the initial weight of the drawn colour plus its count in
the preceding positions, and the denominator is the total initial weight plus `i`.
The formula also defines a value for arbitrary weights, using the ambient division. -/
def polyaWordProb {K : Type*} [Semifield K] (a : ι → K) (w : Fin n → ι) : K :=
  ∏ i : Fin n, (a (w i) + occCount (Fin.take i.val i.isLt.le w) (w i)) /
    ((∑ c, a c) + i.val)

/-- The word probability is the product of the successive reinforced weight ratios. -/
theorem polyaWordProb_def {K : Type*} [Semifield K] (a : ι → K) (w : Fin n → ι) :
    polyaWordProb a w =
      ∏ i : Fin n, (a (w i) + occCount (Fin.take i.val i.isLt.le w) (w i)) /
        ((∑ c, a c) + i.val) := (rfl)

/-- The empty word has probability one. -/
@[simp]
theorem polyaWordProb_zero {K : Type*} [Semifield K] (a : ι → K) (w : Fin 0 → ι) :
    polyaWordProb a w = 1 := by
  simp [polyaWordProb_def]

/-- The probability of a word of length `n + 1` is the probability of its initial segment
times the reinforced weight ratio for its last colour. -/
theorem polyaWordProb_succ {K : Type*} [Semifield K] (a : ι → K) (w : Fin (n + 1) → ι) :
    polyaWordProb a w =
      polyaWordProb a (Fin.init w) *
        ((a (w (Fin.last n)) + occCount (Fin.init w) (w (Fin.last n))) / ((∑ c, a c) + n)) := by
  rw [polyaWordProb_def, Fin.prod_univ_castSucc, polyaWordProb_def]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.take_eq_init, Fin.take_init, Fin.init]

/-- Appending a colour multiplies the word probability by the next-draw weight ratio. -/
@[simp]
theorem polyaWordProb_snoc {K : Type*} [Semifield K] (a : ι → K) (w : Fin n → ι) (c : ι) :
    polyaWordProb a (Fin.snoc w c) =
      polyaWordProb a w * ((a c + occCount w c) / ((∑ j, a j) + n)) := by
  rw [polyaWordProb_succ, Fin.init_snoc, Fin.snoc_last]

/-- The word probability is the product of the rising factorials of the colour weights,
with lengths given by the colour counts, divided by the rising factorial of the total weight
with length `n`. The identity includes weights for which a denominator vanishes. -/
theorem polyaWordProb_eq {K : Type*} [Semifield K] (a : ι → K) (w : Fin n → ι) :
    polyaWordProb a w =
      (∏ c, (ascPochhammer K (occCount w c)).eval (a c)) /
        (ascPochhammer K n).eval (∑ c, a c) := by
  classical
  induction n with
  | zero =>
    simp [ascPochhammer_zero]
  | succ n ih =>
    rw [polyaWordProb_succ, ih, ascPochhammer_succ_eval, div_mul_div_comm]
    congr 1
    -- Only the rising factorial for the last colour acquires another factor.
    rw [← Finset.prod_ite_eq_of_mem Finset.univ (w (Fin.last n))
      (fun c ↦ a c + occCount (Fin.init w) c) (Finset.mem_univ _), ← Finset.prod_mul_distrib]
    simp_rw [← Function.occCount_castSucc w]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    by_cases hc : w (Fin.last n) = c
    · simp [hc, ascPochhammer_succ_eval, Fin.init_def, Function.comp_def]
    · simp [hc, Fin.init_def, Function.comp_def]

/-- Rearranging the positions of a word leaves its Pólya urn probability unchanged. -/
@[simp]
theorem polyaWordProb_comp_perm {K : Type*} [Semifield K] (a : ι → K) (w : Fin n → ι)
    (σ : Equiv.Perm (Fin n)) : polyaWordProb a (w ∘ σ) = polyaWordProb a w := by
  classical
  rw [polyaWordProb_eq, polyaWordProb_eq]
  congr 1
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [Function.occCount_eq_sum, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ if w i = c then 1 else 0)]

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]

/-- A measurable sequence is a Pólya urn with weights `a` when the weights are positive and
the event of spelling each finite prefix has the prescribed Pólya word probability. -/
structure IsPolyaUrn (μ : Measure Ω) (X : ℕ → Ω → ι) (a : ι → ℝ) : Prop where
  /-- The initial weight of each colour is positive. -/
  pos : ∀ c, 0 < a c
  /-- Each draw is measurable. -/
  measurable : ∀ i, Measurable (X i)
  /-- The real probability of each finite prefix is its Pólya word probability. -/
  measureReal_prefix {n : ℕ} (w : Fin n → ι) :
    μ.real {ω | ∀ i : Fin n, X i.val ω = w i} = polyaWordProb a w

namespace IsPolyaUrn

variable {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

/-- An urn's underlying measure is a probability measure, since the empty prefix has mass one. -/
theorem isProbabilityMeasure (h : IsPolyaUrn μ X a) : IsProbabilityMeasure μ := by
  have hmass : μ.real Set.univ = 1 := by
    simpa using h.measureReal_prefix (Fin.elim0 : Fin 0 → ι)
  have hfinite : μ Set.univ ≠ ∞ := by
    intro htop
    simp [measureReal_def, htop] at hmass
  exact ⟨by rw [← ofReal_measureReal hfinite, hmass, ENNReal.ofReal_one]⟩

variable [MeasurableSingletonClass ι]

/-- The mass of a singleton under the urn's prefix law is its Pólya word probability. -/
theorem prefixLaw_singleton (h : IsPolyaUrn μ X a) (w : Fin n → ι) :
    prefixLaw μ X n {w} = ENNReal.ofReal (polyaWordProb a w) := by
  have := h.isProbabilityMeasure
  rw [prefixLaw_singleton_eq_measure (fun i ↦ (h.measurable i.val).aemeasurable),
    ← h.measureReal_prefix w, ofReal_measureReal]

/-- The draws from a Pólya urn are exchangeable. -/
theorem exchangeable (h : IsPolyaUrn μ X a) : Exchangeable μ X := by
  intro n σ
  refine Measure.ext_of_singleton fun w ↦ ?_
  let e := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ι)
  have hmap : (prefixLaw μ X n).map e =
      blockLaw μ X (fun i : Fin n ↦ (σ i).val) := by
    rw [prefixLaw_def]
    exact map_blockLaw_reindex μ _ σ (fun i ↦ (h.measurable i).aemeasurable)
  have hinv : e.symm w = w ∘ σ.symm := rfl
  rw [← hmap, e.map_apply, ← e.image_symm, Set.image_singleton, hinv]
  simp only [h.prefixLaw_singleton, polyaWordProb_comp_perm]

end IsPolyaUrn

end TauCeti.Probability
