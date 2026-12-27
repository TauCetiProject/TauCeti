/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Data.Fin.Tuple.Standardize
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Data.Fin.ProdLex
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Riffle shuffles

The `q`-shuffle `riffleShuffle q n` of a deck of `n` cards is the law of the standardization
`Tuple.standardize i` of a uniformly random word `i : Fin n → Fin q`. For `q = 2` it is the
model of Gilbert, Shannon and Reeds, and for general `q` the `q`-shuffle of Bayer and Diaconis.
For `q = 0` and `n ≥ 1` there is no word, and `riffleShuffle 0 n` is the zero measure.

The permutations `Equiv.Perm (Fin n)` carry a measurable structure given by instance arguments.

## Main definitions

* `TauCeti.Probability.riffleShuffle`: the law of the `q`-shuffle of `n` cards.

## Main statements

* `TauCeti.Probability.isProbabilityMeasure_riffleShuffle`: for `q ≠ 0`, the `q`-shuffle is a
  probability measure.
* `TauCeti.Probability.riffleShuffle_apply₀` computes the mass of a null-measurable set by
  counting the words whose standardizations lie in it.
* `TauCeti.Probability.sum_riffleShuffle_real_singleton_mul`: the average of a real function of
  permutations over the `q`-shuffle is its average over the standardizations of all words.
* `TauCeti.Probability.riffleShuffle_one_left`: the `1`-shuffle is the Dirac measure at the
  identity, the unit of the convolution.
* `TauCeti.Probability.riffleShuffle_mconv`: the convolution of the `a`-shuffle and the
  `b`-shuffle is the `a * b`-shuffle, for all `a` and `b`.
* `TauCeti.Probability.mconvolutionPower_riffleShuffle`: `k` successive `q`-shuffles are one
  `q ^ k`-shuffle.

## References

* R. P. Stanley, *Generalized riffle shuffles and quasisymmetric functions*,
  arXiv:math/9912025v4; Annals of Combinatorics 5 (2001), 479-491.
* J. Fulman, *The combinatorics of biased riffle shuffles*, arXiv:math/9712240v1;
  Combinatorica 18 (1998), 173-184.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Tuple
open scoped Finset

namespace TauCeti.Probability

/-- The `q`-shuffle of `n` cards: the law of the standardization of a uniformly random word of
length `n` on the alphabet `Fin q`. -/
def riffleShuffle (q n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure (Equiv.Perm (Fin n)) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin q))).map standardize

variable {n : ℕ}

theorem riffleShuffle_def (q n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    riffleShuffle q n =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin q))).map standardize :=
  (rfl)

/-- The `q`-shuffle is the image of the uniform law `uniformOn univ` on the words under
standardization. -/
theorem riffleShuffle_eq_map_uniformOn (q n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    riffleShuffle q n = (uniformOn (Set.univ : Set (Fin n → Fin q))).map standardize := by
  rw [riffleShuffle_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]

/-- For `q ≠ 0`, the `q`-shuffle is a probability measure. -/
instance isProbabilityMeasure_riffleShuffle (q n : ℕ) [NeZero q]
    [MeasurableSpace (Equiv.Perm (Fin n))] : IsProbabilityMeasure (riffleShuffle q n) := by
  rw [riffleShuffle_eq_map_uniformOn]
  infer_instance

/-- For `n ≠ 0` there is no word of length `n` on the empty alphabet `Fin 0`, so the `0`-shuffle
of `n` cards is the zero measure. -/
@[simp]
theorem riffleShuffle_zero_left [MeasurableSpace (Equiv.Perm (Fin n))] (hn : n ≠ 0) :
    riffleShuffle 0 n = 0 := by
  have : NeZero n := ⟨hn⟩
  rw [riffleShuffle_def, Measure.eq_zero_of_isEmpty (Measure.uniformOfFinset _), Measure.map_zero]

/-- The `1`-shuffle is the Dirac measure at the identity: the only word on `Fin 1` has the
identity as its standardization. -/
@[simp]
theorem riffleShuffle_one_left (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    riffleShuffle 1 n = Measure.dirac 1 := by
  classical
  have h1 : standardize (default : Fin n → Fin 1) = 1 :=
    standardize_eq_one_iff.2 fun _ _ _ ↦ (Subsingleton.elim _ _).le
  rw [riffleShuffle_eq_map_uniformOn, ← h1, ← Measure.map_dirac' .of_discrete]
  congr 1
  ext s hs
  rw [Set.univ_unique, uniformOn_singleton, Measure.dirac_apply' _ hs, Set.indicator_apply]
  simp

/-- The mass of a set `s` of permutations that is null-measurable for the `q`-shuffle is
the number of words standardizing to an element of `s`, divided by `q ^ n`. -/
theorem riffleShuffle_apply₀ [MeasurableSpace (Equiv.Perm (Fin n))] (q : ℕ)
    {s : Set (Equiv.Perm (Fin n))} [DecidablePred (· ∈ s)]
    (hs : NullMeasurableSet s (riffleShuffle q n)) :
    riffleShuffle q n s = #{i : Fin n → Fin q | standardize i ∈ s} / (q : ENNReal) ^ n := by
  rw [riffleShuffle_def] at hs ⊢
  rw [Measure.map_apply₀ Measurable.of_discrete.aemeasurable hs, Measure.uniformOfFinset_apply]
  simp

/-- The `q`-shuffle gives a measurable set `s` of permutations the mass
`#{i | standardize i ∈ s} / q ^ n`. -/
theorem riffleShuffle_apply [MeasurableSpace (Equiv.Perm (Fin n))] (q : ℕ)
    {s : Set (Equiv.Perm (Fin n))} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    riffleShuffle q n s = #{i : Fin n → Fin q | standardize i ∈ s} / (q : ENNReal) ^ n :=
  riffleShuffle_apply₀ q hs.nullMeasurableSet

/-- Averaging a real function `f` of permutations over the `q`-shuffle is averaging `f` of the
standardizations of the `qⁿ` words. -/
theorem sum_riffleShuffle_real_singleton_mul [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (q : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ w, (riffleShuffle q n).real {w} * f w =
      (∑ i : Fin n → Fin q, f (standardize i)) / (q : ℝ) ^ n := by
  rw [← Finset.sum_fiberwise Finset.univ standardize (fun i ↦ f (standardize i)), Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [measureReal_def, riffleShuffle_apply q (measurableSet_singleton w), Finset.sum_congr rfl
    fun i hi ↦ congrArg f (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
  simp only [Set.mem_singleton_iff, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]
  ring

/-- The bijection between pairs of words on `Fin a` and `Fin b` and words on `Fin (a * b)` that
sends `(i, j)` to the word `x ↦ (i (standardize j x), j x)`, read in `Fin (a * b)` through
`finProdFinEquiv`. -/
private def wordsProdEquiv (a b n : ℕ) :
    (Fin n → Fin a) × (Fin n → Fin b) ≃ (Fin n → Fin (a * b)) :=
  (Equiv.prodCongrLeft fun j ↦ Equiv.arrowCongr (standardize j).symm (Equiv.refl (Fin a))).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv))

private theorem wordsProdEquiv_apply (a b : ℕ) (p : (Fin n → Fin a) × (Fin n → Fin b))
    (x : Fin n) : wordsProdEquiv a b n p x = finProdFinEquiv (p.1 (standardize p.2 x), p.2 x) :=
  rfl

/-- The standardization of the word `wordsProdEquiv a b n (i, j)` is the product of the
standardizations of `i` and `j`. -/
private theorem standardize_wordsProdEquiv (a b : ℕ) (p : (Fin n → Fin a) × (Fin n → Fin b)) :
    standardize (wordsProdEquiv a b n p) = standardize p.1 * standardize p.2 := by
  rw [standardize_mul_standardize,
    ← standardize_comp_of_strictMono strictMono_finProdFinEquiv_ofLex]
  refine congrArg standardize (funext fun x ↦ ?_)
  simp only [wordsProdEquiv_apply, Function.comp_apply, ofLex_toLex]

/-- **Shuffles compose by multiplying the number of piles.** The convolution of the `a`-shuffle
and the `b`-shuffle is the `a * b`-shuffle. -/
@[simp]
theorem riffleShuffle_mconv (a b n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableMul₂ (Equiv.Perm (Fin n))] :
    riffleShuffle a n ∗ₘ riffleShuffle b n = riffleShuffle (a * b) n := by
  have hcomp : (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ p.1 * p.2) ∘
      Prod.map standardize standardize = standardize ∘ wordsProdEquiv a b n :=
    funext fun p ↦ (standardize_wordsProdEquiv a b p).symm
  rw [riffleShuffle_eq_map_uniformOn, riffleShuffle_eq_map_uniformOn,
    riffleShuffle_eq_map_uniformOn, Measure.mconv, Measure.map_prod_map _ _ .of_discrete
      .of_discrete, Measure.map_map measurable_mul .of_discrete, ← uniformOn_univ_prod, hcomp,
    ← Measure.map_map .of_discrete .of_discrete, Equiv.map_uniformOn_univ]

/-- The `k`-th convolution power of the `q`-shuffle, the law of `k` successive `q`-shuffles, is the
`q ^ k`-shuffle. -/
@[simp]
theorem mconvolutionPower_riffleShuffle (q n k : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableMul₂ (Equiv.Perm (Fin n))] :
    (riffleShuffle q n).mconvolutionPower k = riffleShuffle (q ^ k) n := by
  induction k with
  | zero => rw [Measure.mconvolutionPower_zero, pow_zero, riffleShuffle_one_left]
  | succ k ih => rw [Measure.mconvolutionPower_succ, ih, riffleShuffle_mconv, pow_succ]

end TauCeti.Probability
