/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Speed
import Mathlib.SetTheory.Cardinal.Free
import TauCeti.Examples.Probability.RandomWalk.Group.FundamentalInequality
import TauCeti.Probability.RandomWalk.Group.FreeGroup.SmallTime
import TauCeti.Probability.RandomWalk.Group.Irreducible
import TauCeti.Probability.RandomWalk.Group.TailEntropy

/-!
# The simple random walk on free groups of rank one and two

The simple random walk on the free group of rank `k` has speed `(k - 1)/k`. For `k ≥ 2` this is
positive. The two smallest ranks are worked out here.

* **Rank one**, the integers: the speed and the Avez entropy are `0` and every bounded harmonic
  function is constant. So the hypothesis `k ≥ 2` cannot be dropped from the theorem that the walk
  has nonconstant bounded harmonic functions.
* **Rank two**: the speed is `1/2`. The mean word lengths at times `1, 2, 3, 4` are
  `1, 3/2, 17/8, 21/8`. The law after two steps has entropy `(7/2) log 2`, which lies strictly
  between `H(μ) = log 4` and `2 H(μ)`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  (13.5), p. 429, and §14.1, p. 473.
-/

public section

open MeasureTheory Measure ProbabilityTheory Real
open TauCeti.Probability

namespace TauCeti.Examples.RandomWalk

/-! ### Rank one -/

section RankOne

variable {α : Type*} [Fintype α] [MeasurableSpace (FreeGroup α)]
  [MeasurableSingletonClass (FreeGroup α)]

/-- The simple random walk on the free group of rank one has speed `0`. -/
example [Unique α] [DecidableEq α] : (freeWalkStep α).walkSpeed (fun g ↦ (g.norm : ℝ)) = 0 := by
  simp

/-- The simple random walk on a free group of rank at most one has Avez entropy `0`. -/
theorem avezEntropy_freeWalkStep_of_subsingleton [Subsingleton α] :
    (freeWalkStep α).avezEntropy = 0 := by
  have hk : Fintype.card α ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 ‹_›
  refine le_antisymm (avezEntropy_freeWalkStep_le.trans_eq ?_) zero_le
  interval_cases Fintype.card α <;> norm_num

/-- **Rank one is Liouville.** Every bounded harmonic function of the simple random walk on a free
group of rank at most one is constant. -/
theorem hasLiouvilleProperty_multiplicativeWalk_freeWalkStep [Subsingleton α] :
    (freeWalkStep α).multiplicativeWalk.HasLiouvilleProperty := by
  classical
  have : MeasurableMul₂ (FreeGroup α) := ⟨measurable_of_countable _⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · refine Kernel.hasLiouvilleProperty_iff.2 fun u _ _ _ x y ↦ ?_
    rw [Subsingleton.elim x y]
  have : Kernel.IsIrreducible count (freeWalkStep α).multiplicativeWalk :=
    isIrreducible_count_multiplicativeWalk_freeGroup _ fun a ↦ by
      simp [ENNReal.mul_eq_top]
  -- zero entropy makes the tail trivial, hence the smaller invariant σ-algebra
  exact Kernel.hasLiouvilleProperty_of_invariants_trivial 1 fun A hA ↦
    markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero _ 1
      avezEntropy_freeWalkStep_of_subsingleton (invariants_shift_le_pathTail A hA)

end RankOne

/-! ### Rank two -/

section RankTwo

variable [MeasurableSpace (FreeGroup (Fin 2))] [MeasurableSingletonClass (FreeGroup (Fin 2))]

/-- The simple random walk on the free group of rank two has speed `1/2`. -/
example : (freeWalkStep (Fin 2)).walkSpeed (fun g ↦ (g.norm : ℝ)) = 1 / 2 := by
  norm_num

/-- After one step the mean word length is `1`. -/
example : ∫ g, (g.norm : ℝ) ∂(freeWalkStep (Fin 2)).mconvolutionPower 1 = 1 :=
  integral_norm_mconvolutionPower_one_freeWalkStep

/-- After two steps the mean word length is `3/2`. -/
example : ∫ g, (g.norm : ℝ) ∂(freeWalkStep (Fin 2)).mconvolutionPower 2 = 3 / 2 := by
  rw [integral_norm_mconvolutionPower_two_freeWalkStep]
  norm_num

/-- After three steps the mean word length is `17/8`. -/
example : ∫ g, (g.norm : ℝ) ∂(freeWalkStep (Fin 2)).mconvolutionPower 3 = 17 / 8 := by
  rw [integral_norm_mconvolutionPower_three_freeWalkStep]
  norm_num

/-- After four steps the mean word length is `21/8`. -/
example : ∫ g, (g.norm : ℝ) ∂(freeWalkStep (Fin 2)).mconvolutionPower 4 = 21 / 8 := by
  rw [integral_norm_mconvolutionPower_four_freeWalkStep]
  norm_num

/-- After two steps the walk is at `1` with probability `1/4`. -/
example : ((freeWalkStep (Fin 2)).mconvolutionPower 2).real {1} = 1 / 4 := by
  rw [measureReal_mconvolutionPower_two_freeWalkStep_singleton_one]
  norm_num

/-- After two steps the walk is at each reduced word of length two with probability `1/16`. -/
example {g : FreeGroup (Fin 2)} (hg : g.norm = 2) :
    ((freeWalkStep (Fin 2)).mconvolutionPower 2).real {g} = 1 / 16 := by
  have h1 : g ≠ 1 := by rintro rfl; simp at hg
  rw [measureReal_mconvolutionPower_two_freeWalkStep_singleton]
  norm_num [h1, hg]

/-- The law after two steps has entropy `(7/2) log 2`. -/
example :
    countablePartitionEntropy ((freeWalkStep (Fin 2)).mconvolutionPower 2) id =
      ENNReal.ofReal (7 / 2 * log 2) := by
  rw [countablePartitionEntropy_mconvolutionPower_two_freeWalkStep, Fintype.card_fin,
    show (2 * (2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
  congr 1
  norm_num
  ring

/-- The entropy after two steps lies strictly between `log 4`, the entropy of one step, and its
double. -/
example : log 4 < 7 / 2 * log 2 ∧ 7 / 2 * log 2 < 2 * log 4 := by
  have h : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  constructor <;> linarith [log_pos one_lt_two]

end RankTwo

end TauCeti.Examples.RandomWalk
