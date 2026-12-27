/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Orbit
public import Mathlib.SetTheory.Cardinal.Free
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Speed
import TauCeti.GroupTheory.FreeGroup.LetterPermutation
import TauCeti.GroupTheory.FreeGroup.StartsWith
import TauCeti.Probability.MarkovChain.Returns
import TauCeti.Probability.Process.Tail.ShiftInvariant

/-!
# The limiting first letter of the simple random walk on a free group

Let `α` be a finite type with `k = |α| ≥ 2` elements. The simple random walk on `FreeGroup α`, with
step law `TauCeti.freeWalkStep α`, visits `1` only finitely often, since its return probabilities
are summable. A step between two nontrivial elements does not change the first letter of the reduced
word, so almost surely the first letter of `Xₙ` is eventually constant. Automorphisms of the free
group that permute the `2k` letters preserve the step law, so for the walk started at `1` the
limiting first letter is uniformly distributed: each letter has probability `1 / (2k)`.

The event that the first letter is eventually a given letter does not change when the path is
shifted, so it is a tail event
(`TauCeti.Probability.measurableSet_invariants_shift_setOf_eventually_mem`,
`TauCeti.Probability.invariants_shift_le_pathTail`). Its probability `1 / (2k)` lies strictly
between `0` and `1`: this is an explicit tail event showing that the tail σ-algebra of the walk is
not trivial, as it must be for a walk of positive Avez entropy.

In rank one the first letter does not converge: the walk is the simple random walk on `ℤ`, which
changes sign infinitely often.

## Main results

* `TauCeti.isTransient_multiplicativeWalk_freeWalkStep`: for `k ≥ 2` every state of the walk is
  transient.
* `TauCeti.ae_existsUnique_eventually_mem_startsWith`: for `k ≥ 2`, from any initial law, almost
  surely the first letter of the walk is eventually constant.
* `TauCeti.measurePreserving_freeWalkStep`: an automorphism of the free group that preserves the
  word length preserves the step law.
* `TauCeti.markovChainLaw_freeWalkStep_setOf_eventually_mem_startsWith`: for `k ≥ 2` and the walk
  started at `1`, the first letter is eventually `w` with probability `1 / (2k)`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Chapter 14, for the tail and invariant σ-algebras of random walks on groups.
-/

public section

open MeasureTheory Measure ProbabilityTheory FreeGroup Filter TauCeti.Probability
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [Fintype α] [MeasurableSpace (FreeGroup α)]
  [MeasurableSingletonClass (FreeGroup α)]

/-- **Every state of the simple random walk on a free group of rank at least two is transient.** -/
theorem isTransient_multiplicativeWalk_freeWalkStep [Nontrivial α] (x : FreeGroup α) :
    (multiplicativeWalk (freeWalkStep α)).IsTransient x := by
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]
  have h := (summable_measureReal_mconvolutionPower_freeWalkStep_singleton_one
    (α := α)).tsum_ofReal_ne_top
  simpa [multiplicativeWalk_pow_apply_singleton] using h

/-- An automorphism of the free group that preserves the word length preserves the step law of the
simple random walk. -/
theorem measurePreserving_freeWalkStep [DecidableEq α] (e : MulAut (FreeGroup α))
    (he : ∀ g, (e g).norm = g.norm) :
    MeasurePreserving e (freeWalkStep α) (freeWalkStep α) := by
  refine ⟨.of_discrete, ext_of_singleton fun g ↦ ?_⟩
  have hpre : e ⁻¹' {g} = {e.symm g} := by
    ext x
    simp [MulEquiv.eq_symm_apply]
  rw [map_apply .of_discrete (measurableSet_singleton g), hpre, freeWalkStep_singleton,
    freeWalkStep_singleton, ← he, MulEquiv.apply_symm_apply]

variable [Nontrivial α] [DecidableEq α]

/-- **The first letter of the simple random walk converges.** On a free group of rank at least two,
from any initial law, almost surely there is exactly one letter with which the reduced word of the
walk begins at all large times. -/
theorem ae_existsUnique_eventually_mem_startsWith (ν : Measure (FreeGroup α)) :
    ∀ᵐ ω ∂markovChainLaw ν (multiplicativeWalk (freeWalkStep α)),
      ∃! w : α × Bool, ∀ᶠ n in atTop, ω n ∈ startsWith w := by
  have hstep : ∀ᵐ g ∂freeWalkStep α, ∃ x : α × Bool, g = mk [x] := by
    rw [freeWalkStep_eq_smul_sum_dirac]
    refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.2 fun x _ ↦ ?_) _
    exact (ae_dirac_iff .of_discrete).2 ⟨x, rfl⟩
  filter_upwards [ae_finite_setOf_eq_markovChainLaw ν _
      (Kernel.isTransient_iff_return_probability_lt_one.1
        (isTransient_multiplicativeWalk_freeWalkStep (1 : FreeGroup α))),
    ae_inv_mul_markovChainLaw_multiplicativeWalk ν hstep] with ω hfin hinc
  -- After the last visit to `1`, the first letter no longer changes.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfin.eventually_cofinite_notMem.filter_mono
    Nat.cofinite_eq_atTop.ge)
  obtain ⟨w, hw⟩ := exists_mem_startsWith_of_ne_one (hN N le_rfl)
  have hall (n : ℕ) (hn : N ≤ n) : ω n ∈ startsWith w := by
    induction n, hn using Nat.le_induction with
    | base => exact hw
    | succ n hn ih =>
      obtain ⟨x, hx⟩ := hinc n
      have hx : ω (n + 1) = ω n * mk [x] := by rw [← hx, mul_inv_cancel_left]
      rw [hx]
      exact (mul_mk_singleton_mem_startsWith_iff (hN n hn) (hx ▸ hN (n + 1) (by omega))).2 ih
  refine ⟨w, eventually_atTop.2 ⟨N, hall⟩, fun w' hw' ↦ ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop N).and hw').exists
  by_contra hne
  exact (startsWith.disjoint_iff_ne.2 hne).notMem_of_mem_left hn' (hall n hn)

/-- For the simple random walk started at `1`, the first letter is eventually `w` with the same
probability for every letter `w`. -/
private theorem markovChainLaw_freeWalkStep_setOf_eventually_mem_startsWith_eq (w w' : α × Bool) :
    markovChainLaw (dirac 1) (multiplicativeWalk (freeWalkStep α))
        {ω | ∀ᶠ n in atTop, ω n ∈ startsWith w} =
      markovChainLaw (dirac 1) (multiplicativeWalk (freeWalkStep α))
        {ω | ∀ᶠ n in atTop, ω n ∈ startsWith w'} := by
  obtain ⟨e, he, hew⟩ := exists_mulAut_apply_mk_singleton_eq w w'
  have hmeas := MeasurableSpace.invariants_le _ _
    (measurableSet_invariants_shift_setOf_eventually_mem (s := startsWith w') .of_discrete)
  have hmap := markovChainLaw_multiplicativeWalk_map_mulHom (dirac 1)
    (measurePreserving_freeWalkStep e he)
  rw [map_dirac' .of_discrete, _root_.map_one] at hmap
  have hem : Measurable fun (ω : ℕ → FreeGroup α) n ↦ e (ω n) :=
    measurable_pi_iff.2 fun n ↦ Measurable.of_discrete.comp (measurable_pi_apply n)
  conv_rhs => rw [← hmap, map_apply hem hmeas]
  simp only [Set.preimage_ofPred_eq, mulEquiv_apply_mem_startsWith_iff e he hew]

/-- **The limiting first letter is uniform.** For the simple random walk on a free group of rank
`k = |α| ≥ 2` started at `1`, and any of the `2k` letters `w`, the reduced word of the walk begins
with `w` at all large times with probability `1 / (2k)`. -/
theorem markovChainLaw_freeWalkStep_setOf_eventually_mem_startsWith (w : α × Bool) :
    markovChainLaw (dirac 1) (multiplicativeWalk (freeWalkStep α))
      {ω | ∀ᶠ n in atTop, ω n ∈ startsWith w} = (2 * Fintype.card α : ℝ≥0∞)⁻¹ := by
  set P := markovChainLaw (dirac 1) (multiplicativeWalk (freeWalkStep α))
  let A (w : α × Bool) : Set (ℕ → FreeGroup α) := {ω | ∀ᶠ n in atTop, ω n ∈ startsWith w}
  have hA (w : α × Bool) : MeasurableSet (A w) := MeasurableSpace.invariants_le _ _
    (measurableSet_invariants_shift_setOf_eventually_mem .of_discrete)
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun v v' hv ↦
    Set.disjoint_left.2 fun ω h h' ↦
      have ⟨_, hn, hn'⟩ := (Eventually.and h h').exists
      (startsWith.disjoint_iff_ne.2 hv).notMem_of_mem_left hn hn'
  -- The `2k` events are disjoint, equally likely, and cover almost every path.
  have hsum : ∑ v, P (A v) = 1 := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisj hA, ← measure_univ (μ := P)]
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [ae_existsUnique_eventually_mem_startsWith (dirac 1)] with ω hω
    exact Set.mem_iUnion.2 hω.exists
  rw [Finset.sum_congr rfl fun v _ ↦
    markovChainLaw_freeWalkStep_setOf_eventually_mem_startsWith_eq v w] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
    mul_comm] at hsum
  rw [ENNReal.eq_inv_of_mul_eq_one_left hsum]
  push_cast
  rw [mul_comm]

end TauCeti
