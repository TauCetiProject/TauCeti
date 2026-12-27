/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
import TauCeti.Probability.MarkovChain.Lazy
import TauCeti.Probability.MarkovChain.TailInvariants
import TauCeti.Probability.RandomWalk.Group.Lazy
import TauCeti.Probability.RandomWalk.Group.TailEntropy
import TauCeti.Probability.RandomWalk.Group.Translation

/-!
# The entropy criterion for the Liouville property of a random walk

Let `μ` be a probability measure on a countable group `G`. The random walk with step law `μ` moves
from `x` to `x * g` with `g ∼ μ`; it has the Liouville property when every bounded harmonic
function, `u x = ∫ u (x * g) dμ(g)`, is constant. Kaimanovich, Vershik and Derriennic proved that
for an irreducible walk with `H(μ) < ∞` this happens exactly when the Avez entropy
`h(μ) = lim H(μ^{*n}) / n` vanishes. This file deduces the criterion from the corresponding one for
the tail σ-algebra of the walk.

* If `h(μ) = 0`, the tail σ-algebra is trivial from every start `x`
  (`MeasureTheory.Measure.markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero`), and so is the
  smaller invariant σ-algebra. The limit of a bounded harmonic `u` along the walk from `x` is
  then almost surely constant, so `u (x * g) = u x` for every `g` charged by `μ`. As this holds for
  every `x`, the elements that leave `u` invariant form a subgroup, and `u` is constant if the
  points charged by `μ` generate `G` as a group.
* If the walk has the Liouville property, its invariant σ-algebra is trivial from every start. Then
  so is that of the lazy walk, with step law `ν = (δ₁ + μ) / 2`, which has the same harmonic
  functions. Its tail σ-algebra is therefore trivial too, since the tail events of a lazy chain are
  invariant events up to null sets. So `h(ν) = 0`, and `h(ν) = h(μ) / 2`.

The first implication does not use `H(μ) < ∞`, which follows from `h(μ) = 0`, and needs only
generation as a group, which is weaker than irreducibility: the point mass at `1` on `ℤ` generates
`ℤ` as a group and its walk has the Liouville property, but the walk never moves left. Generation
cannot be dropped: the point mass at the identity has Avez entropy `0`, and every function is
harmonic for the walk that never moves. The second implication needs no generation hypothesis.
Triviality of the invariant σ-algebra, from one start or from all, is equivalent to `h(μ) = 0`
without any generation hypothesis.

## Main results

* `ProbabilityTheory.Kernel.IsHarmonic.apply_mul_eq_of_avezEntropy_eq_zero`: if the Avez entropy
  vanishes, bounded harmonic functions are invariant under the points charged by `μ`.
* `MeasureTheory.Measure.avezEntropy_eq_zero_of_forall_invariants_trivial`: if the invariant
  σ-algebra is trivial from every start, the Avez entropy vanishes.
* `MeasureTheory.Measure.hasLiouvilleProperty_of_avezEntropy_eq_zero` and
  `MeasureTheory.Measure.avezEntropy_eq_zero_of_hasLiouvilleProperty`: the two implications.
* `MeasureTheory.Measure.hasLiouvilleProperty_iff_avezEntropy_eq_zero`: the entropy criterion, and
  `MeasureTheory.Measure.invariants_trivial_iff_avezEntropy_eq_zero`: its form for the
  shift-invariant σ-algebra of the path space, for the walk from any start.

## References

* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490.
* Y. Derriennic, Quelques applications du théorème ergodique sous-additif, *Astérisque* 74
  (1980), 183–201.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.20, p. 481.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

section Monoid

variable {M : Type*} [Monoid M] [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M]
  [IsLeftCancelMul M] {μ : Measure M} [IsProbabilityMeasure μ]

/-- **Zero entropy makes bounded harmonic functions invariant under the steps.** Let `μ` be a
probability measure with Avez entropy `0` on a countable discrete left-cancellative monoid. A
bounded function `u` harmonic for the random walk with step law `μ` satisfies `u (x * g) = u x` for
every `x` and every `g` charged by `μ`. -/
theorem ProbabilityTheory.Kernel.IsHarmonic.apply_mul_eq_of_avezEntropy_eq_zero {u : M → ℝ}
    (hu : (multiplicativeWalk μ).IsHarmonic u) (hub : ∃ C, ∀ x, |u x| ≤ C)
    (hh : μ.avezEntropy = 0) {g : M} (hg : μ {g} ≠ 0) (x : M) : u (x * g) = u x := by
  -- Invariant events are tail events, which are trivial from `x` because the entropy vanishes.
  have h := hu.ae_eq_of_invariants_trivial (measurable_of_countable u) hub (x := x) fun A hA ↦
    markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ x hh (invariants_shift_le_pathTail A hA)
  rw [multiplicativeWalk_apply, ae_map_iff (by fun_prop) (Set.to_countable _).measurableSet,
    ae_iff_of_countable] at h
  exact h g hg

/-- **Trivial invariant events force zero entropy.** Let `μ` be a probability measure of finite
entropy on a countable discrete left-cancellative monoid. If for the random walk with step law `μ`,
from every start, each shift-invariant event has probability `0` or `1`, then the Avez entropy of
`μ` is `0`. -/
theorem MeasureTheory.Measure.avezEntropy_eq_zero_of_forall_invariants_trivial
    (hμ : countablePartitionEntropy μ id ≠ ∞)
    (htriv : ∀ x, ∀ A : Set (ℕ → M), MeasurableSet[MeasurableSpace.invariants (shift M)] A →
      markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1) : μ.avezEntropy = 0 := by
  -- It is enough to treat the lazy step law `ν`, as `h(ν) = h(μ) / 2`.
  suffices h : μ.lazyStep.avezEntropy = 0 by simpa using h
  have hν : countablePartitionEntropy μ.lazyStep id ≠ ∞ := by
    rw [Ne, ← avezEntropy_eq_top_iff, avezEntropy_lazyStep]
    exact (ENNReal.div_lt_top (mt avezEntropy_eq_top_iff.1 hμ) two_ne_zero).ne
  have hlazy (x : M) : 2⁻¹ ≤ multiplicativeWalk μ.lazyStep x {x} := by
    rw [multiplicativeWalk_lazyStep]
    exact Kernel.inv_two_le_lazyKernel_apply_of_mem _ rfl
  -- The invariant events of the lazy walk are trivial too, hence so are its tail events.
  refine (forall_pathTail_markovChainLaw_eq_zero_or_one_iff_avezEntropy_eq_zero _ 1 hν).1 <|
    (Kernel.pathTail_trivial_iff_invariants_trivial_of_tendsto_tvDist
      (Kernel.tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy hlazy) _).2 ?_
  simp only [multiplicativeWalk_lazyStep]
  exact Kernel.forall_invariants_trivial_lazyKernel_iff.2 htriv 1

/-- **The Liouville property forces zero entropy.** If `μ` is a probability measure of finite
entropy on a countable discrete left-cancellative monoid and the random walk with step law `μ` has
the Liouville property, then the Avez entropy of `μ` is `0`. -/
theorem MeasureTheory.Measure.avezEntropy_eq_zero_of_hasLiouvilleProperty
    (hμ : countablePartitionEntropy μ id ≠ ∞)
    (hL : (multiplicativeWalk μ).HasLiouvilleProperty) : μ.avezEntropy = 0 :=
  avezEntropy_eq_zero_of_forall_invariants_trivial hμ fun _ _ ↦
    Kernel.invariants_trivial_of_hasLiouvilleProperty hL _

end Monoid

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
  {μ : Measure G} [IsProbabilityMeasure μ]

/-- **Zero entropy gives the Liouville property.** If the points charged by `μ` generate the
countable group `G` as a group and the Avez entropy of `μ` is `0`, then every bounded harmonic
function of the random walk with step law `μ` is constant. -/
theorem hasLiouvilleProperty_of_avezEntropy_eq_zero
    (hgen : Subgroup.closure {g | μ {g} ≠ 0} = ⊤) (hh : μ.avezEntropy = 0) :
    (multiplicativeWalk μ).HasLiouvilleProperty := by
  refine Kernel.hasLiouvilleProperty_iff.2 fun u _ hub hu x y ↦ ?_
  -- The elements that leave `u` invariant form a subgroup containing the points charged by `μ`.
  have hinv (s : G) : ∀ z, u (z * s) = u z := by
    have hs : s ∈ Subgroup.closure {g | μ {g} ≠ 0} := hgen ▸ Subgroup.mem_top s
    induction hs using Subgroup.closure_induction with
    | mem g hg => exact hu.apply_mul_eq_of_avezEntropy_eq_zero hub hh hg
    | one => simp
    | mul a b _ _ ha hb => exact fun z ↦ by rw [← mul_assoc, hb, ha]
    | inv a _ ha => exact fun z ↦ by rw [← ha (z * a⁻¹), inv_mul_cancel_right]
  simpa using hinv (y⁻¹ * x) y

/-- **The entropy criterion of Kaimanovich, Vershik and Derriennic.** Let `μ` be a probability
measure of finite entropy on a countable group, which the points charged by `μ` generate as a group.
The random walk with step law `μ` has the Liouville property exactly when the Avez entropy of `μ`
is `0`. -/
theorem hasLiouvilleProperty_iff_avezEntropy_eq_zero
    (hgen : Subgroup.closure {g | μ {g} ≠ 0} = ⊤) (hμ : countablePartitionEntropy μ id ≠ ∞) :
    (multiplicativeWalk μ).HasLiouvilleProperty ↔ μ.avezEntropy = 0 :=
  ⟨avezEntropy_eq_zero_of_hasLiouvilleProperty hμ,
    hasLiouvilleProperty_of_avezEntropy_eq_zero hgen⟩

/-- **The entropy criterion for the invariant σ-algebra.** For the random walk on a countable group
whose step law `μ` has finite entropy, and any start `x`, every shift-invariant event has
probability `0` or `1` exactly when the Avez entropy of `μ` is `0`. The points charged by `μ` need
not generate the group. -/
theorem invariants_trivial_iff_avezEntropy_eq_zero
    (hμ : countablePartitionEntropy μ id ≠ ∞) (x : G) :
    (∀ A : Set (ℕ → G), MeasurableSet[MeasurableSpace.invariants (shift G)] A →
      markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1) ↔ μ.avezEntropy = 0 :=
  -- By left translation, triviality from `x` is triviality from every start.
  ⟨fun h ↦ avezEntropy_eq_zero_of_forall_invariants_trivial hμ fun y ↦
      (forall_invariants_markovChainLaw_dirac_multiplicativeWalk_eq_zero_or_one_iff μ x y).1 h,
    fun hh A hA ↦ markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ x hh
      (invariants_shift_le_pathTail A hA)⟩

end MeasureTheory.Measure
