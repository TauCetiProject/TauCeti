/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.RandomWalk.Group.FundamentalInequality
public import TauCeti.Probability.RandomWalk.Group.TailEntropy
import TauCeti.GroupTheory.Finiteness
import TauCeti.Probability.MarkovChain.Lazy
import TauCeti.Probability.MarkovChain.TailInvariants
import TauCeti.Probability.RandomWalk.Group.Lazy

/-!
# The theorem of Kaimanovich, Vershik and Derriennic

Let `μ` be a probability measure on a countable discrete left-cancellative monoid `M`, for
instance a countable group, and consider the random walk that moves from `x` to `x * g` with
`g ∼ μ`, the Markov kernel `μ.multiplicativeWalk`, started at a point `x`. Write `h(μ)` for the
Avez entropy `MeasureTheory.Measure.avezEntropy`. If the walk is irreducible (every state reaches
every state) and `μ` has finite entropy `H(μ)`, the following are equivalent:

* every shift-invariant event of path space has probability `0` or `1`;
* the walk has the Liouville property: its bounded harmonic functions are constant;
* `h(μ) = 0`;
* every tail event of path space has probability `0` or `1`.

The first two are equivalent for any irreducible Markov kernel on a countable space
(`ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_invariants_trivial`), and the last two by the
entropy criterion for the tail
(`MeasureTheory.Measure.forall_pathTail_markovChainLaw_eq_zero_or_one_iff_avezEntropy_eq_zero`).
The link between them does not use irreducibility: for the walk started at any one point, if `H(μ) <
∞`, the invariant σ-algebra is trivial exactly when `h(μ) = 0`. If `h(μ) = 0`, all tail events are
trivial, and invariant events are tail events. The converse goes through the lazy step law `(δ₁ + μ)
/ 2` (`MeasureTheory.Measure.lazyStep`), whose walk is the lazy version of the walk of `μ`
(`MeasureTheory.Measure.multiplicativeWalk_lazyStep`). The lazy walk has the same bounded harmonic
functions as the walk of `μ` and reaches the same points, so its invariant σ-algebra is trivial from
the same starting points (`ProbabilityTheory.Kernel.invariants_trivial_lazyKernel_iff`); its tail
events agree almost surely with invariant events, because it is lazy; and its Avez entropy is `h(μ)
/ 2` (`MeasureTheory.Measure.avezEntropy_lazyStep`). So if the invariant σ-algebra of the walk of
`μ` is trivial, so is the tail of the lazy walk, and by the entropy criterion `h(μ) / 2 = 0`.

Neither direction between the Liouville property and `h(μ) = 0` needs all the hypotheses. The
Liouville property gives `h(μ) = 0` without irreducibility, provided `H(μ) < ∞`; and `h(μ) = 0`,
which forces `H(μ) < ∞`, gives the Liouville property of an irreducible walk. On a group it is
enough for the second direction that the points charged by `μ` generate the group as a group: if
`h(μ) = 0`, a bounded harmonic function `u` satisfies `u (x * g) = u x` for every `x` and every `g`
charged by `μ`, and the elements that leave `u` invariant form a subgroup. This is weaker than
irreducibility: the point mass at `1` on `ℤ` generates `ℤ` as a group, but its walk never moves
left. Combined with the fundamental inequality `h ≤ l v`, the irreducible case shows that an
irreducible walk on a group with a finite generating family, a step law with finite first moment and
speed `0` for the word length has the Liouville property.

Generation and finite entropy cannot be dropped. For the point mass at `0` on `ℤ` both σ-algebras
are trivial and `h = 0`, but every function is harmonic. A step law of infinite entropy has
`h = ∞`, while on a commutative group bounded harmonic functions can still all be constant.

## Main results

All declarations are in the namespace `MeasureTheory.Measure`, except the first and the last.

* `ProbabilityTheory.Kernel.IsHarmonic.apply_mul_eq_of_avezEntropy_eq_zero`: if `h(μ) = 0`, bounded
  harmonic functions are invariant under the points charged by `μ`.
* `avezEntropy_eq_zero_of_invariants_trivial`: if `H(μ) < ∞` and the invariant σ-algebra is trivial
  from some starting point, then `h(μ) = 0`.
* `invariants_trivial_iff_avezEntropy_eq_zero`: if `H(μ) < ∞`, then from any starting point the
  invariant σ-algebra is trivial exactly when `h(μ) = 0`.
* `avezEntropy_eq_zero_of_hasLiouvilleProperty`: if `H(μ) < ∞` and the walk has the Liouville
  property, then `h(μ) = 0`.
* `hasLiouvilleProperty_multiplicativeWalk_of_avezEntropy_eq_zero`: if the walk is irreducible and
  `h(μ) = 0`, it has the Liouville property.
* `hasLiouvilleProperty_multiplicativeWalk_iff_avezEntropy_eq_zero`: for an irreducible walk with
  `H(μ) < ∞`, the Liouville property holds exactly when `h(μ) = 0`.
* `hasLiouvilleProperty_multiplicativeWalk_of_closure_eq_top_of_avezEntropy_eq_zero` and
  `hasLiouvilleProperty_multiplicativeWalk_iff_avezEntropy_eq_zero_of_closure_eq_top`: the last two
  statements on a group that the points charged by `μ` generate as a group, in place of
  irreducibility.
* `tfae_hasLiouvilleProperty_multiplicativeWalk`: the theorem of Kaimanovich, Vershik and
  Derriennic, the equivalence of the four conditions above, from every starting point.
* `Group.Generators.hasLiouvilleProperty_of_walkSpeed_eq_zero`: for a finite generating family, an
  irreducible walk whose step law has finite first moment and speed `0` for the word length has
  the Liouville property.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.2, Theorem 14.20 and its proof, p. 481.
* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490, cited through Lyons and Peres.
* Y. Derriennic, Quelques applications du théorème ergodique sous-additif, *Astérisque* 74 (1980),
  183–201, cited through Lyons and Peres.
-/

public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel TauCeti TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {M : Type*} [Monoid M] [IsLeftCancelMul M] [MeasurableSpace M] [Countable M]
  [MeasurableSingletonClass M] {μ : Measure M} [IsProbabilityMeasure μ]

/-- **Zero entropy makes bounded harmonic functions invariant under the steps.** Let `μ` be a
probability measure with Avez entropy `0` on a countable discrete left-cancellative monoid. A
bounded function `u` harmonic for the random walk with step law `μ` satisfies `u (x * g) = u x` for
every `x` and every `g` charged by `μ`. -/
theorem IsHarmonic.apply_mul_eq_of_avezEntropy_eq_zero {u : M → ℝ}
    (hu : μ.multiplicativeWalk.IsHarmonic u) (hub : ∃ C, ∀ x, |u x| ≤ C)
    (h : μ.avezEntropy = 0) {g : M} (hg : μ {g} ≠ 0) (x : M) : u (x * g) = u x := by
  -- Invariant events are tail events, which are trivial from `x` because the entropy vanishes.
  have hx := hu.ae_eq_of_invariants_trivial (measurable_of_countable u) hub (x := x) (fun A hA ↦
    Measure.markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ x h
      (invariants_shift_le_pathTail A hA)) 1
  rw [pow_one, Measure.multiplicativeWalk_apply, ae_map_iff (by fun_prop)
    (Set.to_countable _).measurableSet, ae_iff_of_countable] at hx
  exact hx g hg

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

section Monoid

variable {M : Type*} [Monoid M] [IsLeftCancelMul M] [MeasurableSpace M] [Countable M]
  [MeasurableSingletonClass M] (μ : Measure M) [IsProbabilityMeasure μ]

/-- **Trivial invariant events force zero entropy.** Let `μ` be a probability measure of finite
entropy on a countable discrete left-cancellative monoid. If for the random walk with step law `μ`
started at some `x` each shift-invariant event has probability `0` or `1`, then the Avez entropy of
`μ` is zero. Irreducibility is not needed. -/
theorem avezEntropy_eq_zero_of_invariants_trivial (hH : countablePartitionEntropy μ id ≠ ∞) (x : M)
    (htriv : ∀ A, MeasurableSet[MeasurableSpace.invariants (shift M)] A →
      markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac x) μ.multiplicativeWalk A = 1) : μ.avezEntropy = 0 := by
  -- The lazy step law has finite entropy, since its Avez entropy `h(μ) / 2` is finite.
  have hH' : countablePartitionEntropy μ.lazyStep id ≠ ∞ := by
    rw [ne_eq, ← avezEntropy_eq_top_iff, avezEntropy_lazyStep, ENNReal.div_eq_top_iff]
    simpa [avezEntropy_eq_top_iff] using hH
  -- The invariant σ-algebra of the lazy walk is trivial too; since it is lazy, so is its tail
  -- σ-algebra.
  have htail : ∀ A, MeasurableSet[pathTail M] A →
      markovChainLaw (dirac x) μ.lazyStep.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac x) μ.lazyStep.multiplicativeWalk A = 1 := by
    simp only [multiplicativeWalk_lazyStep]
    rw [pathTail_trivial_iff_invariants_trivial_of_tendsto_tvDist
      (tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy fun _ ↦
        inv_two_le_lazyKernel_apply_of_mem _ rfl)]
    exact invariants_trivial_lazyKernel_iff.2 htriv
  have h := (forall_pathTail_markovChainLaw_eq_zero_or_one_iff_avezEntropy_eq_zero
    μ.lazyStep x hH').1 htail
  rw [avezEntropy_lazyStep, ENNReal.div_eq_zero_iff] at h
  exact h.resolve_right ENNReal.ofNat_ne_top

/-- **The entropy criterion for the invariant σ-algebra.** For the random walk on a countable
discrete left-cancellative monoid whose step law `μ` has finite entropy, and any start `x`, every
shift-invariant event has probability `0` or `1` exactly when the Avez entropy of `μ` is zero.
Irreducibility is not needed. -/
theorem invariants_trivial_iff_avezEntropy_eq_zero (hH : countablePartitionEntropy μ id ≠ ∞)
    (x : M) :
    (∀ A, MeasurableSet[MeasurableSpace.invariants (shift M)] A →
      markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
        markovChainLaw (dirac x) μ.multiplicativeWalk A = 1) ↔ μ.avezEntropy = 0 :=
  ⟨avezEntropy_eq_zero_of_invariants_trivial μ hH x, fun h A hA ↦
    markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ x h (invariants_shift_le_pathTail A hA)⟩

/-- **The Liouville property forces zero entropy.** On a countable discrete left-cancellative
monoid, if the step law `μ` has finite entropy and every bounded harmonic function of the walk is
constant, then the Avez entropy of `μ` is zero. Irreducibility is not needed. -/
theorem avezEntropy_eq_zero_of_hasLiouvilleProperty (hH : countablePartitionEntropy μ id ≠ ∞)
    (hL : μ.multiplicativeWalk.HasLiouvilleProperty) : μ.avezEntropy = 0 :=
  avezEntropy_eq_zero_of_invariants_trivial μ hH 1 fun _ hA ↦
    invariants_trivial_of_hasLiouvilleProperty hL _ hA

/-- **Zero entropy gives the Liouville property.** On a countable discrete left-cancellative
monoid, if the walk with step law `μ` is irreducible and the Avez entropy of `μ` is zero, then
every bounded harmonic function of the walk is constant. -/
theorem hasLiouvilleProperty_multiplicativeWalk_of_avezEntropy_eq_zero
    [IsIrreducible count μ.multiplicativeWalk] (h : μ.avezEntropy = 0) :
    μ.multiplicativeWalk.HasLiouvilleProperty :=
  -- Invariant events are tail events, which are trivial because the entropy vanishes.
  hasLiouvilleProperty_of_invariants_trivial 1 fun A hA ↦
    markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ 1 h (invariants_shift_le_pathTail A hA)

/-- **The entropy criterion for the Liouville property** (Kaimanovich–Vershik, Derriennic). On a
countable discrete left-cancellative monoid, if the walk with step law `μ` is irreducible and `μ`
has finite entropy, then the walk has the Liouville property exactly when the Avez entropy of `μ`
is zero. -/
theorem hasLiouvilleProperty_multiplicativeWalk_iff_avezEntropy_eq_zero
    [IsIrreducible count μ.multiplicativeWalk] (hH : countablePartitionEntropy μ id ≠ ∞) :
    μ.multiplicativeWalk.HasLiouvilleProperty ↔ μ.avezEntropy = 0 :=
  ⟨avezEntropy_eq_zero_of_hasLiouvilleProperty μ hH,
    hasLiouvilleProperty_multiplicativeWalk_of_avezEntropy_eq_zero μ⟩

/-- **The theorem of Kaimanovich, Vershik and Derriennic.** On a countable discrete
left-cancellative monoid, for instance a countable group, let the walk with step law `μ` be
irreducible, and let `μ` have finite entropy. Then for the walk started at any point `x` the
following are equivalent: every shift-invariant event has probability `0` or `1`; the walk has the
Liouville property; the Avez entropy of `μ` is zero; every tail event has probability `0` or
`1`. -/
theorem tfae_hasLiouvilleProperty_multiplicativeWalk [IsIrreducible count μ.multiplicativeWalk]
    (hH : countablePartitionEntropy μ id ≠ ∞) (x : M) :
    List.TFAE
      [∀ A, MeasurableSet[MeasurableSpace.invariants (shift M)] A →
          markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
            markovChainLaw (dirac x) μ.multiplicativeWalk A = 1,
        μ.multiplicativeWalk.HasLiouvilleProperty,
        μ.avezEntropy = 0,
        ∀ A, MeasurableSet[pathTail M] A →
          markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
            markovChainLaw (dirac x) μ.multiplicativeWalk A = 1] := by
  tfae_have 1 ↔ 2 := (hasLiouvilleProperty_iff_invariants_trivial x).symm
  tfae_have 2 ↔ 3 := hasLiouvilleProperty_multiplicativeWalk_iff_avezEntropy_eq_zero μ hH
  tfae_have 3 ↔ 4 :=
    (forall_pathTail_markovChainLaw_eq_zero_or_one_iff_avezEntropy_eq_zero μ x hH).symm
  tfae_finish

end Monoid

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- **Zero entropy gives the Liouville property of a generating walk.** If the points charged by `μ`
generate the countable group `G` as a group and the Avez entropy of `μ` is zero, then every bounded
harmonic function of the walk with step law `μ` is constant. The walk need not be irreducible. -/
theorem hasLiouvilleProperty_multiplicativeWalk_of_closure_eq_top_of_avezEntropy_eq_zero
    (hgen : Subgroup.closure {g | μ {g} ≠ 0} = ⊤) (h : μ.avezEntropy = 0) :
    μ.multiplicativeWalk.HasLiouvilleProperty := by
  refine hasLiouvilleProperty_iff.2 fun u _ hub hu x y ↦ ?_
  -- The elements that leave `u` invariant form a subgroup containing the points charged by `μ`.
  have hinv (s : G) : ∀ z, u (z * s) = u z := by
    have hs : s ∈ Subgroup.closure {g | μ {g} ≠ 0} := hgen ▸ Subgroup.mem_top s
    induction hs using Subgroup.closure_induction with
    | mem g hg => exact hu.apply_mul_eq_of_avezEntropy_eq_zero hub h hg
    | one => simp
    | mul a b _ _ ha hb => exact fun z ↦ by rw [← mul_assoc, hb, ha]
    | inv a _ ha => exact fun z ↦ by rw [← ha (z * a⁻¹), inv_mul_cancel_right]
  simpa using hinv (y⁻¹ * x) y

/-- **The entropy criterion for the Liouville property of a generating walk.** Let `μ` be a
probability measure of finite entropy on a countable group, which the points charged by `μ` generate
as a group. The walk with step law `μ` has the Liouville property exactly when the Avez entropy of
`μ` is zero. The walk need not be irreducible. -/
theorem hasLiouvilleProperty_multiplicativeWalk_iff_avezEntropy_eq_zero_of_closure_eq_top
    (hgen : Subgroup.closure {g | μ {g} ≠ 0} = ⊤) (hH : countablePartitionEntropy μ id ≠ ∞) :
    μ.multiplicativeWalk.HasLiouvilleProperty ↔ μ.avezEntropy = 0 :=
  ⟨avezEntropy_eq_zero_of_hasLiouvilleProperty μ hH,
    hasLiouvilleProperty_multiplicativeWalk_of_closure_eq_top_of_avezEntropy_eq_zero μ hgen⟩

end Group

end MeasureTheory.Measure

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι) [MeasurableSpace G]
  [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- **Speed zero gives the Liouville property.** For a finite generating family of a group and an
irreducible random walk whose step law has integrable word length, if the walk has speed `0` for
the word length, then every bounded harmonic function of the walk is constant. The converse fails:
a walk on `ℤ` with drift has positive speed and the Liouville property. -/
theorem hasLiouvilleProperty_of_walkSpeed_eq_zero
    [IsIrreducible Measure.count μ.multiplicativeWalk]
    (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ)
    (hl : μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)) = 0) :
    μ.multiplicativeWalk.HasLiouvilleProperty := by
  have : IsMulFG G := P.fg
  have : Countable G := IsMulFG.countable G
  exact μ.hasLiouvilleProperty_multiplicativeWalk_of_avezEntropy_eq_zero
    (P.avezEntropy_eq_zero_of_walkSpeed_eq_zero μ hint hl)

end Group.Generators
