/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Support
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.Algebra.BigOperators.Finset.Involution
import TauCeti.Algebra.Group.Submonoid.GroupCompletion
import TauCeti.Data.SignType.Cardinality
import TauCeti.LinearAlgebra.LinearIndependent.AddSubmonoidClosure
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.Span.AddMonoidHom

/-!
# Positive and negative roots

This file packages Mathlib's positivity predicate for a root-pairing base as the sets of positive
and negative root indices. It records their partition, their exchange under root negation, and the
fact that a simple reflection permutes the positive roots other than its own simple root.

A base `b` of a root pairing `P` is simultaneously a base `b.flip` of the flipped pairing `P.flip`,
so the same positivity predicate measures both a root against the simple roots and the
corresponding coroot against the simple coroots. The last part of the file proves that the two
measurements agree, so that a base and its flip have the same positive roots and the coroot of a
positive root is a nonnegative integer combination of the simple coroots.

## Main definitions

* `TauCeti.posRoots` is the set of positive roots relative to a base.
* `TauCeti.negRoots` is its complementary set of negative roots.
* `TauCeti.posRootsFinset` and `TauCeti.negRootsFinset` are the same two sets as finsets, for a
  finite root index type, so that they can be summed over.
* `TauCeti.posRootCone` is the additive monoid `Q⁺` of nonnegative integer combinations of the
  simple roots.

## Main results

* `TauCeti.image_reflectionPerm_self_posRoots` says root negation exchanges the two sets.
* `TauCeti.posRoots_map` and `TauCeti.negRoots_map` say an equivalence of root pairings carries
  the positive and negative roots of a base to those of the transported base.
* `TauCeti.ncard_posRoots_eq_natCard_div_two` says that, for a finite root index type, exactly
  half of the roots are positive, and `TauCeti.posRootsFinset_eq_filter`,
  `TauCeti.card_posRootsFinset` read `TauCeti.posRootsFinset` as the filter of the positivity
  predicate and its cardinality as the cardinality of `TauCeti.posRoots`.
* `RootPairing.two_mul_ncard_setOf_pos_add_ncard_setOf_eq_zero` counts the roots on which an
  additive map to a linearly ordered group is positive: they are half of the roots on which it does
  not vanish.
* `TauCeti.sum_toNat_eq_sum_posRootsFinset_natAbs` says that the positive parts of an odd integer
  function on the roots add up to its absolute values on the positive roots.
* `TauCeti.ncard_setOf_isPos_and_coroot'_ne_zero_eq_ncard_setOf_coroot'_neg` says the positive
  roots not orthogonal to a weight are as many as the roots pairing negatively with it.
* `RootPairing.root_reflectionPerm_self` says the root of the self-reflection of `i` is the
  negative of the root of `i`.
* `TauCeti.add_mem_posRoots` and `TauCeti.add_mem_negRoots` say each of the two sets is closed
  under those sums of its members that are again roots,
  `TauCeti.mem_posRoots_and_max_height_lt` says a root `jα + kβ` with `j, k > 0` and `α`, `β`
  positive is positive and taller than both, and
  `TauCeti.reflectionPerm_self_notMem_posRoots`, `TauCeti.reflectionPerm_self_notMem_negRoots` say
  neither contains a root together with its negative, and `TauCeti.not_isPos_of_root_eq_neg` says
  a root whose negative is positive is not positive.
* `TauCeti.eq_of_isPos_of_reflection_eq` says that, in a reduced root pairing, a positive root is
  determined by the effect of its reflection on any weight it moves;
  `RootPairing.ker_coroot'_eq_iff_of_mem_posRoots` and
  `RootPairing.ofIdx_eq_ofIdx_iff_of_mem_posRoots` deduce that distinct positive roots have
  distinct coroot hyperplanes and distinct reflections in the Weyl group.
* `TauCeti.bijOn_reflectionPerm_posRoots_diff_singleton` says a simple reflection permutes the
  positive roots other than its own simple root, and
  `TauCeti.sum_posRootsFinset_erase_comp_reflectionPerm` is the resulting reindexing rule for sums
  over those roots. `TauCeti.setOf_isPos_and_reflectionPerm_eq_image` says a simple reflection
  moves the positive roots satisfying a predicate that fails at `-αᵢ`, except `αᵢ`, and
  `TauCeti.ncard_setOf_isPos_and_reflectionPerm_add_one` counts them if the predicate holds at `αᵢ`;
  `TauCeti.ncard_setOf_isPos_and_coroot'_reflection_add_one` is the case of a predicate on the
  pairing with a weight. `TauCeti.reflectionPerm_mem_negRoots_diff_singleton_iff` says a simple
  reflection also preserves the negative roots other than the negative of its simple root. For a
  simple root `αᵢ`, a positive root `γ ≠ αᵢ` and `n > 0`,
  `TauCeti.mem_posRoots_of_root_eq_nsmul_reflectionPerm_self_add` and
  `TauCeti.ne_of_root_eq_nsmul_reflectionPerm_self_add` say a root `m(-αᵢ) + nγ` is positive and
  different from `αᵢ`, when `-αᵢ` and `γ` are linearly independent, and
  `TauCeti.ne_of_root_eq_nsmul_add` says a root `mα + nγ` with `n > 0` is not `α`, when `α` and
  `γ` are linearly independent.
* `TauCeti.mem_support_iff_isPos_and_forall_ne_add` says the simple roots are exactly the
  indecomposable positive roots: those that are not the sum of two positive roots.
* `RootPairing.Base.isPos_flip_iff` says a root is positive for a base exactly when its
  coroot is positive for that base, and `TauCeti.posRoots_flip` restates it for the sets.
  Both are cases of `RootPairing.Base.isPos_iff_of_reflectionPerm_eq`: positivity agrees for bases
  with the same simple indices of root pairings with the same reflection permutations.
* `TauCeti.mem_posRootCone_iff_exists_nat_of_bijOn` describes `Q⁺` by nonnegative integer
  coefficients indexed by any finite type in bijection with the simple roots, and
  `RootPairing.exists_mem_posRootCone_sub_eq_of_mem_rootSpan` says every element of the root lattice
  is a difference of two members of `Q⁺`.
* `RootPairing.Base.exists_supportEquiv_of_map_posRootCone_eq` says the simple roots are determined
  by `Q⁺`: an additive map, injective on `Q⁺`, that carries `Q⁺` onto the positive root cone of
  another base matches the simple roots.
* `TauCeti.mem_posRoots_iff_root_mem_posRootCone` says the positive roots are exactly the roots
  lying in `Q⁺`, and `RootPairing.Base.isPos_iff_root_mem_closure` spells that as membership in
  the additive submonoid generated by the simple roots,
  `TauCeti.isPointed_posRootCone` says `Q⁺` is pointed,
  `TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone` is the same fact as a cancellation rule,
  `TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone` specializes that to a positive root
  added to a member of `Q⁺`, and `TauCeti.sum_root_ne_zero_of_mem_posRoots` deduces that a nonempty
  sum of positive roots is nonzero.
* `TauCeti.sum_root_mem_posRootCone_of_subset` says the sum of a set of positive roots lies in `Q⁺`,
  and `TauCeti.sum_root_eq_zero_iff_of_subset` says it is zero exactly when the set is empty.
* `TauCeti.eq_of_nsmul_root_sub_root_mem_posRootCone` says that the only positive root lying below
  a natural multiple of a simple root, in the order defined by `Q⁺`, is that simple root itself.
* `TauCeti.one_le_height_of_mem_posRoots` says every positive root has height at least one, and
  `TauCeti.height_neg_of_mem_negRoots` says every negative root has negative height.
* `TauCeti.heightLinearMap_sum_nsmul_root` computes the height of a nonnegative integer
  combination of the simple roots, whence
  `TauCeti.exists_natCast_eq_heightLinearMap_of_mem_posRootCone`, that the height functional takes
  natural-number values on `Q⁺`, and
  `TauCeti.eq_zero_of_mem_posRootCone_of_heightLinearMap_eq_zero`, that zero is the only member of
  `Q⁺` of height zero.
* `TauCeti.exists_intCast_eq_coroot'_of_mem_posRootCone` says a coroot functional takes integer
  values on `Q⁺`, and `RootPairing.exists_intCast_eq_coroot'_of_forall_mem_support` says every
  coroot functional takes an integer value on a weight on which the simple ones do.
* `RootPairing.mul_coroot'_eq_of_forall_mem_support` extends scalar proportionality of simple coroot
  pairings to all coroots, and `TauCeti.smul_eq_self_of_forall_coroot'_eq_zero` says a weight killed
  by the simple coroots is fixed by the whole Weyl group.
* `RootPairing.map_nonneg_of_mem_posRootCone` says an additive map to an ordered monoid which is
  nonnegative on the simple roots is nonnegative on `Q⁺`, and
  `RootPairing.toLinearMap_apply_nonneg_of_mem_posRootCone` that a member of `Q⁺` is nonnegative
  at a point of the coweight space where every simple root is nonnegative.
  `TauCeti.toWeightBasis_repr_nonneg_of_mem_posRootCone` says its coordinates in the basis of
  simple roots are nonnegative.
* `RootPairing.coroot'_sum_nsmul_root_nonpos` says a natural combination of the simple roots
  other than `αₖ` pairs nonpositively with `αₖ^∨`.
* `TauCeti.exists_coroot_eq_sum_nat_of_mem_posRoots` says the coroot of a positive root is a
  nonnegative integer combination of the simple coroots, and
  `TauCeti.exists_coroot'_eq_sum_nat_of_mem_posRoots` restates that on the coroot functionals.

## Implementation notes

The indecomposability characterisation is stated with root vectors rather than with an index-level
sum, matching Mathlib's `RootPairing.Base.height_add` and `RootPairing.Base.IsPos.add`, whose
hypothesis is an equation between root vectors: an index-level statement would need a chosen index
for the sum, which need not be unique for a non-reduced pairing.

## References

The coroot-side positivity at the end of the file is the prerequisite of the fundamental-domain
argument; that argument is the one in J. E. Humphreys, *Introduction to Lie Algebras and
Representation Theory*, GTM 9, Ch. III, §10. The decomposition half of
`TauCeti.mem_support_iff_isPos_and_forall_ne_add` is the step that Mathlib currently performs only
inside the proof of `RootPairing.Base.IsPos.induction_on_add`, isolated here as a statement of its
own.
-/

public section

namespace RootPairing

/-- Negating a root index negates its root vector. -/
lemma root_neg_index {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) :
    letI := P.indexNeg;
    P.root (-i) = -P.root i := by
  let := P.indexNeg
  simp only [indexNeg_neg, root_reflectionPerm, reflection_apply_self]

/-- The root of the self-reflection of `i` is the negative of the root of `i`. -/
lemma root_reflectionPerm_self {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) :
    P.root (P.reflectionPerm i i) = -P.root i := by
  rw [root_reflectionPerm, reflection_apply_self]

end RootPairing

namespace TauCeti

open Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Root negation is an involution of the root index type: it is the `InvolutiveNeg` supplied by
`RootPairing.indexNeg`, written through the self-reflection permutation. -/
lemma reflectionPerm_self_involutive : Function.Involutive fun i : ι ↦ P.reflectionPerm i i := by
  let := P.indexNeg
  simpa only [← RootPairing.indexNeg_neg] using neg_involutive

/-- **Half of the roots on which an additive map does not vanish are positive for it.** For an
additive map `f` from the weight space of a finite root pairing to a linearly ordered group, twice
the number of roots positive for `f`, plus the number of roots on which `f` vanishes, is the number
of roots. In particular, any two additive maps that vanish on no root are positive on the same
number of roots, namely half of them. -/
theorem _root_.RootPairing.two_mul_ncard_setOf_pos_add_ncard_setOf_eq_zero [Finite ι]
    {A : Type*} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] (f : M →+ A) :
    2 * {i | 0 < f (P.root i)}.ncard + {i | f (P.root i) = 0}.ncard = Nat.card ι := by
  have hinv := reflectionPerm_self_involutive P
  have hneg : {i | f (P.root i) < 0}.ncard = {i | 0 < f (P.root i)}.ncard := by
    rw [← ncard_image_of_injective _ hinv.injective, hinv.image_eq_preimage_symm]
    congr 1
    ext i
    simp
  have h := SignType.ncard_fiber_zero_add_ncard_fiber_neg_add_ncard_fiber_pos
    fun i ↦ SignType.sign (f (P.root i))
  simp only [sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff, hneg] at h
  omega

/-- The positive roots relative to a base. -/
def posRoots [CharZero R] (b : P.Base) : Set ι := {i | b.IsPos i}

/-- The negative roots relative to a base. -/
def negRoots [CharZero R] (b : P.Base) : Set ι := {i | ¬ b.IsPos i}

variable [CharZero R] (b : P.Base)

/-- Membership in the set of positive roots. -/
@[simp]
lemma mem_posRoots (i : ι) : i ∈ posRoots P b ↔ b.IsPos i := Iff.rfl

/-- A positive root has height at least one. -/
theorem one_le_height_of_mem_posRoots {i : ι} (hi : i ∈ posRoots P b) : 1 ≤ b.height i := by
  rw [mem_posRoots, RootPairing.Base.isPos_iff] at hi
  omega

/-- Membership in the set of negative roots. -/
@[simp]
lemma mem_negRoots (i : ι) : i ∈ negRoots P b ↔ ¬ b.IsPos i := Iff.rfl

/-- A negative root has negative height. -/
theorem height_neg_of_mem_negRoots {i : ι} (hi : i ∈ negRoots P b) : b.height i < 0 :=
  lt_of_not_ge fun h => (mem_negRoots P b i).mp hi (b.isPos_iff'.mpr h)

/-- The complement of the positive roots is the set of negative roots. -/
@[simp]
lemma compl_posRoots : (posRoots P b)ᶜ = negRoots P b := by
  ext i
  simp only [Set.mem_compl_iff, mem_posRoots, mem_negRoots]

/-- The complement of the negative roots is the set of positive roots. -/
@[simp]
lemma compl_negRoots : (negRoots P b)ᶜ = posRoots P b := by
  ext i
  simp only [Set.mem_compl_iff, mem_posRoots, mem_negRoots, not_not]

section Map

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P₂ : RootPairing ι₂ R M₂ N₂}

/-- **An equivalence of root pairings carries positive roots to positive roots**: the positive
roots of the transported base `b.map e` are the images of the positive roots of `b`. -/
@[simp]
theorem posRoots_map (e : P.Equiv P₂) : posRoots P₂ (b.map e) = e.indexEquiv '' posRoots P b := by
  ext j
  rw [Equiv.image_eq_preimage_symm, mem_preimage, mem_posRoots, mem_posRoots,
    ← b.isPos_map_iff e, Equiv.apply_symm_apply]

/-- An equivalence of root pairings carries negative roots to negative roots. -/
@[simp]
theorem negRoots_map (e : P.Equiv P₂) : negRoots P₂ (b.map e) = e.indexEquiv '' negRoots P b := by
  rw [← compl_posRoots, ← compl_posRoots, posRoots_map, Equiv.image_compl]

end Map

/-- No root is both positive and negative. -/
lemma disjoint_posRoots_negRoots : Disjoint (posRoots P b) (negRoots P b) := by
  rw [Set.disjoint_left]
  simp

/-- Every root is either positive or negative. -/
lemma posRoots_union_negRoots : posRoots P b ∪ negRoots P b = Set.univ := by
  rw [← compl_posRoots]
  exact Set.union_compl_self _

/-- Every root is either positive or negative. -/
lemma mem_posRoots_or_mem_negRoots (i : ι) : i ∈ posRoots P b ∨ i ∈ negRoots P b := by
  classical
  exact em _

/-- A root is negative exactly when it is not positive. -/
lemma not_mem_posRoots_iff_mem_negRoots (i : ι) :
    i ∉ posRoots P b ↔ i ∈ negRoots P b := by
  rfl

/-- The positive roots form a finite set when the root index type is finite. -/
lemma posRoots_finite [Finite ι] : (posRoots P b).Finite := Set.toFinite _

/-- The negative roots form a finite set when the root index type is finite. -/
lemma negRoots_finite [Finite ι] : (negRoots P b).Finite := Set.toFinite _

/-- The positive roots of a base, as a finset, so that they can be summed over. -/
noncomputable def posRootsFinset [Finite ι] : Finset ι := (posRoots_finite P b).toFinset

/-- The negative roots of a base, as a finset, so that they can be summed over. -/
noncomputable def negRootsFinset [Finite ι] : Finset ι := (negRoots_finite P b).toFinset

/-- Membership in the finset of positive roots. -/
@[simp]
lemma mem_posRootsFinset [Finite ι] (i : ι) : i ∈ posRootsFinset P b ↔ i ∈ posRoots P b :=
  (posRoots_finite P b).mem_toFinset

/-- Membership in the finset of negative roots. -/
@[simp]
lemma mem_negRootsFinset [Finite ι] (i : ι) : i ∈ negRootsFinset P b ↔ i ∈ negRoots P b :=
  (negRoots_finite P b).mem_toFinset

/-- The finset of positive roots is the filter of the positivity predicate, which is the shape a
consumer that counts positive roots by `Finset.filter` meets them in. -/
lemma posRootsFinset_eq_filter [Fintype ι] [DecidablePred b.IsPos] :
    posRootsFinset P b = Finset.univ.filter fun i ↦ b.IsPos i := by
  ext i
  simp

/-- Counting the positive roots as a finset agrees with counting them as a set. -/
lemma card_posRootsFinset [Finite ι] : (posRootsFinset P b).card = (posRoots P b).ncard :=
  (Set.ncard_eq_toFinset_card _ (posRoots_finite P b)).symm

/-- Every simple root is positive. -/
lemma support_subset_posRoots : ↑b.support ⊆ posRoots P b := by
  intro i hi
  exact b.isPos_of_mem_support hi

/-- A nonempty root index type has a positive root. -/
lemma posRoots_nonempty [Nonempty ι] : (posRoots P b).Nonempty := by
  let := P.indexNeg
  obtain ⟨i⟩ := ‹Nonempty ι›
  rcases RootPairing.Base.IsPos.or_neg b i with hi | hi
  · exact ⟨i, hi⟩
  · exact ⟨-i, hi⟩

/-- The negative of a root is negative exactly when the root is positive. -/
lemma reflectionPerm_self_mem_negRoots_iff_mem_posRoots (i : ι) :
    P.reflectionPerm i i ∈ negRoots P b ↔ i ∈ posRoots P b := by
  let := P.indexNeg
  rw [← RootPairing.indexNeg_neg, mem_negRoots, mem_posRoots,
    RootPairing.Base.IsPos.neg_iff_not]
  exact not_not

/-- The self-reflection of a root is positive exactly when the root is negative. -/
@[simp]
lemma isPos_reflectionPerm_self_iff_mem_negRoots (i : ι) :
    b.IsPos (P.reflectionPerm i i) ↔ i ∈ negRoots P b := by
  let := P.indexNeg
  rw [← RootPairing.indexNeg_neg, mem_negRoots]
  exact RootPairing.Base.IsPos.neg_iff_not b i

/-- **Pairing the roots `±α`**: if `F` takes opposite integer values at opposite roots, the sum of
its positive parts over all roots is the sum of its absolute values over the positive roots. -/
lemma sum_toNat_eq_sum_posRootsFinset_natAbs [Fintype ι] {F : ι → ℤ}
    (hF : ∀ i, F (P.reflectionPerm i i) = -F i) :
    ∑ i, (F i).toNat = ∑ i ∈ posRootsFinset P b, (F i).natAbs := by
  classical
  rw [posRootsFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_eq_sum_of_involution _ (fun i ↦ P.reflectionPerm i i) (by simp)
    (fun i _ ↦ reflectionPerm_self_involutive P i) (fun i _ hi ↦ ?_) fun i _ _ ↦ ?_
  · have h : F i = 0 := by have := hF i; rw [hi] at this; omega
    simp [h]
  · simp only [hF, isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots]
    split_ifs <;> omega

/-- The negative of a negative root is positive. -/
lemma reflectionPerm_self_mem_posRoots_iff_mem_negRoots (i : ι) :
    P.reflectionPerm i i ∈ posRoots P b ↔ i ∈ negRoots P b := by
  exact (mem_posRoots P b _).trans (isPos_reflectionPerm_self_iff_mem_negRoots P b i)

/-- The negative of a root `j` is a positive root other than `i` exactly when `j` is a negative
root other than `-i`. -/
lemma reflectionPerm_self_mem_posRoots_diff_singleton_iff (i j : ι) :
    P.reflectionPerm j j ∈ posRoots P b \ {i} ↔ j ∈ negRoots P b \ {P.reflectionPerm i i} := by
  rw [Set.mem_sdiff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_singleton_iff,
    (reflectionPerm_self_involutive P).eq_iff, reflectionPerm_self_mem_posRoots_iff_mem_negRoots]

/-- Neither set contains a root together with its negative. -/
lemma reflectionPerm_self_notMem_posRoots {i : ι} (hi : i ∈ posRoots P b) :
    P.reflectionPerm i i ∉ posRoots P b := fun hcon =>
  (reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b i).mp hcon hi

/-- Neither set contains a root together with its negative. -/
lemma reflectionPerm_self_notMem_negRoots {i : ι} (hi : i ∈ negRoots P b) :
    P.reflectionPerm i i ∉ negRoots P b := fun hcon =>
  hi ((reflectionPerm_self_mem_negRoots_iff_mem_posRoots P b i).mp hcon)

variable {P b} in
/-- A root whose negative is a positive root is not positive. -/
theorem not_isPos_of_root_eq_neg {i j : ι} (hj : b.IsPos j) (h : P.root i = -P.root j) :
    ¬b.IsPos i := by
  rw [(RootPairing.root_eq_neg_iff P).1 h, isPos_reflectionPerm_self_iff_mem_negRoots,
    mem_negRoots, not_not]
  exact hj

variable {P b} in
/-- **The positive root label of a reflection is unique.** In a reduced root pairing, if the
reflections in two positive roots move a weight `x` to the same point, and that point is not `x`,
then the two roots are equal. -/
theorem eq_of_isPos_of_reflection_eq [P.IsReduced] {β γ : ι} (hβ : b.IsPos β) (hγ : b.IsPos γ)
    {x : M} (h : P.reflection β x = P.reflection γ x) (hx : P.reflection β x ≠ x) : β = γ := by
  have hc : P.coroot' β x • P.root β ≠ 0 := fun h0 ↦ hx (by rw [P.reflection_apply, h0, sub_zero])
  rw [P.reflection_apply, P.reflection_apply, sub_right_inj] at h
  -- The equality `⟨x, β^∨⟩ β = ⟨x, γ^∨⟩ γ` with a nonzero left side makes `β` and `γ` dependent.
  have hdep : ¬LinearIndependent R ![P.root β, P.root γ] := by
    rw [LinearIndependent.pair_iff]
    intro hli
    have h0 := hli (P.coroot' β x) (-P.coroot' γ x)
      (by rw [neg_smul, ← sub_eq_add_neg, h, sub_self])
    exact hc (by rw [h0.1, zero_smul])
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) β γ hdep with heq | heq
  · exact P.root.injective heq
  · -- The root `-γ` is not positive, so it cannot be `β`.
    have hneg : β = P.reflectionPerm γ γ := P.root.injective (by
      rw [heq, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
    exact ((isPos_reflectionPerm_self_iff_mem_negRoots P b γ).mp (hneg ▸ hβ) hγ).elim

/-- Two positive roots have the same coroot hyperplane if and only if they are equal. -/
theorem _root_.RootPairing.ker_coroot'_eq_iff_of_mem_posRoots [P.flip.IsReduced] {α β : ι}
    (hα : α ∈ posRoots P b) (hβ : β ∈ posRoots P b) :
    LinearMap.ker (P.coroot' α) = LinearMap.ker (P.coroot' β) ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases P.eq_or_eq_reflectionPerm_self_of_ker_coroot'_le h.le with rfl | rfl
  · rfl
  · exact absurd hβ (reflectionPerm_self_notMem_posRoots P b hα)

/-- Two positive roots define the same reflection in `P.weylGroup` if and only if they are equal. -/
theorem _root_.RootPairing.ofIdx_eq_ofIdx_iff_of_mem_posRoots [P.IsReduced] {α β : ι}
    (hα : α ∈ posRoots P b) (hβ : β ∈ posRoots P b) :
    RootPairing.weylGroup.ofIdx P α = RootPairing.weylGroup.ofIdx P β ↔ α = β := by
  refine ⟨fun h ↦ eq_of_isPos_of_reflection_eq (x := P.root α) hα hβ ?_ ?_, fun h ↦ h ▸ rfl⟩
  · simpa using congrArg (· • P.root α) h
  · intro hfix
    have hcor := congrArg (P.coroot' α) hfix
    rw [P.reflection_apply_self, map_neg, P.coroot_root_two] at hcor
    have h4 : ((2 + 2 : ℕ) : R) = 0 := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact neg_eq_iff_add_eq_zero.mp hcor
    exact Nat.cast_ne_zero.mpr (by decide : 2 + 2 ≠ 0) h4

/-- The positive roots are closed under addition: a root that is the sum of two positive roots is
positive, because heights add. -/
lemma add_mem_posRoots {i j k : ι} (hi : i ∈ posRoots P b) (hj : j ∈ posRoots P b)
    (hk : P.root k = P.root i + P.root j) : k ∈ posRoots P b :=
  RootPairing.Base.IsPos.add hi hj hk

variable {P b} in
/-- A root `jα + kβ` with `j, k > 0` and `α`, `β` positive is positive, of height larger than
those of `α` and `β`. -/
theorem mem_posRoots_and_max_height_lt {α β δ : ι} (hα : α ∈ posRoots P b)
    (hβ : β ∈ posRoots P b) {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hδ : P.root δ = j • P.root α + k • P.root β) :
    δ ∈ posRoots P b ∧ max (b.height α) (b.height β) < b.height δ := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int α
  obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int β
  have hfg : P.root δ = ∑ l ∈ b.support, ((j : ℤ) * f l + k * g l) • P.root l := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← hf, ← hg, hδ,
      natCast_zsmul]
  have hheight : b.height δ = j * b.height α + k * b.height β := by
    simp only [RootPairing.Base.height_eq_sum hf, RootPairing.Base.height_eq_sum hg,
      RootPairing.Base.height_eq_sum hfg, Finset.sum_add_distrib, Finset.mul_sum]
  have ha := one_le_height_of_mem_posRoots P b hα
  have hb := one_le_height_of_mem_posRoots P b hβ
  have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hlt : max (b.height α) (b.height β) < b.height δ := by
    rw [hheight, max_lt_iff]
    constructor <;> nlinarith [hj', hk', ha, hb]
  exact ⟨(mem_posRoots P b δ).mpr (b.isPos_iff.mpr
    ((lt_max_of_lt_left (by omega)).trans hlt)), hlt⟩

/-- The negative roots are closed under addition: a root that is the sum of two negative roots is
negative. -/
lemma add_mem_negRoots {i j k : ι} (hi : i ∈ negRoots P b) (hj : j ∈ negRoots P b)
    (hk : P.root k = P.root i + P.root j) : k ∈ negRoots P b := by
  rw [← isPos_reflectionPerm_self_iff_mem_negRoots] at hi hj ⊢
  refine RootPairing.Base.IsPos.add hi hj ?_
  simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  rw [hk]
  abel

/-- A positive root is a nonnegative natural-number combination of simple roots. -/
lemma exists_root_eq_sum_nat_of_mem_posRoots {i : ι} (hi : i ∈ posRoots P b) :
    ∃ f : ι → ℕ, f.support ⊆ b.support ∧
      P.root i = ∑ j ∈ b.support, f j • P.root j := by
  obtain ⟨f, hf, hpos | hneg⟩ := b.exists_root_eq_sum_nat_or_neg i
  · exact ⟨f, hf, hpos⟩
  · exfalso
    let g : ι → ℤ := fun j ↦ -(f j : ℤ)
    have hroot : P.root i = ∑ j ∈ b.support, g j • P.root j := by
      rw [hneg]
      simp only [g, Finset.sum_neg_distrib, neg_smul, Nat.cast_smul_eq_nsmul]
    have hheight : b.height i = ∑ j ∈ b.support, g j := b.height_eq_sum hroot
    rw [mem_posRoots, RootPairing.Base.isPos_iff] at hi
    rw [hheight] at hi
    have hnonpos : ∑ j ∈ b.support, g j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ by simp [g]
    exact (not_lt_of_ge hnonpos hi).elim

/-! ### The cone of nonnegative combinations of the simple roots -/

omit [CharZero R] in
/-- The **positive root cone** `Q⁺` of a base: the additive submonoid generated by the simple
roots, that is the set of nonnegative integer combinations of them. -/
def posRootCone : AddSubmonoid M := AddSubmonoid.closure (P.root '' b.support)

omit [CharZero R] in
/-- The positive root cone is the additive submonoid generated by the simple roots. -/
theorem posRootCone_def : posRootCone P b = AddSubmonoid.closure (P.root '' b.support) := by
  rw [posRootCone]

omit [CharZero R] in
/-- Membership in the positive root cone, spelled out as a nonnegative integer combination of the
simple roots. -/
theorem mem_posRootCone {v : M} :
    v ∈ posRootCone P b ↔ ∃ f : ι → ℕ, v = ∑ j ∈ b.support, f j • P.root j := by
  rw [posRootCone, ← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    Submodule.mem_span_image_finset_iff_exists_fun']
  exact exists_congr fun _ => eq_comm

omit [CharZero R] in
/-- Membership in the positive root cone, spelled out in coordinates indexed by a finite type `κ`
whose map `e` to the root indices is a bijection onto the simple roots. -/
theorem mem_posRootCone_iff_exists_nat_of_bijOn {κ : Type*} [Fintype κ] {e : κ → ι}
    (he : Set.BijOn e Set.univ b.support) {v : M} :
    v ∈ posRootCone P b ↔ ∃ c : κ → ℕ, v = ∑ i, c i • P.root (e i) := by
  constructor
  · intro hv
    obtain ⟨f, rfl⟩ := (mem_posRootCone P b).mp hv
    refine ⟨fun i ↦ f (e i), (Finset.sum_nbij e (fun i _ ↦ he.mapsTo trivial) ?_ ?_
      fun _ _ ↦ rfl).symm⟩
    · simpa only [Finset.coe_univ] using he.injOn
    · simpa only [Finset.coe_univ] using he.surjOn
  · rintro ⟨c, rfl⟩
    exact (posRootCone P b).sum_mem fun i _ ↦ (posRootCone P b).nsmul_mem
      (AddSubmonoid.subset_closure ⟨e i, he.mapsTo trivial, rfl⟩) _

omit [CharZero R] in
/-- **Every element of the root lattice is a difference of two members of the positive root
cone.** -/
theorem _root_.RootPairing.exists_mem_posRootCone_sub_eq_of_mem_rootSpan {v : M}
    (h : v ∈ P.rootSpan ℤ) : ∃ p ∈ posRootCone P b, ∃ q ∈ posRootCone P b, p - q = v := by
  rw [RootPairing.rootSpan, ← b.span_int_root_support, ← Submodule.span_closure,
    ← posRootCone_def, ← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure,
    AddSubmonoid.mem_groupClosure_iff] at h
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p, p.property, q, q.property, rfl⟩

variable {P} in
/-- **The simple roots are determined by the additive monoid they generate.** If an additive map is
injective on the positive root cone of `b` and carries it onto that of `c`, then it carries the
simple roots of `b` bijectively onto those of `c`. The two root pairings may have different
coefficient rings. -/
theorem _root_.RootPairing.Base.exists_supportEquiv_of_map_posRootCone_eq
    {ι₂ R₂ M₂ N₂ : Type*} [CommRing R₂] [CharZero R₂] [AddCommGroup M₂] [Module R₂ M₂]
    [AddCommGroup N₂] [Module R₂ N₂] {Q : RootPairing ι₂ R₂ M₂ N₂} (c : Q.Base) (f : M →+ M₂)
    (hf : InjOn f (posRootCone P b)) (h : (posRootCone P b).map f = posRootCone Q c) :
    ∃ e : b.support ≃ c.support, ∀ i : b.support, f (P.root i) = Q.root (e i) := by
  simp only [posRootCone_def, image_eq_range] at hf h
  rw [AddMonoidHom.map_mclosure, ← range_comp] at h
  have hv : LinearIndependent ℕ (f ∘ fun i : b.support ↦ P.root i) :=
    (b.linearIndepOn_root.linearIndependent.restrict_scalars' ℕ).map_injOn f.toNatLinearMap
      (by simpa [← Submodule.span_nat_eq_addSubmonoidClosure] using hf)
  have hw : LinearIndependent ℕ fun i : c.support ↦ Q.root i :=
    c.linearIndepOn_root.linearIndependent.restrict_scalars' ℕ
  have hrange := (hv.range_subset_of_closure_eq h.symm).antisymm (hw.range_subset_of_closure_eq h)
  exact ⟨.ofInjectiveRange _ _ hv.injective hw.injective hrange,
    fun i ↦ (Equiv.map_ofInjectiveRange_apply hv.injective hw.injective hrange i).symm⟩

/-- Every positive root lies in the positive root cone. -/
theorem root_mem_posRootCone_of_mem_posRoots {i : ι} (hi : i ∈ posRoots P b) :
    P.root i ∈ posRootCone P b :=
  let ⟨f, _, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b hi
  (mem_posRootCone P b).mpr ⟨f, hf⟩

/-- **A root is positive exactly when it lies in the positive root cone.** -/
theorem mem_posRoots_iff_root_mem_posRootCone {i : ι} :
    i ∈ posRoots P b ↔ P.root i ∈ posRootCone P b := by
  refine ⟨root_mem_posRootCone_of_mem_posRoots P b, fun hi => ?_⟩
  obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp hi
  have hroot : P.root i = ∑ j ∈ b.support, (f j : ℤ) • P.root j := by
    simp only [hf, natCast_zsmul]
  rw [mem_posRoots, RootPairing.Base.isPos_iff', b.height_eq_sum hroot]
  exact Finset.sum_nonneg fun j _ => Int.natCast_nonneg (f j)

variable {P b} in
/-- **The negative of a root lies in the positive root cone exactly when the root is negative.** -/
theorem neg_root_mem_posRootCone_iff {i : ι} : -P.root i ∈ posRootCone P b ↔ ¬ b.IsPos i := by
  rw [← RootPairing.root_reflectionPerm_self, ← mem_posRoots_iff_root_mem_posRootCone,
    reflectionPerm_self_mem_posRoots_iff_mem_negRoots, mem_negRoots]

variable {P} in
/-- **A root is positive exactly when it lies in the additive submonoid generated by the simple
roots.** -/
theorem _root_.RootPairing.Base.isPos_iff_root_mem_closure {i : ι} :
    b.IsPos i ↔ P.root i ∈ AddSubmonoid.closure (P.root '' b.support) :=
  mem_posRoots_iff_root_mem_posRootCone P b

omit [CharZero R] in
/-- **The height of a nonnegative integer combination of the simple roots** is the total number of
simple roots occurring in it, every simple root having height one. -/
theorem heightLinearMap_sum_nsmul_root [P.IsRootSystem] (f : ι → ℕ) :
    heightLinearMap P b (∑ j ∈ b.support, f j • P.root j)
      = ((∑ j ∈ b.support, f j : ℕ) : R) := by
  rw [map_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [map_nsmul, heightLinearMap_simpleRoot P b ⟨j, hj⟩, nsmul_eq_mul, mul_one]

omit [CharZero R] in
/-- **The height functional takes natural-number values on the positive root cone**: the height of
a nonnegative integer combination of simple roots is the total number of simple roots in it, every
simple root having height one. This is what makes the height of a cone member a legitimate
induction parameter. -/
theorem exists_natCast_eq_heightLinearMap_of_mem_posRootCone [P.IsRootSystem] {u : M}
    (hu : u ∈ posRootCone P b) : ∃ n : ℕ, heightLinearMap P b u = (n : R) := by
  obtain ⟨f, rfl⟩ := (mem_posRootCone P b).mp hu
  exact ⟨∑ j ∈ b.support, f j, heightLinearMap_sum_nsmul_root P b f⟩

/-- **The only member of the positive root cone of height zero is zero.** The height counts the
simple roots occurring in a member, so a member of height zero has no summand at all. -/
theorem eq_zero_of_mem_posRootCone_of_heightLinearMap_eq_zero [P.IsRootSystem] {u : M}
    (hu : u ∈ posRootCone P b) (hheight : heightLinearMap P b u = 0) : u = 0 := by
  obtain ⟨f, rfl⟩ := (mem_posRootCone P b).mp hu
  rw [heightLinearMap_sum_nsmul_root P b f, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hheight
  exact Finset.sum_eq_zero fun j hj => by rw [hheight j hj, zero_smul]

omit [CharZero R] in
/-- **A coroot functional takes integer values on the positive root cone**: a nonnegative integer
combination of the simple roots pairs with a coroot to the matching combination of Cartan
integers. -/
theorem exists_intCast_eq_coroot'_of_mem_posRootCone [P.IsCrystallographic] {u : M}
    (hu : u ∈ posRootCone P b) (i : ι) : ∃ m : ℤ, P.coroot' i u = (m : R) := by
  obtain ⟨f, rfl⟩ := (mem_posRootCone P b).mp hu
  have hpair : ∀ p q : ι, ((P.pairingIn ℤ p q : ℤ) : R) = P.pairing p q := fun p q => by
    rw [← P.algebraMap_pairingIn ℤ p q]
    simp
  refine ⟨∑ j ∈ b.support, (f j : ℤ) * P.pairingIn ℤ j i, ?_⟩
  rw [map_sum]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_nsmul, P.root_coroot'_eq_pairing, nsmul_eq_mul, hpair]

omit [CharZero R] in
/-- **A weight on which the simple coroots take integer values pairs integrally with every
coroot**, since every coroot is an integer combination of the simple coroots. -/
theorem _root_.RootPairing.exists_intCast_eq_coroot'_of_forall_mem_support {x : M}
    (hx : ∀ i ∈ b.support, ∃ m : ℤ, P.coroot' i x = (m : R)) (j : ι) :
    ∃ m : ℤ, P.coroot' j x = (m : R) := by
  simp only [RootPairing.coroot', LinearMap.flip_apply] at hx ⊢
  exact Submodule.exists_intCast_eq_of_mem_span_int (forall_mem_image.mpr hx)
    (b.coroot_mem_span_int j)

omit [CharZero R] in
/-- **Scalar proportionality of simple coroot pairings extends to all coroots**, since every
coroot is an integer combination of the simple coroots. -/
theorem _root_.RootPairing.mul_coroot'_eq_of_forall_mem_support {𝕜 : Type*} [Ring 𝕜] [Algebra R 𝕜]
    {r₁ r₂ : 𝕜} {x₁ x₂ : M}
    (hsimple : ∀ i ∈ b.support,
      r₁ * algebraMap R 𝕜 (P.coroot' i x₁) = r₂ * algebraMap R 𝕜 (P.coroot' i x₂))
    (j : ι) :
    r₁ * algebraMap R 𝕜 (P.coroot' j x₁) = r₂ * algebraMap R 𝕜 (P.coroot' j x₂) :=
  LinearMap.eqOn_span (R := ℤ)
    (f := ((AddMonoidHom.mulLeft r₁).comp
      ((algebraMap R 𝕜).toAddMonoidHom.comp (P.toLinearMap x₁).toAddMonoidHom)).toIntLinearMap)
    (g := ((AddMonoidHom.mulLeft r₂).comp
      ((algebraMap R 𝕜).toAddMonoidHom.comp (P.toLinearMap x₂).toAddMonoidHom)).toIntLinearMap)
    (by rintro _ ⟨i, hi, rfl⟩; exact hsimple i hi) (b.coroot_mem_span_int j)

omit [CharZero R] in
variable {P} in
/-- **A weight killed by the simple coroots is fixed by the Weyl group**: it is killed by every
coroot (`RootPairing.coroot'_eq_zero_of_forall_mem_support`), so every reflection generating the
Weyl group fixes it. -/
theorem smul_eq_self_of_forall_coroot'_eq_zero {x : M} (hx : ∀ i ∈ b.support, P.coroot' i x = 0)
    (w : P.weylGroup) : w • x = x :=
  RootPairing.weylGroup_smul_eq_self_of_mem_corootKer
    (RootPairing.mem_corootKer.mpr (P.coroot'_eq_zero_of_forall_mem_support b hx)) w

omit [CharZero R] in
variable {P b} in
/-- An additive map which is nonnegative on the simple roots is nonnegative on the positive root
cone. -/
theorem _root_.RootPairing.map_nonneg_of_mem_posRootCone {A : Type*} [AddCommMonoid A] [Preorder A]
    [IsOrderedAddMonoid A] (f : M →+ A) (hf : ∀ i ∈ b.support, 0 ≤ f (P.root i)) {v : M}
    (hv : v ∈ posRootCone P b) : 0 ≤ f v := by
  obtain ⟨n, rfl⟩ := (mem_posRootCone P b).mp hv
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi ↦ by
    rw [map_nsmul]
    exact nsmul_nonneg (hf i hi) _

omit [CharZero R] in
variable {P b} in
/-- An element of the positive root cone is nonnegative at a point where every simple root is
nonnegative. -/
theorem _root_.RootPairing.toLinearMap_apply_nonneg_of_mem_posRootCone [Preorder R]
    [IsOrderedAddMonoid R] {x : N} (hx : ∀ i ∈ b.support, 0 ≤ P.root' i x) {v : M}
    (hv : v ∈ posRootCone P b) : 0 ≤ P.toLinearMap v x := by
  simpa using RootPairing.map_nonneg_of_mem_posRootCone (P.toLinearMap.flip x).toAddMonoidHom
    (by simpa [RootPairing.root'] using hx) hv

omit [CharZero R] in
variable {P b} in
/-- **A member of the positive root cone has nonnegative coordinates** in the basis of simple
roots. -/
theorem toWeightBasis_repr_nonneg_of_mem_posRootCone [PartialOrder R] [IsOrderedRing R]
    [P.IsRootSystem] {v : M} (hv : v ∈ posRootCone P b) (i : b.support) :
    0 ≤ b.toWeightBasis.repr v i := by
  obtain ⟨f, rfl⟩ := (mem_posRootCone P b).mp hv
  rw [← Finset.sum_coe_sort b.support]
  simp only [← RootPairing.Base.toWeightBasis_apply, map_sum, map_nsmul, Module.Basis.repr_self,
    sum_apply, smul_apply]
  exact Finset.sum_nonneg fun j _ ↦ nsmul_nonneg (Finsupp.single_nonneg.mpr zero_le_one i) _

omit [CharZero R] in
/-- A natural combination of simple roots in which `αₖ` does not occur pairs nonpositively with
the simple coroot `αₖ^∨`, since distinct simple roots have nonpositive Cartan integers. -/
theorem _root_.RootPairing.coroot'_sum_nsmul_root_nonpos [LinearOrder R] [IsStrictOrderedRing R]
    [Finite ι] [P.IsCrystallographic] {k : ι} (hk : k ∈ b.support) {c : ι → ℕ} (hck : c k = 0) :
    P.coroot' k (∑ j ∈ b.support, c j • P.root j) ≤ 0 := by
  rw [map_sum]
  refine Finset.sum_nonpos fun j hj => ?_
  rw [map_nsmul, RootPairing.root_coroot'_eq_pairing]
  rcases eq_or_ne j k with rfl | hjk
  · simp [hck]
  · refine nsmul_nonpos ?_ _
    rw [← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, eq_intCast, Int.cast_nonpos]
    exact b.pairingIn_le_zero_of_ne hjk hj hk

/-- **The positive root cone is pointed**: the only member whose negative is again a member is
zero. Expanding a member and its negative in the simple roots, the total coefficient vector is
nonnegative and sums to zero and, the simple roots being linearly independent, must vanish, so each
coefficient vector does.

This is what makes the cone an order on weights: `μ ≤ λ` defined by `λ - μ ∈ Q⁺` is antisymmetric,
and a weight cannot be reached from itself through a nonempty chain of positive roots. -/
theorem isPointed_posRootCone : (posRootCone P b).IsPointed := by
  classical
  intro u hu hu'
  obtain ⟨f, rfl⟩ := (mem_posRootCone P b).mp hu
  obtain ⟨g, hg⟩ := (mem_posRootCone P b).mp hu'
  have huv : (∑ j ∈ b.support, f j • P.root j) + ∑ j ∈ b.support, g j • P.root j = 0 := by
    rw [← hg, add_neg_cancel]
  have hcomb : ∑ j ∈ b.support, ((f j + g j : ℕ) : ℤ) • P.root j = 0 := by
    rw [← huv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [add_smul, natCast_zsmul, natCast_zsmul]
  have hli : LinearIndepOn ℤ P.root (b.support : Set ι) :=
    b.linearIndepOn_root.restrict_scalars' ℤ
  have hzero : ∀ j ∈ b.support, ((f j + g j : ℕ) : ℤ) = 0 :=
    linearIndepOn_iff'.mp hli b.support _ subset_rfl hcomb
  refine Finset.sum_eq_zero fun j hj => ?_
  have : f j = 0 := by have := hzero j hj; omega
  rw [this, zero_smul]

/-- **A member of the positive root cone that is cancelled by another member is zero**: pointedness
of the cone, in the additive form the weight order uses. -/
theorem eq_zero_of_add_eq_zero_of_mem_posRootCone {u v : M} (hu : u ∈ posRootCone P b)
    (hv : v ∈ posRootCone P b) (huv : u + v = 0) : u = 0 :=
  (isPointed_posRootCone P b).eq_zero_of_mem_of_neg_mem hu
    (by rwa [neg_eq_of_add_eq_zero_right huv])

/-- **A positive root is never cancelled inside the positive root cone.** A positive root is a
nonzero member of the cone, so `TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone` forbids it. -/
theorem root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone {i : ι} (hi : i ∈ posRoots P b)
    {v : M} (hv : v ∈ posRootCone P b) : P.root i + v ≠ 0 := fun hsum =>
  P.ne_zero i (eq_zero_of_add_eq_zero_of_mem_posRootCone P b
    (root_mem_posRootCone_of_mem_posRoots P b hi) hv hsum)

/-- **A nonempty sum of positive roots is nonzero.** Splitting off one summand, the rest is a
nonnegative integer combination of the simple roots, and a positive root is never cancelled inside
that cone.

This is the integral form of the statement that the positive roots lie in an open half space. -/
theorem sum_root_ne_zero_of_mem_posRoots {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {f : κ → ι}
    (hf : ∀ x ∈ s, f x ∈ posRoots P b) :
    ∑ x ∈ s, P.root (f x) ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hs
  rw [← Finset.add_sum_erase _ _ hx₀]
  exact root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone P b (hf x₀ hx₀)
    (AddSubmonoid.sum_mem _ fun x hx =>
      root_mem_posRootCone_of_mem_posRoots P b (hf x (Finset.mem_of_mem_erase hx)))

/-- **The sum of a set of positive roots lies in the positive root cone.** -/
theorem sum_root_mem_posRootCone_of_subset [Finite ι] {A : Finset ι}
    (hA : A ⊆ posRootsFinset P b) : ∑ i ∈ A, P.root i ∈ posRootCone P b :=
  sum_mem fun i hi ↦
    root_mem_posRootCone_of_mem_posRoots P b ((mem_posRootsFinset P b i).mp (hA hi))

/-- **The sum of a set of positive roots is zero exactly when the set is empty.** -/
theorem sum_root_eq_zero_iff_of_subset [Finite ι] {A : Finset ι}
    (hA : A ⊆ posRootsFinset P b) : ∑ i ∈ A, P.root i = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ ?_, fun h ↦ by simp [h]⟩
  exact sum_root_ne_zero_of_mem_posRoots P b hne (f := id)
    (fun i hi ↦ (mem_posRootsFinset P b i).mp (hA hi)) h

/-- **A simple root dominates only itself.** If a natural multiple of a simple root `αᵢ` exceeds a
positive root `αⱼ` inside the cone `Q⁺`, then `αⱼ` is `αᵢ`.

Expanding both `αⱼ` and the difference in the simple roots and comparing coefficients, which is
legitimate because the simple roots are linearly independent, leaves `αⱼ` a natural multiple of
`αᵢ`; the multiple is `1` because a base contains no proper multiple of one of its members
(`RootPairing.Base.eq_one_or_neg_one_of_mem_support_of_smul_mem`).

This is the combinatorial input to the integrability relation of a highest weight module: it is
what confines a positive root vector raising the weight `lam - (n + 1) αᵢ` to the single direction
`αᵢ`. -/
theorem eq_of_nsmul_root_sub_root_mem_posRootCone [Finite ι] [HasUniqueDiv M]
    [HasUniqueDiv N] {i : ι} (hi : i ∈ b.support) {j : ι} (hj : j ∈ posRoots P b) {n : ℕ}
    (h : n • P.root i - P.root j ∈ posRootCone P b) : j = i := by
  classical
  obtain ⟨c, -, hc⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b hj
  obtain ⟨d, hd⟩ := (mem_posRootCone P b).mp h
  set g : ι → R := fun k => (c k : R) + (d k : R) - (if k = i then (n : R) else 0) with hgdef
  have hsingle : ∑ k ∈ b.support, (if k = i then (n : R) else 0) • P.root k
      = (n : R) • P.root i := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (fun hni => absurd hi hni)]
    simp
  have hzero : ∑ k ∈ b.support, g k • P.root k = 0 := by
    have hsplit : ∑ k ∈ b.support, g k • P.root k
        = ((∑ k ∈ b.support, c k • P.root k) + ∑ k ∈ b.support, d k • P.root k)
          - ∑ k ∈ b.support, (if k = i then (n : R) else 0) • P.root k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        simp [hgdef, add_smul, sub_smul, Nat.cast_smul_eq_nsmul]
    rw [hsplit, hsingle, ← hc, ← hd, Nat.cast_smul_eq_nsmul]
    abel
  have hg0 : ∀ k ∈ b.support, g k = 0 :=
    linearIndepOn_iff'.mp b.linearIndepOn_root b.support g subset_rfl hzero
  have hc0 : ∀ k ∈ b.support, k ≠ i → c k = 0 := by
    intro k hk hki
    have hif : (if k = i then (n : R) else 0) = 0 := by simp [hki]
    have hgk := hg0 k hk
    rw [hgdef] at hgk
    simp only [hif, sub_zero] at hgk
    have hcast : ((c k + d k : ℕ) : R) = 0 := by push_cast; exact hgk
    have : c k + d k = 0 := by exact_mod_cast hcast
    omega
  have hroot : P.root j = (c i : ℕ) • P.root i := by
    rw [hc, Finset.sum_eq_single i (fun k hk hki => by rw [hc0 k hk hki, zero_smul])
      (fun hni => absurd hi hni)]
  have hmem : (c i : R) • P.root i ∈ Set.range P.root := by
    rw [Nat.cast_smul_eq_nsmul, ← hroot]
    exact Set.mem_range_self j
  rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem i hi _ hmem with h1 | h1
  · have hci : c i = 1 := by exact_mod_cast h1
    exact P.root.injective (by rw [hroot, hci, one_smul])
  · have hcast : ((c i + 1 : ℕ) : R) = 0 := by push_cast [h1]; ring
    exact absurd (by exact_mod_cast hcast : c i + 1 = 0) (Nat.succ_ne_zero (c i))

/-- Root negation exchanges positive and negative roots. -/
theorem image_reflectionPerm_self_posRoots :
    (fun i ↦ P.reflectionPerm i i) '' posRoots P b = negRoots P b := by
  let := P.indexNeg
  simp_rw [← RootPairing.indexNeg_neg]
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [mem_negRoots, mem_posRoots] at hj ⊢
    intro hneg
    exact (RootPairing.Base.IsPos.neg_iff_not b j).mp hneg hj
  · intro hi
    refine ⟨-i, ?_, neg_neg i⟩
    simp only [mem_negRoots, mem_posRoots] at hi ⊢
    exact (RootPairing.Base.IsPos.neg_iff_not b i).mpr hi

/-- Root negation exchanges negative and positive roots. -/
theorem image_reflectionPerm_self_negRoots :
    (fun i ↦ P.reflectionPerm i i) '' negRoots P b = posRoots P b := by
  have hinv := reflectionPerm_self_involutive P
  calc
    (fun i ↦ P.reflectionPerm i i) '' negRoots P b =
        (fun i ↦ P.reflectionPerm i i) '' (posRoots P b)ᶜ := by rw [← compl_posRoots]
    _ = ((fun i ↦ P.reflectionPerm i i) '' posRoots P b)ᶜ :=
      Set.image_compl_eq hinv.bijective
    _ = (negRoots P b)ᶜ := by rw [image_reflectionPerm_self_posRoots]
    _ = posRoots P b := compl_negRoots P b

/-! ### The number of positive roots -/

/-- A root pairing has equally many positive and negative roots. Root negation gives the bijection
between the two sets. -/
@[simp]
theorem ncard_negRoots_eq_ncard_posRoots :
    (negRoots P b).ncard = (posRoots P b).ncard := by
  rw [← image_reflectionPerm_self_posRoots P b]
  exact Set.ncard_image_of_injective _ (reflectionPerm_self_involutive P).injective

/-- The numbers of positive and negative roots add up to the total number of roots. -/
theorem ncard_posRoots_add_ncard_negRoots :
    (posRoots P b).ncard + (negRoots P b).ncard = Nat.card ι := by
  rw [← compl_posRoots]
  rcases finite_or_infinite ι with _ | _
  · exact Set.ncard_add_ncard_compl _
  -- For infinite `ι` both sets are infinite, as root negation exchanges them, so all terms are `0`.
  have hinj := (reflectionPerm_self_involutive P).injective.injOn (s := posRoots P b)
  have himage := image_reflectionPerm_self_posRoots P b
  rw [← compl_posRoots] at himage
  have hinf : (posRoots P b).Infinite := fun h ↦
    Set.infinite_univ (α := ι) (by
      rw [← Set.union_compl_self (posRoots P b), ← himage]
      exact h.union (h.image _))
  have hinf' : (posRoots P b)ᶜ.Infinite := himage ▸ hinf.image hinj
  rw [hinf.ncard, hinf'.ncard, Nat.card_eq_zero_of_infinite]

/-- Twice the number of positive roots is the total number of roots. -/
theorem two_mul_ncard_posRoots :
    2 * (posRoots P b).ncard = Nat.card ι := by
  calc
    2 * (posRoots P b).ncard =
        (posRoots P b).ncard + (posRoots P b).ncard := two_mul _
    _ = (posRoots P b).ncard + (negRoots P b).ncard := by
      rw [ncard_negRoots_eq_ncard_posRoots P b]
    _ = Nat.card ι := ncard_posRoots_add_ncard_negRoots P b

/-- Exactly half of the roots are positive. For an infinite root index type both sides are `0`. -/
theorem ncard_posRoots_eq_natCard_div_two :
    (posRoots P b).ncard = Nat.card ι / 2 :=
  Nat.eq_div_of_mul_eq_right (by norm_num) (two_mul_ncard_posRoots P b)

/-- Reflecting a positive root in a simple root never produces that simple root: the only root
sent to a simple root `αᵢ` by `sᵢ` is `-αᵢ`, which is negative. -/
lemma reflectionPerm_ne_of_mem_posRoots {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ posRoots P b) :
    P.reflectionPerm i j ≠ i := by
  intro h
  have hji : j = P.reflectionPerm i i := by
    rw [← P.reflectionPerm_self i j, h]
  rw [mem_posRoots, hji, isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots] at hj
  exact hj (b.isPos_of_mem_support hi)

/-! ### Positive roots not orthogonal to a weight -/

section NotOrthogonal

open RootPairing

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]

omit [IsStrictOrderedRing R] in
/-- The positive roots not orthogonal to a weight split into those pairing negatively and those
pairing positively with it. -/
theorem ncard_setOf_isPos_and_coroot'_ne_zero_eq_add (x : M) :
    {i | b.IsPos i ∧ P.coroot' i x ≠ 0}.ncard =
      {i | b.IsPos i ∧ P.coroot' i x < 0}.ncard + {i | b.IsPos i ∧ 0 < P.coroot' i x}.ncard := by
  rw [← ncard_union_eq]
  · congr 1
    ext i
    simp only [mem_ofPred_eq, mem_union, ne_iff_lt_or_gt]
    tauto
  · exact disjoint_left.mpr fun i hi hi' ↦ hi.2.not_gt hi'.2

/-- **The positive roots not orthogonal to a weight are as many as the roots pairing negatively with
it.** Root negation carries the positive roots pairing positively with `x` onto the negative roots
pairing negatively with it. -/
theorem ncard_setOf_isPos_and_coroot'_ne_zero_eq_ncard_setOf_coroot'_neg (x : M) :
    {i | b.IsPos i ∧ P.coroot' i x ≠ 0}.ncard = {i | P.coroot' i x < 0}.ncard := by
  have hall : {i | P.coroot' i x < 0} =
      {i | b.IsPos i ∧ P.coroot' i x < 0} ∪ {i | ¬ b.IsPos i ∧ P.coroot' i x < 0} := by
    ext i
    simp only [mem_ofPred_eq, mem_union]
    tauto
  -- Root negation matches the positive roots pairing positively with the negative roots pairing
  -- negatively.
  have hneg : {i | b.IsPos i ∧ 0 < P.coroot' i x}.ncard =
      {i | ¬ b.IsPos i ∧ P.coroot' i x < 0}.ncard := by
    have hx (i : ι) : P.coroot' (P.reflectionPerm i i) x = -P.coroot' i x := by
      simp [coroot', P.coroot_reflectionPerm, P.coreflection_apply_self]
    refine ncard_congr (fun i _ ↦ P.reflectionPerm i i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ (reflectionPerm_self_involutive P).injective h) (fun j hj ↦ ?_)
    · refine ⟨fun h ↦ reflectionPerm_self_notMem_posRoots P b ((mem_posRoots P b i).mpr hi.1)
        ((mem_posRoots P b _).mpr h), ?_⟩
      rw [hx, neg_lt_zero]
      exact hi.2
    · refine ⟨P.reflectionPerm j j, ⟨(isPos_reflectionPerm_self_iff_mem_negRoots P b j).mpr
        ((mem_negRoots P b j).mpr hj.1),
        ?_⟩, reflectionPerm_self_involutive P j⟩
      rw [hx, neg_pos]
      exact hj.2
  rw [ncard_setOf_isPos_and_coroot'_ne_zero_eq_add, hall, ncard_union_eq, hneg]
  exact disjoint_left.mpr fun i hi hi' ↦ hi'.1 hi.1

end NotOrthogonal

/-! ### The simple roots are the indecomposable positive roots -/

section Indecomposable

variable {P b} in
/-- **A simple root is not the sum of two positive roots.** -/
theorem root_ne_add_of_mem_support {i : ι} (hi : i ∈ b.support) {j k : ι}
    (hj : b.IsPos j) (hk : b.IsPos k) : P.root i ≠ P.root j + P.root k := fun h ↦ by
  -- Heights add, a positive root has height at least `1`, and a simple root has height exactly `1`.
  have hadd := b.height_add h
  rw [b.height_one_of_mem_support hi] at hadd
  rw [RootPairing.Base.isPos_iff] at hj hk
  omega

variable [Finite ι] [IsDomain R] [P.IsCrystallographic]

variable {P b} in
/-- **A positive root that is not simple is a positive root plus a simple root.** -/
theorem exists_isPos_root_eq_add_of_notMem_support {i : ι} (hi : b.IsPos i)
    (hi' : i ∉ b.support) :
    ∃ j ∈ b.support, ∃ k, b.IsPos k ∧ P.root i = P.root k + P.root j := by
  -- Some simple root pairs positively with `i`, so subtracting it leaves a root, and that root is
  -- still positive because only a height `1` was removed.
  obtain ⟨j, hj, hj'⟩ := hi.exists_mem_support_pos_pairingIn
  rw [P.zero_lt_pairingIn_iff'] at hj'
  have hij : i ≠ j := by rintro rfl; exact hi' hj
  obtain ⟨k, hk⟩ := P.root_sub_root_mem_of_pairingIn_pos hj' hij
  exact ⟨j, hj, k, hi.sub hj hk, by rw [hk]; module⟩

variable {P b} in
/-- **The simple roots are exactly the indecomposable positive roots.** This is the description of
the base that mentions only the additive structure of the positive roots, so it is the one that
transports along an additive bijection of the positive roots. -/
theorem mem_support_iff_isPos_and_forall_ne_add {i : ι} :
    i ∈ b.support ↔
      b.IsPos i ∧ ∀ j k, b.IsPos j → b.IsPos k → P.root i ≠ P.root j + P.root k := by
  refine ⟨fun hi ↦ ⟨RootPairing.Base.isPos_of_mem_support hi,
    fun _ _ hj hk ↦ root_ne_add_of_mem_support hi hj hk⟩, fun ⟨hi, hne⟩ ↦ ?_⟩
  by_contra hi'
  obtain ⟨j, hj, k, hk, hjk⟩ := exists_isPos_root_eq_add_of_notMem_support hi hi'
  exact hne k j hk (RootPairing.Base.isPos_of_mem_support hj) hjk

end Indecomposable

variable {P} in
/-- A root `m(-αᵢ) + nγ` with `n > 0` is not `αᵢ`, when `-αᵢ` and `γ` are linearly independent. -/
theorem ne_of_root_eq_nsmul_reflectionPerm_self_add {i γ δ : ι}
    (hlin : LinearIndependent R ![P.root (P.reflectionPerm i i), P.root γ]) {m n : ℕ} (hn : 0 < n)
    (hδ : P.root δ = m • P.root (P.reflectionPerm i i) + n • P.root γ) :
    δ ≠ i := by
  rintro rfl
  have h := (LinearIndependent.pair_iff.mp hlin) (m + 1 : R) n (by
    rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, add_right_comm, ← hδ,
      RootPairing.root_reflectionPerm_self, add_neg_cancel])
  exact hn.ne' (by exact_mod_cast h.2)

variable {P} in
/-- A root `mα + nγ` with `n > 0` is not `α`, when `α` and `γ` are linearly independent. -/
theorem ne_of_root_eq_nsmul_add {i γ δ : ι} (hlin : LinearIndependent R ![P.root i, P.root γ])
    {m n : ℕ} (hn : 0 < n) (hδ : P.root δ = m • P.root i + n • P.root γ) :
    δ ≠ i := by
  rintro rfl
  have h := (LinearIndependent.pair_iff.mp hlin) ((m : R) - 1) n (by
    rw [← sub_eq_zero.mpr hδ.symm]; module)
  exact hn.ne' (by exact_mod_cast h.2)

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- A simple reflection preserves the set of positive roots other than its own simple root. Both
directions follow from the forward implication because `P.reflectionPerm i` is an involution. -/
lemma reflectionPerm_mem_posRoots_diff_singleton_iff {i : ι} (hi : i ∈ b.support) (j : ι) :
    P.reflectionPerm i j ∈ posRoots P b \ {i} ↔ j ∈ posRoots P b \ {i} := by
  have key : ∀ k : ι, k ∈ posRoots P b \ {i} → P.reflectionPerm i k ∈ posRoots P b \ {i} := by
    rintro k ⟨hkpos, hkne⟩
    have hkne' : k ≠ i := by simpa using hkne
    exact ⟨(mem_posRoots P b _).mpr (((mem_posRoots P b k).mp hkpos).reflectionPerm hi hkne'),
      by simpa using reflectionPerm_ne_of_mem_posRoots P b hi hkpos⟩
  refine ⟨fun h ↦ ?_, key j⟩
  simpa only [P.reflectionPerm_self i j] using key _ h

/-- A simple reflection preserves the set of negative roots other than the negative of its own
simple root: `sᵢ` commutes with negation, and negation exchanges these roots with the positive
roots other than `αᵢ`. -/
lemma reflectionPerm_mem_negRoots_diff_singleton_iff {i : ι} (hi : i ∈ b.support) (j : ι) :
    P.reflectionPerm i j ∈ negRoots P b \ {P.reflectionPerm i i} ↔
      j ∈ negRoots P b \ {P.reflectionPerm i i} := by
  have hneg : P.reflectionPerm (P.reflectionPerm i j) (P.reflectionPerm i j) =
      P.reflectionPerm i (P.reflectionPerm j j) :=
    P.root.injective (by
      simp only [RootPairing.root_reflectionPerm_self, RootPairing.root_reflectionPerm, map_neg])
  rw [← reflectionPerm_self_mem_posRoots_diff_singleton_iff, hneg,
    reflectionPerm_mem_posRoots_diff_singleton_iff P b hi,
    reflectionPerm_self_mem_posRoots_diff_singleton_iff]

variable {P b} in
/-- A root `m(-αᵢ) + nγ`, for a simple root `αᵢ`, a positive root `γ ≠ αᵢ` and `n > 0`, is positive
when `-αᵢ` and `γ` are linearly independent: its reflection in `αᵢ` is `mαᵢ + n sᵢγ`, a positive
root other than `αᵢ`. -/
theorem mem_posRoots_of_root_eq_nsmul_reflectionPerm_self_add {i γ δ : ι} (hi : i ∈ b.support)
    (hγ : γ ∈ posRoots P b \ {i})
    (hlin : LinearIndependent R ![P.root (P.reflectionPerm i i), P.root γ]) {m n : ℕ} (hn : 0 < n)
    (hδ : P.root δ = m • P.root (P.reflectionPerm i i) + n • P.root γ) :
    δ ∈ posRoots P b := by
  have hγ' := (reflectionPerm_mem_posRoots_diff_singleton_iff P b hi γ).mpr hγ
  refine ((reflectionPerm_mem_posRoots_diff_singleton_iff P b hi δ).mp ⟨?_, fun h => ?_⟩).1
  · have hroot : P.root (P.reflectionPerm i δ) =
        m • P.root i + n • P.root (P.reflectionPerm i γ) := by
      simp only [RootPairing.root_reflectionPerm, hδ, map_add, map_nsmul,
        RootPairing.reflection_apply_self, map_neg, neg_neg]
    rw [mem_posRoots_iff_root_mem_posRootCone, hroot]
    exact add_mem
      (nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b (support_subset_posRoots P b hi)) m)
      (nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b hγ'.1) n)
  · -- Otherwise `δ = -αᵢ`, and `(m - 1)(-αᵢ) + nγ = 0` contradicts linear independence.
    rw [← P.reflectionPerm_self i δ, Set.mem_singleton_iff.mp h] at hδ
    have h0 := (LinearIndependent.pair_iff.mp hlin) ((m : R) - 1) n (by
      rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, sub_add_eq_add_sub,
        ← hδ, sub_self])
    exact hn.ne' (by exact_mod_cast h0.2)

/-- A simple reflection permutes the positive roots other than its own simple root. -/
theorem bijOn_reflectionPerm_posRoots_diff_singleton {i : ι} (hi : i ∈ b.support) :
    Set.BijOn (P.reflectionPerm i) (posRoots P b \ {i}) (posRoots P b \ {i}) :=
  Set.InvOn.bijOn ⟨fun j _ ↦ P.reflectionPerm_self i j, fun j _ ↦ P.reflectionPerm_self i j⟩
    (fun _ hj ↦ (reflectionPerm_mem_posRoots_diff_singleton_iff P b hi _).mpr hj)
    (fun _ hj ↦ (reflectionPerm_mem_posRoots_diff_singleton_iff P b hi _).mpr hj)

/-- The finset form of `reflectionPerm_mem_posRoots_diff_singleton_iff`. -/
lemma reflectionPerm_mem_posRootsFinset_erase_iff [DecidableEq ι] {i : ι} (hi : i ∈ b.support)
    (j : ι) :
    P.reflectionPerm i j ∈ (posRootsFinset P b).erase i ↔ j ∈ (posRootsFinset P b).erase i := by
  have h := reflectionPerm_mem_posRoots_diff_singleton_iff P b hi j
  simp only [Set.mem_sdiff, Set.mem_singleton_iff] at h
  simp only [Finset.mem_erase, mem_posRootsFinset]
  tauto

/-- **Reindexing along a simple reflection leaves a sum over the other positive roots unchanged.**
Since `sᵢ` permutes the positive roots other than `αᵢ`, summing any function over them is
insensitive to precomposition with `sᵢ`. -/
lemma sum_posRootsFinset_erase_comp_reflectionPerm [DecidableEq ι] {A : Type*} [AddCommMonoid A]
    {i : ι} (hi : i ∈ b.support) (f : ι → A) :
    ∑ j ∈ (posRootsFinset P b).erase i, f (P.reflectionPerm i j)
      = ∑ j ∈ (posRootsFinset P b).erase i, f j :=
  Finset.sum_equiv (P.reflectionPerm i)
    (fun j ↦ (reflectionPerm_mem_posRootsFinset_erase_iff P b hi j).symm) fun _ _ ↦ rfl

omit [P.IsReduced] in
variable {P b} in
/-- **A simple reflection moves the positive roots that satisfy a predicate, except its own root.**
If `p` fails at `-αᵢ`, then the positive roots `β` with `p (sᵢ β)` are the images under `sᵢ` of the
positive roots other than `αᵢ` that satisfy `p`. -/
theorem setOf_isPos_and_reflectionPerm_eq_image {p : ι → Prop} {i : ι} (hi : i ∈ b.support)
    (hp : ¬ p (P.reflectionPerm i i)) :
    {j | b.IsPos j ∧ p (P.reflectionPerm i j)} =
      P.reflectionPerm i '' ({j | b.IsPos j ∧ p j} \ {i}) := by
  have := b.isReduced
  ext j
  obtain ⟨k, rfl⟩ := (P.reflectionPerm i).surjective j
  have hne (hk : p k) : P.reflectionPerm i k ≠ i := fun h ↦
    hp (by rwa [← congrArg (P.reflectionPerm i) h, P.reflectionPerm_self])
  have hperm := reflectionPerm_mem_posRoots_diff_singleton_iff P b hi k
  rw [(P.reflectionPerm i).injective.mem_set_image]
  simp only [Set.mem_sdiff, mem_posRoots, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    P.reflectionPerm_self] at hperm ⊢
  tauto

omit [P.IsReduced] in
variable {P b} in
/-- **A simple reflection removes one positive root from those that satisfy a predicate**, if the
predicate `p` holds at the simple root `αᵢ` and fails at `-αᵢ`: there is one positive root `β` fewer
with `p (sᵢ β)` than with `p β`. -/
theorem ncard_setOf_isPos_and_reflectionPerm_add_one {p : ι → Prop} {i : ι} (hi : i ∈ b.support)
    (hpi : p i) (hp : ¬ p (P.reflectionPerm i i)) :
    {j | b.IsPos j ∧ p (P.reflectionPerm i j)}.ncard + 1 = {j | b.IsPos j ∧ p j}.ncard := by
  rw [setOf_isPos_and_reflectionPerm_eq_image hi hp,
    Set.ncard_image_of_injective _ (P.reflectionPerm i).injective]
  exact Set.ncard_sdiff_singleton_add_one ⟨RootPairing.Base.isPos_of_mem_support hi, hpi⟩

omit [P.IsReduced] in
variable {P b} in
/-- **Reflecting a weight in a simple root moves only that root across a predicate.** If the
pairing of `x` with `αᵢ^∨` satisfies `p` and that of `sᵢ x` does not, then one positive root fewer
pairs with `sᵢ x` inside `p` than with `x`: `sᵢ` matches up the other positive roots, since
`⟨sᵢ x, γ^∨⟩ = ⟨x, (sᵢ γ)^∨⟩`. -/
theorem ncard_setOf_isPos_and_coroot'_reflection_add_one {p : R → Prop} {i : ι}
    (hi : i ∈ b.support) {x : M} (hx : p (P.coroot' i x))
    (hix : ¬ p (P.coroot' i (P.reflection i x))) :
    {j | b.IsPos j ∧ p (P.coroot' j (P.reflection i x))}.ncard + 1 =
      {j | b.IsPos j ∧ p (P.coroot' j x)}.ncard := by
  simp only [P.coroot'_reflection] at hix ⊢
  exact ncard_setOf_isPos_and_reflectionPerm_add_one (p := fun j ↦ p (P.coroot' j x)) hi hx hix

section

/-- A simple reflection preserves and reflects positivity of every root other than its own simple
root and the negative of that simple root. -/
lemma _root_.RootPairing.Base.isPos_reflectionPerm_iff {i j : ι} (hj : j ∈ b.support) (hij : i ≠ j)
    (hij' : i ≠ P.reflectionPerm j j) :
    b.IsPos (P.reflectionPerm j i) ↔ b.IsPos i := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reflectionPerm hj hij⟩
  have hne : P.reflectionPerm j i ≠ j := fun hc ↦ hij' (by rw [← P.reflectionPerm_self j i, hc])
  simpa [P.reflectionPerm_self] using h.reflectionPerm hj hne

variable {P} in
/-- **Positivity agrees for bases with the same simple indices of root pairings with the same
reflection permutations**: if `Q` is a crystallographic reduced root pairing on the same indices
whose reflections permute the indices as those of `P` do, and `b'` is a base of `Q` with the same
support as `b`, then `b'.IsPos i ↔ b.IsPos i` for every index `i`. -/
theorem _root_.RootPairing.Base.isPos_iff_of_reflectionPerm_eq {S M' N' : Type*} [CommRing S]
    [CharZero S] [IsDomain S] [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    {Q : RootPairing ι S M' N'} [Q.IsCrystallographic] [Q.IsReduced] (b' : Q.Base)
    (hs : b'.support = b.support) (hQ : ∀ i j, Q.reflectionPerm i j = P.reflectionPerm i j)
    (i : ι) : b'.IsPos i ↔ b.IsPos i := by
  -- Both sides hold for a simple root, both are exchanged by root negation, and away from a
  -- simple root and its negative both are preserved by the corresponding simple reflection, so
  -- the positive-root induction propagates the equivalence over the whole index type.
  have hsimple : ∀ k ∈ b.support, (b'.IsPos k ↔ b.IsPos k) := fun k hk ↦ by
    simp only [b.isPos_of_mem_support hk, iff_true]
    exact b'.isPos_of_mem_support (hs ▸ hk)
  have hneg : ∀ k : ι, (b'.IsPos k ↔ b.IsPos k) →
      (b'.IsPos (P.reflectionPerm k k) ↔ b.IsPos (P.reflectionPerm k k)) := fun k hk ↦ by
    rw [isPos_reflectionPerm_self_iff_mem_negRoots P b k, mem_negRoots P b k, ← hQ k k,
      isPos_reflectionPerm_self_iff_mem_negRoots Q b' k, mem_negRoots Q b' k, hk]
  refine b.induction_reflect (p := fun k ↦ b'.IsPos k ↔ b.IsPos k) i hneg hsimple
    fun j k hj hk ↦ ?_
  rcases eq_or_ne j k with rfl | hjk
  · exact hneg j hj
  rcases eq_or_ne j (P.reflectionPerm k k) with rfl | hjk'
  · rw [P.reflectionPerm_self k k]
    exact hsimple k hk
  · rw [RootPairing.Base.isPos_reflectionPerm_iff P b hk hjk hjk', ← hQ k j,
      RootPairing.Base.isPos_reflectionPerm_iff Q b' (hs ▸ hk) hjk (by rwa [hQ k k])]
    exact hj

/-- **A root is positive for a base exactly when its coroot is positive for that base.** -/
@[simp]
theorem _root_.RootPairing.Base.isPos_flip_iff
    [P.flip.IsReduced] (i : ι) : b.flip.IsPos i ↔ b.IsPos i :=
  b.isPos_iff_of_reflectionPerm_eq b.flip (by simp) (fun k l ↦ by rw [P.flip_reflectionPerm k]) i

end

variable [P.flip.IsReduced]

/-- A base and its flip have the same positive roots. -/
@[simp]
theorem posRoots_flip : posRoots P.flip b.flip = posRoots P b := by
  ext i
  simpa only [mem_posRoots] using RootPairing.Base.isPos_flip_iff P b i

/-- A base and its flip have the same negative roots. -/
@[simp]
theorem negRoots_flip : negRoots P.flip b.flip = negRoots P b := by
  ext i
  simpa only [mem_negRoots] using not_congr (RootPairing.Base.isPos_flip_iff P b i)

/-- The coroot of a positive root is a nonnegative integer combination of the simple coroots. -/
theorem exists_coroot_eq_sum_nat_of_mem_posRoots {i : ι} (hi : i ∈ posRoots P b) :
    ∃ f : ι → ℕ, f.support ⊆ b.support ∧
      P.coroot i = ∑ j ∈ b.support, f j • P.coroot j := by
  obtain ⟨f, hf, hsum⟩ := exists_root_eq_sum_nat_of_mem_posRoots P.flip b.flip
    (by rw [posRoots_flip]; exact hi)
  exact ⟨f, by simpa using hf, by simpa using hsum⟩

/-- A positive coroot functional is a nonnegative integer combination of the simple coroot
functionals, with at least one simple coroot genuinely occurring. -/
theorem exists_coroot'_eq_sum_nat_of_mem_posRoots {i : ι} (hi : i ∈ posRoots P b) :
    ∃ f : ι → ℕ, (∃ j ∈ b.support, f j ≠ 0) ∧
      P.coroot' i = ∑ j ∈ b.support, (f j : R) • P.coroot' j := by
  obtain ⟨f, -, hsum⟩ := exists_coroot_eq_sum_nat_of_mem_posRoots P b hi
  refine ⟨f, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have : NeZero (2 : R) := ⟨by exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)⟩
    refine P.ne_zero' i ?_
    rw [hsum]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [hcon j hj]
  · -- `RootPairing.coroot'` is an abbreviation for the transpose of `P.toLinearMap` applied to a
    -- coroot, so unfolding it is what carries the expansion of `P.coroot i` to the dual side.
    simp only [_root_.RootPairing.coroot']
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.cast_smul_eq_nsmul]

end TauCeti
