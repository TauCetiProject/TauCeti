/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The Weyl vector of a base

The **Weyl vector** `ρ` of a base of a root pairing is the half-sum of the positive roots. It is
the shift that turns the Weyl group action on weights into the dot action, and it appears in the
Weyl character, dimension and Kostant formulas as the correction `λ ↦ λ + ρ`.

Which roots are positive is defined only over a coefficient ring of characteristic zero, and
halving asks for `2` to be invertible on top of that. So the sum of the positive roots is
introduced first, as `TauCeti.twoWeylVector`, over a characteristic-zero coefficient ring, and the
Weyl vector itself only once `2` is invertible as well. The simple-coroot pairing and the simple
reflection identity are proved for the sum first and then divided by two; the statements that
speak of `ρ` alone — the dot action and the dominance results — are proved only in the halved
form. So nothing below assumes more of the coefficient ring than its own statement needs.

The one theorem the notion exists for is that `ρ` pairs to `1` with every simple coroot,
equivalently that the simple reflection `sᵢ` sends `ρ` to `ρ - αᵢ`. Its proof is the classical
one: `sᵢ` negates `αᵢ` and permutes the remaining positive roots, so the pairings of those
remaining roots with `αᵢ^∨` cancel in pairs and only `⟨αᵢ, αᵢ^∨⟩ = 2` survives.

Those values on the simple coroots determine the values on all of them, and the answer is the
**height** of the coroot: expanding `α^∨` in the simple coroots and pairing termwise gives
`⟨ρ, α^∨⟩ = ht(α^∨)`, the sum of the coefficients. Two consequences of that identity are recorded
below. First, `⟨ρ, α^∨⟩` is never zero, because no root has height zero — so `ρ` is a **regular**
weight, with no order on the coefficient ring needed. Over a partially ordered domain that already
follows from strict dominance, but a root system attached to a Lie algebra over an algebraically
closed field carries no order, and it is there that the Weyl dimension formula needs its
denominators `⟨ρ, α^∨⟩` to be invertible. Second, where there *is* an order, the pairing with a
positive coroot is not merely positive but at least `1`, being a positive integer.

## Main definitions

* `TauCeti.twoWeylVector`: the sum of the positive roots, that is `2ρ`.
* `TauCeti.weylVector`: the Weyl vector `ρ`, the half-sum of the positive roots, defined when `2`
  is invertible in the coefficient ring.

## Main results

* `TauCeti.coroot'_twoWeylVector` and `TauCeti.coroot'_weylVector`: `⟨2ρ, αᵢ^∨⟩ = 2` and
  `⟨ρ, αᵢ^∨⟩ = 1` for every simple root `αᵢ`.
* `TauCeti.reflection_twoWeylVector` and `TauCeti.reflection_weylVector`: `sᵢ(2ρ) = 2ρ - 2αᵢ` and
  `sᵢ(ρ) = ρ - αᵢ`.
* `TauCeti.sum_root_negRootsFinset`: the sum of the negative roots is `-2ρ`.
* `TauCeti.twoWeylVector_flip`: for the dual pairing, `2ρ` is the sum of the positive coroots
  `2ρ^∨ = ∑_{α > 0} α^∨`.
* `RootPairing.toLinearMap_root_twoWeylVector_flip`: `⟨αᵢ, 2ρ^∨⟩ = 2` for every simple root `αᵢ`.
* `RootPairing.Base.toLinearMap_twoWeylVector_flip_eq_two_mul_heightLinearMap`: in a root system
  every weight `x` takes the value `2 ht(x)` at `2ρ^∨`, where `ht` is the height functional.
* `TauCeti.smul_twoWeylVector_sub_twoWeylVector` and `TauCeti.smul_weylVector_sub_weylVector`:
  a Weyl-group element `w` moves `2ρ` and `ρ` by a sum of roots,
  `w (2ρ) - 2ρ = -2 ∑_{α > 0, w⁻¹ α < 0} α` and `w ρ - ρ = -∑_{α > 0, w⁻¹ α < 0} α`.
* `TauCeti.twoWeylVector_sub_twoWeylVector` and `TauCeti.weylVector_sub_weylVector`: changing
  the base moves `2ρ` and `ρ` by a sum of roots, `ρ_{b'} - ρ_b = -∑_{α >_b 0, α ≯_{b'} 0} α`, so the
  class of `ρ` modulo the root lattice does not depend on the base.
* `TauCeti.twoWeylVector_map` and `TauCeti.weylVector_map`: an equivalence of root pairings
  carries the Weyl vector of a base to the Weyl vector of the transported base.
* `TauCeti.twoWeylVector_of_isEmpty` and `TauCeti.weylVector_of_isEmpty`: without roots, `ρ = 0`.
* `TauCeti.sum_root_filter_of_neg_iff` and `TauCeti.smul_sum_root_filter`: a set `T` of roots
  containing exactly one of `±β` for every root `β` sums to `2ρ - 2 ∑_{β > 0, β ∉ T} β`, and a
  Weyl-group element `w` carries the roots satisfying any predicate `p` onto the roots `j` with
  `p (w⁻¹ j)`, so the sum of `w T` is `w` applied to the sum of `T`.
* `TauCeti.smul_two_smul_sub_twoWeylVector_of_forall_coroot'_eq_one` and
  `TauCeti.smul_sub_eq_neg_sum_inversionsFinset_of_forall_coroot'_eq_one`: a weight `d` pairing
  to `1` with every simple coroot differs from `ρ` by a Weyl-invariant weight, `2d - 2ρ`, and so
  moves as `ρ` does, `w d - d = -∑_{α > 0, w⁻¹ α < 0} α`, as soon as `2` is a non-zero-divisor on
  the weight space. No halving is needed, so this applies to integral weight lattices in which `ρ`
  does not exist.
* `TauCeti.coroot'_twoWeylVector_eq_two_mul_height_flip` and
  `TauCeti.coroot'_weylVector_eq_height_flip`: `⟨2ρ, α^∨⟩ = 2 ht(α^∨)` and `⟨ρ, α^∨⟩ = ht(α^∨)` for
  an arbitrary root `α`, the general form of the two preceding identities.
  `RootPairing.Base.two_mul_height_flip_eq_toLinearMap_twoWeylVector` is the first of these
  for a root datum, and `TauCeti.coroot'_two_smul_add_twoWeylVector` is the pairing of `α^∨`
  with `2x + 2ρ`.
* `TauCeti.isRegularWeight_twoWeylVector` and `TauCeti.isRegularWeight_weylVector`: `2ρ` and `ρ`
  are regular weights, needing no order on the coefficient ring, with
  `TauCeti.coroot'_twoWeylVector_ne_zero` and `TauCeti.coroot'_weylVector_ne_zero` the pairings
  that witness it and `TauCeti.twoWeylVector_ne_zero`, `TauCeti.weylVector_ne_zero` the resulting
  nonvanishing.
* `RootPairing.exists_intCast_eq_coroot'_of_sub_weylVector` and
  `RootPairing.coroot'_sub_weylVector_nonneg`: if `y - ρ` is an integral weight, then every coroot
  is an integer at `y`, and a simple coroot that is positive at `y` is nonnegative at `y - ρ`.
* `TauCeti.reflection_add_weylVector_sub_weylVector`: the dot action of a simple reflection,
  `sᵢ ⬝ λ = λ - (⟨λ, αᵢ^∨⟩ + 1) αᵢ`.
* `TauCeti.twoWeylVector_mem_openDominantChamber`: over a linearly ordered coefficient ring `2ρ`
  is strictly dominant, with no inverse of `2` needed; hence `TauCeti.openDominantChamber_nonempty`:
  the open dominant chamber has a point, the witness being `2ρ`.
* `TauCeti.toLinearMap_twoWeylVector_nonneg`: `0 ≤ ⟨2ρ, x⟩` for every dominant coweight `x`.
* `TauCeti.eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone`: a dominant weight `y` with `-y`
  in the positive root cone is `0`, for a reduced root pairing that need not be a root system.
* `TauCeti.add_weylVector_mem_openDominantChamber` and
  `TauCeti.weylVector_mem_openDominantChamber`: over a partially ordered domain the `ρ`-shift of a
  dominant weight is strictly dominant, and `ρ` itself is a regular weight. So
  `TauCeti.coroot'_add_weylVector_pos`: the coroot of every positive root, not only of a simple one,
  is positive on such a shift.
* `TauCeti.one_le_coroot'_weylVector_of_mem_posRoots` and
  `TauCeti.coroot'_weylVector_le_neg_one_of_mem_negRoots`: over a partially ordered domain
  `⟨ρ, α^∨⟩ ≥ 1` for a positive root and `≤ -1` for a negative one.

## References

This file supplies the root-pairing-level prerequisite of the Weyl vector of the highest-weight
theory: the nonvanishing and integrality of `⟨ρ, α^∨⟩` proved below are what makes the denominator
of the Weyl dimension formula `dim L(λ) = ∏_{α>0} ⟨λ+ρ, α^∨⟩ / ⟨ρ, α^∨⟩` meaningful. Nothing here
is a Lie-algebra-level declaration: `ρ` is built for an abstract root pairing, where the
positive-root combinatorics it needs already lives, so that the Lie-algebra version is a
specialization rather than a rebuild.

The argument is the one in J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, GTM 9, Ch. III, §10.2, §10.3 and §13.3. The inversion-sum identity also appears in
N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §1, no. 10.
-/

public section

namespace TauCeti

open RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

variable [CharZero R] (b : P.Base) [Finite ι]

/-- **Twice the Weyl vector**: the sum of the positive roots of a base.

The Weyl vector itself is `TauCeti.weylVector`, this element halved; it needs `2` to be invertible
in the coefficient ring, whereas the sum needs only the characteristic-zero hypothesis under which
the positive roots are defined at all, and carries all the content. -/
noncomputable def twoWeylVector : M := ∑ i ∈ posRootsFinset P b, P.root i

/-- `2ρ` is the sum of the positive roots, by definition. -/
lemma twoWeylVector_def : twoWeylVector P b = ∑ i ∈ posRootsFinset P b, P.root i := by
  rw [twoWeylVector]

/-- A root pairing without roots, such as the root datum of a torus, has `2ρ = 0`. -/
@[simp]
theorem twoWeylVector_of_isEmpty [IsEmpty ι] : twoWeylVector P b = 0 := by
  rw [twoWeylVector_def, Finset.eq_empty_of_isEmpty (posRootsFinset P b), Finset.sum_empty]

section Reduced

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The pairings of the positive roots other than `αᵢ` with `αᵢ^∨` cancel.** The simple
reflection `sᵢ` permutes those roots and negates each of their pairings with `αᵢ^∨`, so the sum is
its own negative. -/
private theorem sum_pairing_posRootsFinset_erase_eq_zero [DecidableEq ι] {i : ι}
    (hi : i ∈ b.support) :
    ∑ j ∈ (posRootsFinset P b).erase i, P.pairing j i = 0 := by
  set E := (posRootsFinset P b).erase i
  have key : ∑ j ∈ E, P.pairing (P.reflectionPerm i j) i = ∑ j ∈ E, P.pairing j i :=
    sum_posRootsFinset_erase_comp_reflectionPerm P b hi fun j ↦ P.pairing j i
  have hneg : ∑ j ∈ E, P.pairing (P.reflectionPerm i j) i = -∑ j ∈ E, P.pairing j i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← P.pairing_reflectionPerm i j i, P.pairing_reflectionPerm_self_right]
  have hself : ∑ j ∈ E, P.pairing j i = -∑ j ∈ E, P.pairing j i := key.symm.trans hneg
  exact CharZero.eq_neg_self_iff.mp hself

/-- **The sum of the positive roots pairs to `2` with every simple coroot.** All the positive roots
other than `αᵢ` cancel, leaving `⟨αᵢ, αᵢ^∨⟩ = 2`.

Not `@[simp]`: `RootPairing.coroot'` is an `abbrev`, so `simp` unfolds this left-hand side through
`LinearMap.flip_apply` and the `simpNF` linter rejects the tag. The `simp`-usable form of this
identity is `TauCeti.reflection_twoWeylVector` below. -/
theorem coroot'_twoWeylVector {i : ι} (hi : i ∈ b.support) :
    P.coroot' i (twoWeylVector P b) = 2 := by
  classical
  have hmem : i ∈ posRootsFinset P b :=
    (mem_posRootsFinset P b i).mpr (support_subset_posRoots P b (Finset.mem_coe.mpr hi))
  rw [twoWeylVector_def, map_sum]
  simp only [RootPairing.root_coroot'_eq_pairing]
  rw [← Finset.add_sum_erase _ _ hmem, sum_pairing_posRootsFinset_erase_eq_zero P b hi, add_zero,
    RootPairing.pairing_same]

/-- **A simple reflection subtracts `2αᵢ` from the sum of the positive roots.** -/
@[simp]
theorem reflection_twoWeylVector {i : ι} (hi : i ∈ b.support) :
    P.reflection i (twoWeylVector P b) = twoWeylVector P b - (2 : R) • P.root i := by
  rw [RootPairing.reflection_apply, coroot'_twoWeylVector P b hi]

/-- **The sum of the positive roots pairs with an arbitrary coroot to twice the height of that
coroot**, `⟨2ρ, α^∨⟩ = 2 ht(α^∨)`, the height being taken relative to the flipped base. In
particular the pairing is an even integer; a simple coroot has height `1`, so there it is the
value `2` of `TauCeti.coroot'_twoWeylVector`. -/
theorem coroot'_twoWeylVector_eq_two_mul_height_flip (i : ι) :
    P.coroot' i (twoWeylVector P b) = 2 * (b.flip.height i : R) := by
  -- Pairing with `2ρ` is a linear functional on the coweight space, which is the weight space of
  -- `P.flip`; the roots of `P.flip` are the coroots of `P`, and on the simple ones among them the
  -- functional is constantly `2`.
  have hpair : ∀ j : ι, P.coroot' j (twoWeylVector P b)
      = P.toLinearMap (twoWeylVector P b) (P.flip.root j) := fun j ↦ by
    rw [RootPairing.flip_root, LinearMap.flip_apply]
  have hg : ∀ j ∈ b.flip.support, P.toLinearMap (twoWeylVector P b) (P.flip.root j) = 2 := by
    intro j hj
    rw [RootPairing.Base.flip_support] at hj
    rw [← hpair]
    exact coroot'_twoWeylVector P b hj
  rw [hpair i]
  have hval := b.flip.apply_root_eq_height_zsmul (P.toLinearMap (twoWeylVector P b)) hg i
  rwa [zsmul_eq_mul, mul_comm] at hval

omit [P.IsReduced] in
/-- For a based root datum, twice the height of a coroot is its pairing with `2ρ`. This is
`TauCeti.coroot'_twoWeylVector_eq_two_mul_height_flip` over `ℤ`, as an equality of integers without
casts. -/
theorem _root_.RootPairing.Base.two_mul_height_flip_eq_toLinearMap_twoWeylVector {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base) (i : ι) :
    2 * b.flip.height i = P.toLinearMap (twoWeylVector P b) (P.coroot i) := by
  have := b.isReduced
  simpa [RootPairing.coroot'] using (coroot'_twoWeylVector_eq_two_mul_height_flip P b i).symm

omit [P.IsReduced] in
/-- For a weight `x`, the coroot of `α` pairs with `2x + 2ρ` to `2 (⟨x, α^∨⟩ + ht(α^∨))`, the height
being taken relative to the flipped base. When `ρ` exists, `⟨x, α^∨⟩ + ht(α^∨)` is
`⟨x + ρ, α^∨⟩`. -/
theorem coroot'_two_smul_add_twoWeylVector (i : ι) (x : M) :
    P.coroot' i ((2 : R) • x + twoWeylVector P b) =
      2 * (P.coroot' i x + (b.flip.height i : R)) := by
  have := b.isReduced
  rw [map_add, map_smul, coroot'_twoWeylVector_eq_two_mul_height_flip, smul_eq_mul, mul_add]

/-- **The sum of the positive roots pairs to a nonzero scalar with every coroot.** No order on the
coefficient ring is involved: the pairing is twice the height of the coroot, and no root has height
zero. -/
theorem coroot'_twoWeylVector_ne_zero (i : ι) : P.coroot' i (twoWeylVector P b) ≠ 0 := by
  rw [coroot'_twoWeylVector_eq_two_mul_height_flip]
  have h : (2 : R) * (b.flip.height i : R) = ((2 * b.flip.height i : ℤ) : R) := by push_cast; ring
  rw [h, Int.cast_ne_zero]
  exact mul_ne_zero two_ne_zero (b.flip.height_ne_zero i)

/-- **The sum of the positive roots is a regular weight**, lying on no wall. -/
theorem isRegularWeight_twoWeylVector : IsRegularWeight P (twoWeylVector P b) :=
  (isRegularWeight_iff P _).mpr (coroot'_twoWeylVector_ne_zero P b)

/-- The sum of the positive roots is nonzero as soon as there is a root at all. -/
theorem twoWeylVector_ne_zero [Nonempty ι] : twoWeylVector P b ≠ 0 :=
  (isRegularWeight_twoWeylVector P b).ne_zero

end Reduced

section Coroots

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The sum of the positive roots of the dual pairing is the sum of the positive coroots**,
`2ρ^∨ = ∑_{α > 0} α^∨`. The roots of `P.flip` are the coroots of `P`, and `b.flip` has the same
positive roots as `b`. -/
theorem twoWeylVector_flip :
    twoWeylVector P.flip b.flip = ∑ i ∈ posRootsFinset P b, P.coroot i := by
  have := P.flip_isReduced
  have h : posRootsFinset P.flip b.flip = posRootsFinset P b := by
    ext i
    rw [mem_posRootsFinset, mem_posRootsFinset, posRoots_flip]
  rw [twoWeylVector_def, h]
  simp only [RootPairing.flip_root]

omit [P.IsReduced] [P.IsCrystallographic] in
/-- **Every simple root pairs to `2` with the sum `2ρ^∨` of the positive coroots.** This is
`TauCeti.coroot'_twoWeylVector` for the dual pairing. -/
@[simp]
theorem _root_.RootPairing.toLinearMap_root_twoWeylVector_flip {i : ι} (hi : i ∈ b.support) :
    P.toLinearMap (P.root i) (twoWeylVector P.flip b.flip) = 2 :=
  have := b.flip.isCrystallographic
  have := b.flip.isReduced
  -- The pairing of `P.root i` in `P` is the coroot functional of the index `i` in `P.flip`.
  coroot'_twoWeylVector P.flip b.flip hi

omit [P.IsCrystallographic] [P.IsReduced] in
variable {P} in
/-- **The value of a weight at the sum `2ρ^∨` of the positive coroots is twice its height.** Both
sides are linear in the weight, and every simple root has height `1` and takes the value `2` at
`2ρ^∨`. -/
theorem _root_.RootPairing.Base.toLinearMap_twoWeylVector_flip_eq_two_mul_heightLinearMap
    [P.IsRootSystem] (x : M) :
    P.toLinearMap x (twoWeylVector P.flip b.flip) = 2 * heightLinearMap P b x := by
  have := b.isCrystallographic
  have := b.isReduced
  have := P.flip_isReduced
  have h : P.flip.toLinearMap (twoWeylVector P.flip b.flip) = (2 : R) • heightLinearMap P b :=
    b.toWeightBasis.ext fun i ↦ by
      simp [b.height_one_of_mem_support i.property]
  simpa using LinearMap.congr_fun h x

end Coroots

/-- **The sum of the negative roots is `-2ρ`.** Root negation is a bijection from the negative
roots onto the positive ones. -/
theorem sum_root_negRootsFinset :
    ∑ i ∈ negRootsFinset P b, P.root i = -twoWeylVector P b := by
  have hinv := reflectionPerm_self_involutive P
  rw [twoWeylVector_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv hinv.toPerm (fun j ↦ ?_) fun j _ ↦ ?_
  · rw [mem_negRootsFinset, mem_posRootsFinset, Function.Involutive.coe_toPerm]
    exact (reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b j).symm
  · simp

/-- **A Weyl-group element moves the sum of the positive roots by minus twice the sum of the
inversions of its inverse**: `w (2ρ) - 2ρ = -2 ∑_{α > 0, w⁻¹ α < 0} α`. -/
theorem smul_twoWeylVector_sub_twoWeylVector (w : P.weylGroup) :
    w • twoWeylVector P b - twoWeylVector P b =
      -(2 : R) • ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  classical
  let := P.indexNeg
  -- `w` keeps the part of `2ρ` over the roots it keeps positive, and negates the rest.
  have hw : w • twoWeylVector P b =
      ∑ i ∈ posRootsFinset P b \ inversionsFinset P b w⁻¹, P.root i -
        ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
    rw [twoWeylVector_def, Finset.smul_sum,
      ← Finset.sum_sdiff (inversionsFinset_subset_posRootsFinset P b w)]
    simp_rw [weylGroup_apply_root]
    rw [sum_posRootsFinset_sdiff_inversionsFinset_comp_weylGroupToPerm, sub_eq_add_neg,
      ← sum_inversionsFinset_comp_neg_weylGroupToPerm P b w P.root, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [root_neg_index, neg_neg]
  rw [hw, twoWeylVector_def,
    ← Finset.sum_sdiff (inversionsFinset_subset_posRootsFinset P b w⁻¹)]
  module

/-- If `p` holds for exactly one of `β`, `-β` for every root `β`, the roots satisfying `p` add up
to `2ρ - 2 ∑_{β > 0, ¬ p β} β`. -/
theorem sum_root_filter_of_neg_iff [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j, p (P.reflectionPerm j j) ↔ ¬ p j) :
    ∑ j ∈ Finset.univ.filter p, P.root j =
      twoWeylVector P b - (2 : R) • ∑ j ∈ (posRootsFinset P b).filter (fun j ↦ ¬ p j),
        P.root j := by
  classical
  let := P.indexNeg
  have hinv := reflectionPerm_self_involutive P
  -- The negative roots satisfying `p` are the negatives of the positive roots failing it.
  have hneg : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ b.IsPos j), (if p j then P.root j else 0) =
      ∑ j ∈ posRootsFinset P b, (if p (-j) then P.root (-j) else 0) := by
    refine Finset.sum_equiv hinv.toPerm (fun j ↦ ?_) fun j _ ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posRootsFinset, mem_posRoots,
        Function.Involutive.coe_toPerm, ← indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]
    · simp only [Function.Involutive.coe_toPerm, ← indexNeg_neg, neg_neg]
  have hpos : Finset.univ.filter (fun j ↦ b.IsPos j) = posRootsFinset P b := by
    ext j
    simp [mem_posRoots]
  calc ∑ j ∈ Finset.univ.filter p, P.root j
      = ∑ j ∈ Finset.univ.filter (fun j ↦ b.IsPos j), (if p j then P.root j else 0) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ b.IsPos j), (if p j then P.root j else 0) := by
        rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter]
    _ = ∑ j ∈ posRootsFinset P b,
          (P.root j - (2 : R) • if ¬ p j then P.root j else 0) := by
        rw [hpos, hneg, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpj := hp j
        rw [← indexNeg_neg] at hpj
        by_cases h : p j
        · have h' : ¬ p (-j) := fun h'' ↦ hpj.mp h'' h
          simp only [h, h', ↓reduceIte, not_true_eq_false, smul_zero, sub_zero, add_zero]
        · have h' : p (-j) := hpj.mpr h
          simp only [h, h', ↓reduceIte, not_false_eq_true, zero_add, root_neg_index]
          module
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_filter, twoWeylVector_def]

omit [Finite ι] [CharZero R] in
/-- A Weyl-group element carries the roots satisfying `p` onto those whose image under its
inverse satisfies `p`. -/
theorem smul_sum_root_filter [Fintype ι] (w : P.weylGroup) (p : ι → Prop)
    [DecidablePred p] :
    w • ∑ j ∈ Finset.univ.filter p, P.root j =
      ∑ j ∈ Finset.univ.filter (fun j ↦ p (P.weylGroupToPerm w⁻¹ j)), P.root j := by
  rw [Finset.smul_sum]
  simp_rw [weylGroup_apply_root]
  refine Finset.sum_equiv (P.weylGroupToPerm w) (fun j ↦ ?_) fun j _ ↦ rfl
  simp [map_inv, Equiv.Perm.inv_def]

open scoped Classical in
/-- **Changing the base moves `2ρ` by twice a sum of roots**: for two bases `b` and `b'`,
`2ρ_{b'} - 2ρ_b = -2 ∑ α`, the sum over the roots positive for `b` but not for `b'`. So the two
Weyl vectors are congruent modulo the root lattice, whichever base is chosen. -/
theorem twoWeylVector_sub_twoWeylVector (b' : P.Base) :
    twoWeylVector P b' - twoWeylVector P b =
      -(2 : R) • ∑ j ∈ (posRootsFinset P b).filter (fun j ↦ ¬ b'.IsPos j), P.root j := by
  have := Fintype.ofFinite ι
  rw [twoWeylVector_def P b', posRootsFinset_eq_filter,
    sum_root_filter_of_neg_iff P b b'.IsPos (RootPairing.Base.IsPos.neg_iff_not b')]
  module

/-- **An equivalence of root pairings carries `2ρ` to `2ρ`**: the sum of the positive roots of the
transported base `b.map e` is the image of the sum of the positive roots of `b`. -/
@[simp]
theorem twoWeylVector_map {ι₂ M₂ N₂ : Type*} [Finite ι₂] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂} (e : P.Equiv P₂) :
    twoWeylVector P₂ (b.map e) = e.weightEquiv (twoWeylVector P b) := by
  have h : posRootsFinset P₂ (b.map e) = (posRootsFinset P b).map e.indexEquiv.toEmbedding := by
    ext j
    simp only [mem_posRootsFinset, posRoots_map, Finset.mem_map_equiv, Set.mem_image_equiv]
  rw [twoWeylVector_def, twoWeylVector_def, h, Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.toEmbedding_apply, RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Hom.root_weightMap_apply]

section Substitute

/-! ### Integral substitutes for the Weyl vector

Over an integral weight lattice `ρ` itself need not exist, since the sum of the positive roots
need not be divisible by `2`. A weight `d` pairing to `1` with every simple coroot can play its
role: `2d - 2ρ` is killed by every simple coroot, hence fixed by the Weyl group, so `d` moves under
the Weyl group exactly as `ρ` would. -/

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- If `⟨d, αᵢ^∨⟩ = 1` for a simple root `αᵢ`, then `αᵢ^∨` kills `2d - 2ρ`. -/
theorem coroot'_two_smul_sub_twoWeylVector_eq_zero {d : M} {i : ι} (hi : i ∈ b.support)
    (hd : P.coroot' i d = 1) :
    P.coroot' i ((2 : R) • d - twoWeylVector P b) = 0 := by
  rw [map_sub, map_smul, hd, coroot'_twoWeylVector P b hi, smul_eq_mul, mul_one, sub_self]

/-- **A weight pairing to `1` with every simple coroot differs from `ρ` by a Weyl-invariant
weight**: if `⟨d, αᵢ^∨⟩ = 1` for every simple root, then `2d - 2ρ` is fixed by the Weyl group. -/
theorem smul_two_smul_sub_twoWeylVector_of_forall_coroot'_eq_one {d : M}
    (hd : ∀ i ∈ b.support, P.coroot' i d = 1) (w : P.weylGroup) :
    w • ((2 : R) • d - twoWeylVector P b) = (2 : R) • d - twoWeylVector P b :=
  smul_eq_self_of_forall_coroot'_eq_zero b
    (fun i hi ↦ coroot'_two_smul_sub_twoWeylVector_eq_zero P b hi (hd i hi)) w

/-- **A weight pairing to `1` with every simple coroot moves as the Weyl vector does**: if
`⟨d, αᵢ^∨⟩ = 1` for every simple root and `2` is a non-zero-divisor on `M`, then
`w d - d = -∑_{α > 0, w⁻¹ α < 0} α`, the shift `TauCeti.smul_weylVector_sub_weylVector` of `ρ`. -/
theorem smul_sub_eq_neg_sum_inversionsFinset_of_forall_coroot'_eq_one {d : M}
    (hd : ∀ i ∈ b.support, P.coroot' i d = 1) (h2 : IsSMulRegular M (2 : R))
    (w : P.weylGroup) :
    w • d - d = -∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  refine h2 ?_
  have h := smul_two_smul_sub_twoWeylVector_of_forall_coroot'_eq_one P b hd w
  have h' := smul_twoWeylVector_sub_twoWeylVector P b w
  rw [smul_sub, smul_comm w (2 : R) d] at h
  dsimp only
  -- `linear_combination` would read the Weyl-group scalars as coefficients, so the two translates
  -- are made atoms first.
  generalize w • d = a at h ⊢
  generalize w • twoWeylVector P b = t at h h'
  linear_combination (norm := module) h + h'

end Substitute

section Weyl

variable [Invertible (2 : R)]

/-- **The Weyl vector `ρ`**: the half-sum of the positive roots of a base. -/
noncomputable def weylVector : M := ⅟(2 : R) • twoWeylVector P b

/-- `ρ` is half the sum of the positive roots, by definition. -/
lemma weylVector_def : weylVector P b = ⅟(2 : R) • twoWeylVector P b := by
  rw [weylVector]

/-- A root pairing without roots, such as the root datum of a torus, has `ρ = 0`. -/
@[simp]
theorem weylVector_of_isEmpty [IsEmpty ι] : weylVector P b = 0 := by
  rw [weylVector_def, twoWeylVector_of_isEmpty, smul_zero]

/-- Doubling the Weyl vector recovers the sum of the positive roots. -/
@[simp]
lemma two_smul_weylVector : (2 : R) • weylVector P b = twoWeylVector P b := by
  rw [weylVector, smul_smul, mul_invOf_self, one_smul]

/-- `n` times the sum of the positive roots is the multiple `2 n` of the Weyl vector. -/
theorem nsmul_twoWeylVector (n : ℕ) : n • twoWeylVector P b = (2 * n) • weylVector P b := by
  rw [← two_smul_weylVector, two_smul, ← two_nsmul, smul_smul, mul_comm]

/-- **A Weyl-group element moves the Weyl vector by minus the inversions of its inverse**:
`w ρ - ρ = -∑_{α > 0, w⁻¹ α < 0} α`. In particular `w ρ - ρ` is a sum of roots, whether or not
`ρ` is. -/
theorem smul_weylVector_sub_weylVector (w : P.weylGroup) :
    w • weylVector P b - weylVector P b = -∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  rw [weylVector_def, smul_comm, ← smul_sub, smul_twoWeylVector_sub_twoWeylVector, smul_smul,
    mul_neg, invOf_mul_self, neg_one_smul]

open scoped Classical in
/-- **Changing the base moves `ρ` by a sum of roots**: for two bases `b` and `b'`,
`ρ_{b'} - ρ_b = -∑ α`, the sum over the roots positive for `b` but not for `b'`. In particular
`ρ_{b'} - ρ_b` lies in the root lattice, whether or not `ρ` does. -/
theorem weylVector_sub_weylVector (b' : P.Base) :
    weylVector P b' - weylVector P b =
      -∑ j ∈ (posRootsFinset P b).filter (fun j ↦ ¬ b'.IsPos j), P.root j := by
  rw [weylVector_def, weylVector_def, ← smul_sub, twoWeylVector_sub_twoWeylVector, smul_smul,
    mul_neg, invOf_mul_self, neg_one_smul]

/-- **An equivalence of root pairings carries `ρ` to `ρ`**: the Weyl vector of the transported
base `b.map e` is the image of the Weyl vector of `b`. -/
@[simp]
theorem weylVector_map {ι₂ M₂ N₂ : Type*} [Finite ι₂] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂} (e : P.Equiv P₂) :
    weylVector P₂ (b.map e) = e.weightEquiv (weylVector P b) := by
  rw [weylVector_def, weylVector_def, twoWeylVector_map, map_smul]

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The Weyl vector pairs to `1` with every simple coroot**, `⟨ρ, αᵢ^∨⟩ = 1`. This is the
characteristic pairing identity that `ρ` is introduced for; it records the values of `ρ` on the
simple coroots, and over an abstract root pairing those values need not pin `ρ` down, since
nothing here says the simple coroots separate the points of `M`.

Not `@[simp]`, for the same reason as `TauCeti.coroot'_twoWeylVector`. -/
theorem coroot'_weylVector {i : ι} (hi : i ∈ b.support) : P.coroot' i (weylVector P b) = 1 := by
  rw [weylVector, map_smul, coroot'_twoWeylVector P b hi, smul_eq_mul, invOf_mul_self]

/-- **A simple reflection subtracts its simple root from the Weyl vector**, `sᵢ(ρ) = ρ - αᵢ`. -/
@[simp]
theorem reflection_weylVector {i : ι} (hi : i ∈ b.support) :
    P.reflection i (weylVector P b) = weylVector P b - P.root i := by
  rw [RootPairing.reflection_apply, coroot'_weylVector P b hi, one_smul]

/-- **The `ρ`-shift raises every simple coroot pairing by one.** This is the whole role of `ρ` in
the highest-weight theory: it converts the dominance condition `0 ≤ ⟨λ, αᵢ^∨⟩` into the strict one
`0 < ⟨λ + ρ, αᵢ^∨⟩`. -/
theorem coroot'_add_weylVector {i : ι} (hi : i ∈ b.support) (x : M) :
    P.coroot' i (x + weylVector P b) = P.coroot' i x + 1 := by
  rw [map_add, coroot'_weylVector P b hi]

/-- If the value of a simple coroot at `y` is a positive integer, then its value at `y - ρ` is a
natural number. -/
theorem _root_.RootPairing.exists_natCast_eq_coroot'_sub_weylVector {i : ι} (hi : i ∈ b.support)
    {y : M} {m : ℤ} (h : P.coroot' i y = m) (hm : 0 < m) :
    ∃ n : ℕ, P.coroot' i (y - weylVector P b) = n :=
  ⟨(m - 1).toNat, by
    rw [map_sub, h, coroot'_weylVector P b hi, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m - 1), Int.cast_sub, Int.cast_one]⟩

/-- **The dot action of a simple reflection.** Conjugating the reflection `sᵢ` by the translation
by `ρ` gives `sᵢ ⬝ λ = λ - (⟨λ, αᵢ^∨⟩ + 1) αᵢ`. Only this formula on weights is proved here; it is
the shifted Weyl group action that the highest-weight theory uses in place of the linear one, but
the statement that it permutes the highest weights of a given central character belongs to that
setting and needs its hypotheses. -/
theorem reflection_add_weylVector_sub_weylVector {i : ι} (hi : i ∈ b.support) (x : M) :
    P.reflection i (x + weylVector P b) - weylVector P b
      = x - (P.coroot' i x + 1) • P.root i := by
  rw [RootPairing.reflection_apply, coroot'_add_weylVector P b hi]
  abel

/-- **The Weyl vector pairs with an arbitrary coroot to give the height of that coroot**,
`⟨ρ, α^∨⟩ = ht(α^∨)`. In particular the pairing is an integer, which for a simple coroot is the
value `1` of `TauCeti.coroot'_weylVector`.

Not `@[simp]`, for the same reason as `TauCeti.coroot'_twoWeylVector`. -/
theorem coroot'_weylVector_eq_height_flip (i : ι) :
    P.coroot' i (weylVector P b) = (b.flip.height i : R) := by
  rw [weylVector_def, map_smul, coroot'_twoWeylVector_eq_two_mul_height_flip, smul_eq_mul,
    ← mul_assoc, invOf_mul_self, one_mul]

/-- If every simple coroot takes an integer value at `y - ρ`, then every coroot takes an integer
value at `y`. -/
theorem _root_.RootPairing.exists_intCast_eq_coroot'_of_sub_weylVector {y : M}
    (hy : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i (y - weylVector P b) = n) (j : ι) :
    ∃ n : ℤ, P.coroot' j y = n := by
  obtain ⟨m, hm⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b hy j
  rw [map_sub, coroot'_weylVector_eq_height_flip, sub_eq_iff_eq_add] at hm
  exact ⟨m + b.flip.height j, by rw [hm, Int.cast_add]⟩

/-- **The Weyl vector pairs to a nonzero scalar with every coroot.** This is the nonvanishing of
the denominators `⟨ρ, α^∨⟩` of the Weyl dimension formula, and it needs no order on the coefficient
ring: the pairing is the height of the coroot, and no root has height zero. -/
theorem coroot'_weylVector_ne_zero (i : ι) : P.coroot' i (weylVector P b) ≠ 0 := by
  rw [coroot'_weylVector_eq_height_flip]
  exact_mod_cast b.flip.height_ne_zero i

/-- **The Weyl vector is a regular weight**, lying on no wall. Over a partially ordered domain
this also follows from `TauCeti.weylVector_mem_openDominantChamber`; the point of the present
form is that it holds with no order at all, which is the situation of a root system attached to a
Lie algebra over an algebraically closed field. -/
theorem isRegularWeight_weylVector : IsRegularWeight P (weylVector P b) :=
  (isRegularWeight_iff P _).mpr (coroot'_weylVector_ne_zero P b)

/-- The Weyl vector is nonzero as soon as there is a root at all. -/
theorem weylVector_ne_zero [Nonempty ι] : weylVector P b ≠ 0 :=
  (isRegularWeight_weylVector P b).ne_zero

end Weyl

/-- **The sum of the positive roots is nonnegative on dominant coweights**, `0 ≤ ⟨2ρ, x⟩`. -/
theorem toLinearMap_twoWeylVector_nonneg [Preorder R] [IsOrderedAddMonoid R] {x : N}
    (hx : x ∈ dominantChamber P.flip b.flip) : 0 ≤ P.toLinearMap (twoWeylVector P b) x := by
  rw [twoWeylVector_def]
  exact toLinearMap_apply_nonneg_of_mem_posRootCone ((mem_dominantChamber_flip_iff P b x).mp hx)
    (sum_root_mem_posRootCone_of_subset P b subset_rfl)

section OrderedTwoWeylVector

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]

/-- **Twice the Weyl vector is strictly dominant**: it pairs to `2` with every simple coroot.
Unlike `TauCeti.weylVector_mem_openDominantChamber`, this needs no inverse of `2`. -/
theorem twoWeylVector_mem_openDominantChamber :
    twoWeylVector P b ∈ openDominantChamber P b :=
  (mem_openDominantChamber P b _).mpr fun i hi ↦ by
    rw [coroot'_twoWeylVector P b hi]
    exact two_pos

omit [CharZero R] in
/-- **The open dominant chamber is nonempty**: twice the Weyl vector pairs to `2` with every simple
coroot, so it is strictly dominant. -/
theorem openDominantChamber_nonempty : (openDominantChamber P b).Nonempty :=
  ⟨twoWeylVector P b, twoWeylVector_mem_openDominantChamber P b⟩

omit [CharZero R] in
/-- **A dominant weight in the negative of the positive root cone is zero**: if `y` is dominant and
`-y` is a nonnegative integer combination of the simple roots, then `y = 0`. The sum `2ρ^∨` of the
positive coroots pairs to `2` with every simple root and nonnegatively with every dominant weight,
so it pairs to `0` with `-y` only when every coefficient of `-y` vanishes.

This is the counterpart of `TauCeti.eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos` for a
reduced root pairing that need not be a root system, such as a root datum whose roots do not span.
That lemma needs `[P.IsRootSystem]`, and this one does not. The two reducedness hypotheses follow
from the base and the other hypotheses (`RootPairing.Base.isReduced`). -/
theorem eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone [P.flip.IsReduced] {y : M}
    (hy : y ∈ dominantChamber P b) (hcone : -y ∈ posRootCone P b) : y = 0 := by
  obtain ⟨c, hc⟩ := (mem_posRootCone P b).mp hcone
  have hnonneg : 0 ≤ P.toLinearMap y (twoWeylVector P.flip b.flip) := by
    rw [twoWeylVector_def, map_sum]
    refine Finset.sum_nonneg fun β hβ ↦ coroot'_nonneg_of_mem_posRoots P b hy ?_
    rw [mem_posRootsFinset, mem_posRoots, Base.isPos_flip_iff] at hβ
    exact (mem_posRoots P b β).mpr hβ
  have hval : P.toLinearMap (-y) (twoWeylVector P.flip b.flip) =
      2 * ∑ j ∈ b.support, (c j : R) := by
    rw [hc, map_sum, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_nsmul, LinearMap.smul_apply, P.toLinearMap_root_twoWeylVector_flip b hj, nsmul_eq_mul,
      mul_comm]
  have hsum : ∑ j ∈ b.support, (c j : R) = 0 := by
    rw [map_neg, LinearMap.neg_apply] at hval
    have : 0 ≤ ∑ j ∈ b.support, (c j : R) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp hsum
  rw [← neg_neg y, hc, Finset.sum_eq_zero fun j hj ↦ by simp [Nat.cast_eq_zero.mp (hc0 j hj)],
    neg_zero]

end OrderedTwoWeylVector

section Ordered

variable [IsDomain R] [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R]
  [Invertible (2 : R)]
  [P.IsCrystallographic] [P.IsReduced]

/-- **Shifting a dominant weight by `ρ` makes it strictly dominant.** -/
theorem add_weylVector_mem_openDominantChamber {x : M} (hx : x ∈ dominantChamber P b) :
    x + weylVector P b ∈ openDominantChamber P b := by
  rw [mem_openDominantChamber]
  intro i hi
  rw [coroot'_add_weylVector P b hi]
  exact lt_of_le_of_lt ((mem_dominantChamber P b x).mp hx i hi) (lt_add_one _)

variable {P b} in
/-- **The coroot of every positive root is positive on a dominant weight shifted by `ρ`.** For the
simple coroots this is `TauCeti.add_weylVector_mem_openDominantChamber`. -/
theorem coroot'_add_weylVector_pos {x : M} (hx : x ∈ dominantChamber P b) {j : ι}
    (hj : b.IsPos j) : 0 < P.coroot' j (x + weylVector P b) :=
  have := P.flip_isReduced
  coroot'_pos_of_mem_posRoots P b (add_weylVector_mem_openDominantChamber P b hx)
    ((mem_posRoots P b j).mpr hj)

/-- **The Weyl vector is strictly dominant**, hence a regular weight: it lies on no wall of the
dominant chamber. -/
theorem weylVector_mem_openDominantChamber :
    weylVector P b ∈ openDominantChamber P b := by
  simpa using add_weylVector_mem_openDominantChamber P b (zero_mem_dominantChamber P b)

/-- If a simple coroot takes an integer value at `y - ρ` and is positive at `y`, then it is
nonnegative at `y - ρ`. -/
theorem _root_.RootPairing.coroot'_sub_weylVector_nonneg {i : ι} (hi : i ∈ b.support) {y : M}
    (hy : ∃ n : ℤ, P.coroot' i (y - weylVector P b) = n) (h : 0 < P.coroot' i y) :
    0 ≤ P.coroot' i (y - weylVector P b) := by
  obtain ⟨n, hn⟩ := hy
  rw [← sub_add_cancel y (weylVector P b), coroot'_add_weylVector P b hi, hn] at h
  rw [hn]
  have : 0 < n + 1 := by exact_mod_cast h
  exact_mod_cast (by omega : 0 ≤ n)

/-- **The Weyl vector pairs to at least `1` with the coroot of every positive root.** This sharpens
`RootPairing.coroot'_pos_of_mem_posRoots` at `ρ` from a strict inequality to an integral one: the
pairing is the height of the coroot, a positive integer. It is the positivity of the denominators
of the Weyl dimension formula. -/
theorem one_le_coroot'_weylVector_of_mem_posRoots [P.flip.IsReduced] {i : ι}
    (hi : i ∈ posRoots P b) : 1 ≤ P.coroot' i (weylVector P b) := by
  rw [coroot'_weylVector_eq_height_flip]
  exact_mod_cast one_le_height_of_mem_posRoots P.flip b.flip (by rwa [posRoots_flip])

/-- **The Weyl vector pairs to at most `-1` with the coroot of every negative root.** -/
theorem coroot'_weylVector_le_neg_one_of_mem_negRoots [P.flip.IsReduced] {i : ι}
    (hi : i ∈ negRoots P b) : P.coroot' i (weylVector P b) ≤ -1 := by
  rw [coroot'_weylVector_eq_height_flip]
  have h : b.flip.height i ≤ -1 := by
    have := height_neg_of_mem_negRoots P.flip b.flip (by rwa [negRoots_flip])
    omega
  exact_mod_cast h

end Ordered

end TauCeti
