/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Notation.Indicator
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Card
import TauCeti.Data.Set.BoolIndicator

/-!
# Hamming support, and Hamming data under coordinate decompositions and reindexing

This file builds on `hammingNorm`, `hammingDist`, and `hammingDist_eq_hammingNorm` from
`Mathlib.InformationTheory.Hamming`.

The Hamming support of a word `x : ι → A` is `Function.support x`, the set of its nonzero
coordinates, and its Hamming weight is the number of elements of that support. The first part of
this file relates `Function.support`, its finset version, `hammingNorm` and `hammingDist`: the
distance from `x` to `y` is the weight of `y - x`, and the weight of a sum is governed by

```text
wt(x + y) + #(supp x ∩ supp y) + #(supp x \ supp (x + y)) = wt x + wt y,
```

where the last set consists of the coordinates at which `y` cancels `x`. It follows that weight is
additive on words with disjoint supports; weight is also subadditive. Scaling coordinatewise by `c`
intersects the support with `supp c`. The weight of an integer vector, and of its image in any
additive group with one (such as its reduction modulo `n`), is at most the vector's sum of squares.
Two words that agree on a finite set `s` of coordinates are at distance at most
`Fintype.card ι - #s` (`TauCeti.hammingDist_le_card_sub_card_of_restrict_eq`).

The file also records that Hamming weight and distance on a function whose domain is a disjoint
union split as sums over the two coordinate types, and that on `Fin (n + 1)` they split off the
first coordinate (`TauCeti.hammingNorm_cons`, `TauCeti.hammingDist_cons`). Weight is additive on
concatenated words (`TauCeti.hammingNorm_append`), and also splits over a retained coordinate set
and its complement. These identities let constructions assembled from independent coordinate blocks
reduce their Hamming data to the data of the blocks.
On a product of finite types, the weight is the sum of the row weights
(`Function.hammingNorm_eq_sum_curry`). A lower bound on each nonzero row thus gives a
lower bound on the total weight (`Function.card_filter_mul_le_hammingNorm_of_forall_curry`).

It also proves that Hamming distance and Hamming weight are invariant under relabelling a finite
coordinate type along an equivalence, and evaluates a product with one factor for agreements
and another for disagreements (`TauCeti.prod_ite_eq_pow_mul_pow_hammingDist`). Comparing a word
to zero gives the factorization of weight monomials `X^(n - wt x) Y^(wt x)` over the coordinates.
For set indicators, weight is cardinality and distance is the cardinality of the symmetric
difference; the restriction `(B : Set ι).indicator x` of a word to a finite set `B` has weight at
most `#B`, and `Pi.single i a` has at most one nonzero coordinate, so its weight is at most `1`.
The words of weight `1` are the words `Pi.single i a` with `a ≠ 0`
(`TauCeti.hammingNorm_eq_one_iff_exists_eq_single`).

The Hamming weight of a Boolean word counts its true coordinates
(`TauCeti.hammingNorm_eq_card_filter`). Among words of positive length, exactly half have even
weight (`TauCeti.natCard_even_hammingNorm`).

Finally, for a word `c : ι → A` over a finite alphabet and any `x` in a commutative semiring,
`∑ y, x ^ hammingDist y c = (1 + (|A| - 1) x) ^ card ι` (`TauCeti.sum_pow_hammingDist_eq`), and
for every radius `D` and word `a` a greedy code through `a` has distinct words at distance more
than `D` and meets every closed ball of radius `D`
(`TauCeti.exists_finset_pairwise_lt_hammingDist_forall_exists`). Both are adapted from the
lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Nonparametric/LowerBounds/Testing.lean` (`CKSD.sum_pow_hammingDist_eq`,
`CKSD.exists_hamming_packing`). Two words agree in `n - d(x, y)` coordinates
(`TauCeti.card_filter_eq_add_hammingDist`). For a finite code `C`, the sum of the distances over the
ordered pairs of words plus `∑_i ∑_a m_{i,a}²` is `n |C|²`, where `m_{i,a}` is the number of words
with letter `a` at `i` and `a` ranges over any finite set of letters that contains the letters of
`C` at `i` (`Finset.sum_sum_hammingDist_add_sum_sum_sq`); the Plotkin bound uses it. Counted as
subtypes, the support of a word has `wt x` elements and its complement `n - wt x`
(`TauCeti.natCard_subtype_apply_ne_zero`, `TauCeti.natCard_subtype_apply_eq_zero`). A word of weight
at least `#t + 2` has two distinct nonzero coordinates outside a finite set `t` of coordinates, and
a word with at least `#t + 2` zero coordinates has two distinct zero coordinates outside `t`
(`TauCeti.exists_ne_apply_ne_zero_of_card_add_one_lt_hammingNorm`,
`TauCeti.exists_ne_apply_eq_zero_of_card_add_one_add_hammingNorm_lt_card`).

This file also proves that changing one coordinate moves a word by distance at most one (exactly
one when the value changes), that two words with a subsingleton index type are at distance at
most one, and that two words at distance
at most `k + 1` are joined through a word at distance at most `1` from the first and `k` from the
second (`TauCeti.exists_hammingDist_le_one_and_hammingDist_le`), the step of an induction along a
path of single-coordinate changes. Iterating that split, two words at distance at most `s + t`
are joined through a word at distance at most `s` from the first and `t` from the second
(`TauCeti.exists_hammingDist_le_of_le_add`), and for `s = t` this is a common word within
distance `t` of both (`TauCeti.exists_hammingDist_le_of_le_two_mul`). Changing coordinate `i` of
`y` to `b` trades the contribution of `i` to the distance from `x`
(`TauCeti.hammingDist_update_right_add`), the words at distance `1`
are the single-coordinate changes (`TauCeti.hammingDist_eq_one_iff`), and permuting the coordinates
together with a bijection of the letters at each coordinate preserves the Hamming distance
(`Equiv.hammingDist_piCongr`). Two words that agree off one coordinate are at distance at most one;
changing the same coordinate of two words, to values `b` and `b'`, raises their distance by at most
one, and not at all when `b = b'` (`TauCeti.hammingDist_update_update_le`). In the metric space
`Hamming β`, distinct words are at distance at least one, the diameter is at most the number of
coordinates, and two words that are neither equal nor at distance one have a third word strictly
between them (`Hamming.exists_dist_add_dist_eq_of_dist_ne_one`), the input of path coupling.
-/

public section

namespace Finset

open scoped symmDiff

variable {ι A : Type*} [Fintype ι] [Zero A] [One A] [NeZero (1 : A)] [DecidableEq A]

/-- The Hamming weight of the indicator of a finite subset is its cardinality. -/
@[simp]
theorem hammingNorm_indicator_one (s : Finset ι) :
    hammingNorm ((s : Set ι).indicator (1 : ι → A)) = s.card := by
  classical
  rw [hammingNorm]
  congr 1
  ext i
  by_cases hi : i ∈ s <;>
    simp [Set.indicator_apply, hi, NeZero.ne]

/-- Two indicators differ at exactly the elements of the symmetric difference of their sets. -/
@[simp]
theorem hammingDist_indicator_one [DecidableEq ι] (s t : Finset ι) :
    hammingDist ((s : Set ι).indicator (1 : ι → A)) ((t : Set ι).indicator 1) = (s ∆ t).card := by
  classical
  rw [hammingDist]
  congr 1
  ext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [Set.indicator_apply, Finset.mem_symmDiff, hs, ht, NeZero.ne,
      NeZero.ne' (1 : A)]

end Finset

/-- The Hamming weight of the indicator of the range of an injective family of coordinates is the
number of members of the family. -/
@[simp]
theorem Function.Injective.hammingNorm_indicator_range_one {κ ι A : Type*} [Fintype κ] [Fintype ι]
    [Zero A] [One A] [NeZero (1 : A)] [DecidableEq A] {v : κ → ι} (hv : Function.Injective v) :
    hammingNorm ((Set.range v).indicator (1 : ι → A)) = Fintype.card κ := by
  classical
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Finset.hammingNorm_indicator_one,
    Finset.card_image_of_injective _ hv, Finset.card_univ]

namespace TauCeti

/-! ### Hamming support -/

section Support

open Function

variable {ι A : Type*}

section Zero

variable [Fintype ι] [Zero A] [DecidableEq A]

/-- The Hamming weight of a word is the number of elements of its support. -/
theorem hammingNorm_eq_ncard_support (x : ι → A) : hammingNorm x = (support x).ncard := by
  rw [hammingNorm, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
  rfl

/-- The Hamming weight of a word is the cardinality of its support, viewed as a finset. -/
theorem hammingNorm_eq_card_toFinset_support (x : ι → A) [Fintype (support x)] :
    hammingNorm x = (support x).toFinset.card := by
  rw [hammingNorm_eq_ncard_support, Set.ncard_eq_toFinset_card']

/-- The restriction `(B : Set ι).indicator x` of a word to a finite set `B` of coordinates,
which replaces the coordinates outside `B` by zero, has weight at most `#B`. -/
theorem hammingNorm_indicator_le (B : Finset ι) (x : ι → A) :
    hammingNorm ((B : Set ι).indicator x) ≤ B.card := by
  rw [hammingNorm_eq_ncard_support, ← Set.ncard_coe_finset B]
  exact Set.ncard_le_ncard Set.support_indicator_subset B.finite_toSet

/-- `Pi.single i a` has at most one nonzero coordinate, so its weight is at most `1`. -/
theorem hammingNorm_single_le_one [DecidableEq ι] (i : ι) (a : A) :
    hammingNorm (Pi.single i a : ι → A) ≤ 1 := by
  rw [hammingNorm_eq_ncard_support, ← Set.ncard_singleton i]
  exact Set.ncard_le_ncard Pi.support_single_subset (Set.finite_singleton i)

/-- A word whose support is contained in the support of another word has at most its weight. -/
theorem hammingNorm_le_hammingNorm_of_support_subset {B : Type*} [Zero B] [DecidableEq B]
    {x : ι → A} {y : ι → B} (h : support x ⊆ support y) : hammingNorm x ≤ hammingNorm y := by
  simpa only [hammingNorm_eq_ncard_support] using Set.ncard_le_ncard h

/-- Two words with the same support have the same Hamming weight. -/
theorem hammingNorm_eq_hammingNorm_of_support_eq {B : Type*} [Zero B] [DecidableEq B]
    {x : ι → A} {y : ι → B} (h : support x = support y) : hammingNorm x = hammingNorm y := by
  simp only [hammingNorm_eq_ncard_support, h]

end Zero

/-- The Hamming distance between two words is the number of coordinates at which they differ. -/
theorem hammingDist_eq_ncard_setOf_ne {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) : hammingDist x y = {i | x i ≠ y i}.ncard := by
  rw [hammingDist, ← Set.ncard_coe_finset, Finset.coe_filter_univ]

/-- Two words that agree on a set `s` of coordinates differ only outside `s`, so their Hamming
distance is at most the number of coordinates outside `s`. -/
theorem hammingDist_le_card_sub_card_of_restrict_eq {β : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (β i)] {s : Finset ι} {x y : ∀ i, β i} (h : s.restrict x = s.restrict y) :
    hammingDist x y ≤ Fintype.card ι - s.card := by
  classical
  rw [← Finset.card_compl, hammingDist]
  refine Finset.card_le_card fun i hi ↦ Finset.mem_compl.2 fun his ↦ (Finset.mem_filter.1 hi).2 ?_
  simpa using congr_fun h ⟨i, his⟩

/-- Negation preserves Hamming weight. -/
@[simp]
theorem hammingNorm_neg {β : ι → Type*} [Fintype ι] [∀ i, SubtractionMonoid (β i)]
    [∀ i, DecidableEq (β i)] (x : ∀ i, β i) : hammingNorm (-x) = hammingNorm x :=
  hammingNorm_comp (fun _ ↦ Neg.neg) (fun _ ↦ neg_injective) (fun _ ↦ neg_zero)

section AddGroup

variable {β : ι → Type*} [Fintype ι] [∀ i, AddGroup (β i)] [∀ i, DecidableEq (β i)]

/-- The Hamming distance from `x` to `y` is the Hamming weight of `x - y`. -/
theorem hammingDist_eq_hammingNorm_sub (x y : ∀ i, β i) :
    hammingDist x y = hammingNorm (x - y) := by
  simp_rw [hammingDist, hammingNorm, Pi.sub_apply, ne_eq, sub_eq_zero]

/-- The Hamming distance from `x` to `y` is the Hamming weight of `y - x`. -/
theorem hammingDist_eq_hammingNorm_sub' (x y : ∀ i, β i) :
    hammingDist x y = hammingNorm (y - x) := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm_sub]

end AddGroup

/-- The Hamming distance from `x` to `y` is the number of elements of the support of `y - x`. -/
theorem hammingDist_eq_ncard_support_sub [Fintype ι] [AddGroup A] [DecidableEq A]
    (x y : ι → A) : hammingDist x y = (support (y - x)).ncard := by
  rw [hammingDist_eq_hammingNorm_sub', hammingNorm_eq_ncard_support]

/-- Hamming weight is subadditive. -/
theorem hammingNorm_add_le {β : ι → Type*} [Fintype ι] [∀ i, AddZeroClass (β i)]
    [∀ i, DecidableEq (β i)] (x y : ∀ i, β i) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  classical
  refine (Finset.card_le_card fun i ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_union, Finset.mem_filter_univ, Pi.add_apply]
  grind [add_zero]

/-- The Hamming weight of a difference is at most the sum of the weights. -/
theorem hammingNorm_sub_le {β : ι → Type*} [Fintype ι] [∀ i, SubtractionMonoid (β i)]
    [∀ i, DecidableEq (β i)] (x y : ∀ i, β i) :
    hammingNorm (x - y) ≤ hammingNorm x + hammingNorm y := by
  simpa only [sub_eq_add_neg, hammingNorm_neg] using hammingNorm_add_le x (-y)

section AddZeroClass

variable [Fintype ι] [AddZeroClass A] [DecidableEq A]

/-- The **weight of a sum**. Coordinates in the support of both words are counted twice on the
right, and the coordinates at which `y` cancels `x` are lost from the support of `x + y`. -/
theorem hammingNorm_add_add_ncard_inter_add_ncard_sdiff (x y : ι → A) :
    hammingNorm (x + y) + (support x ∩ support y).ncard + (support x \ support (x + y)).ncard =
      hammingNorm x + hammingNorm y := by
  -- Every coordinate in the support of `x` or `y` either survives in `x + y` or is a coordinate
  -- at which `y` cancels `x`, and these two cases are disjoint.
  have hunion : support (x + y) ∪ (support x \ support (x + y)) = support x ∪ support y := by
    ext i
    by_cases hx : x i = 0 <;> simp [hx]
  have hdisj := Set.ncard_union_eq (Set.disjoint_sdiff_right (s := support (x + y))
    (t := support x))
  rw [hunion] at hdisj
  have hinter := Set.ncard_union_add_ncard_inter (support x) (support y)
  simp only [hammingNorm_eq_ncard_support]
  omega

/-- Words with disjoint supports have additive Hamming weight. -/
theorem hammingNorm_add_of_disjoint {x y : ι → A} (h : Disjoint (support x) (support y)) :
    hammingNorm (x + y) = hammingNorm x + hammingNorm y := by
  have hdiff : support x \ support (x + y) = ∅ := by
    refine Set.sdiff_eq_empty.mpr fun i hi ↦ ?_
    have hy : y i = 0 := Function.notMem_support.mp (Set.disjoint_left.mp h hi)
    simpa [hy] using hi
  have := hammingNorm_add_add_ncard_inter_add_ncard_sdiff x y
  rw [h.inter_eq, hdiff, Set.ncard_empty] at this
  omega

/-- A word of Hamming weight at most `t₁ + t₂` is the sum of a word of weight at most `t₁` and a
word of weight at most `t₂`. -/
theorem exists_add_eq_and_hammingNorm_le_of_hammingNorm_le_add {x : ι → A} {t₁ t₂ : ℕ}
    (h : hammingNorm x ≤ t₁ + t₂) :
    ∃ y z : ι → A, y + z = x ∧ hammingNorm y ≤ t₁ ∧ hammingNorm z ≤ t₂ := by
  classical
  -- `S` is the support of `x`, and `B ⊆ S` keeps `hammingNorm x - t₂ ≤ t₁` of its coordinates.
  let S : Finset ι := {i | x i ≠ 0}
  have hS : S.card = hammingNorm x := by rw [hammingNorm]
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (s := S) (n := hammingNorm x - t₂) (by omega)
  refine ⟨(B : Set ι).indicator x, ((S \ B : Finset ι) : Set ι).indicator x, ?_,
    (hammingNorm_indicator_le B x).trans (by omega), (hammingNorm_indicator_le _ x).trans ?_⟩
  · ext i
    by_cases hi : i ∈ B
    · simp [hi]
    · by_cases hx : x i = 0 <;> simp [hi, hx, S]
  · rw [Finset.card_sdiff_of_subset hBS]
    omega

end AddZeroClass

/-- The weight of a coordinatewise scaling `c • x` is the number of coordinates at which both
`c` and `x` are nonzero. -/
theorem hammingNorm_smul_eq_ncard_inter [Fintype ι] {R : Type*} [Semiring R] [IsCancelMulZero R]
    [AddCommMonoid A] [Module R A] [Module.IsTorsionFree R A] [DecidableEq A] (c : ι → R)
    (x : ι → A) : hammingNorm (c • x) = (support c ∩ support x).ncard := by
  rw [hammingNorm_eq_ncard_support]
  congr 1
  ext i
  simp

end Support

variable {ι κ : Type*} {β : ι ⊕ κ → Type*}

/-- A constant word has full weight unless its constant value is zero. -/
@[simp]
theorem hammingNorm_const {A : Type*} [Fintype ι] [Zero A] [DecidableEq A] (a : A) :
    hammingNorm (Function.const ι a) = if a = 0 then 0 else Fintype.card ι := by
  by_cases ha : a = 0 <;> simp [hammingNorm, Function.const, ha]

/-- The Hamming weight of an integer vector is bounded by its sum of squares. -/
theorem hammingNorm_le_sum_sq [Fintype ι] (z : ι → ℤ) : (hammingNorm z : ℤ) ≤ ∑ i, z i ^ 2 := by
  have hsum : ∑ i, (if z i ≠ 0 then (1 : ℤ) else 0) ≤ ∑ i, z i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hz
    · have := sq_pos_of_ne_zero hz
      omega
    · exact sq_nonneg _
  simpa only [Finset.sum_boole, hammingNorm] using hsum

/-- The Hamming weight of the image of an integer vector in any additive group with one, such as
its reduction modulo `n`, is bounded by its sum of squares. -/
theorem hammingNorm_intCast_le_sum_sq [Fintype ι] (R : Type*) [AddGroupWithOne R]
    [DecidableEq R] (z : ι → ℤ) : (hammingNorm (fun i ↦ (z i : R)) : ℤ) ≤ ∑ i, z i ^ 2 :=
  -- Casting coordinatewise sends `0` to `0`, so it cannot increase the Hamming weight.
  (Nat.cast_le.mpr <| hammingNorm_comp_le_hammingNorm (fun _ ↦ Int.cast) fun _ ↦
    Int.cast_zero).trans (hammingNorm_le_sum_sq z)

/-- The Hamming distance between two pairs of words combined on a disjoint union is the sum of
the distances between the respective words. -/
@[simp]
theorem hammingDist_sumRec [Fintype ι] [Fintype κ] [∀ z, DecidableEq (β z)]
    (x x' : ∀ i, β (.inl i)) (y y' : ∀ j, β (.inr j)) :
    hammingDist (Sum.rec (motive := β) x y) (Sum.rec (motive := β) x' y') =
      hammingDist x x' + hammingDist y y' := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fintype.sum_sum_type]

/-- The Hamming weight of two words combined on a disjoint union is the sum of their weights. -/
@[simp]
theorem hammingNorm_sumRec [Fintype ι] [Fintype κ] [∀ z, DecidableEq (β z)]
    [∀ z, Zero (β z)] (x : ∀ i, β (.inl i)) (y : ∀ j, β (.inr j)) :
    hammingNorm (Sum.rec (motive := β) x y) = hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_sum_type]

/-- The Hamming distance between two pairs of words over a common alphabet, combined on a disjoint
union, is the sum of the distances between the respective words. -/
@[simp]
theorem hammingDist_sumElim {A : Type*} [Fintype ι] [Fintype κ] [DecidableEq A]
    (x x' : ι → A) (y y' : κ → A) :
    hammingDist (Sum.elim x y) (Sum.elim x' y') = hammingDist x x' + hammingDist y y' :=
  hammingDist_sumRec (β := fun _ ↦ A) x x' y y'

/-- The Hamming weight of two words over a common alphabet, combined on a disjoint union, is the
sum of their weights. -/
@[simp]
theorem hammingNorm_sumElim {A : Type*} [Fintype ι] [Fintype κ] [DecidableEq A] [Zero A]
    (x : ι → A) (y : κ → A) :
    hammingNorm (Sum.elim x y) = hammingNorm x + hammingNorm y :=
  hammingNorm_sumRec (β := fun _ ↦ A) x y

/-- The Hamming weight of an array is the sum of the Hamming weights of its rows. -/
theorem _root_.Function.hammingNorm_eq_sum_curry {F U P : Type*} [Zero F] [Fintype U]
    [Fintype P] (x : U × P → F) [DecidableEq F] :
    hammingNorm x = ∑ u, hammingNorm (Function.curry x u) := by
  simp only [hammingNorm, Finset.card_filter]
  simp only [Function.curry_apply]
  exact Fintype.sum_prod_type fun p ↦ if x p ≠ 0 then 1 else 0

open Finset in
/-- If every nonzero row has weight at least `d`, the weight of the array is at least
the number of nonzero rows times `d`. -/
theorem _root_.Function.card_filter_mul_le_hammingNorm_of_forall_curry
    {F U P A : Type*} [Zero F] [Fintype U] [Fintype P] [NonAssocSemiring A] [Preorder A]
    [AddLeftMono A] {d : A} (x : U × P → F) [DecidableEq F]
    (h : ∀ u, Function.curry x u ≠ 0 → d ≤ hammingNorm (Function.curry x u)) :
    (#{u | Function.curry x u ≠ 0} : A) * d ≤ hammingNorm x := by
  rw [← nsmul_eq_mul, x.hammingNorm_eq_sum_curry,
    ← sum_filter_of_ne (p := fun u ↦ Function.curry x u ≠ 0)
      (fun _ _ hn ↦ hammingNorm_ne_zero_iff.mp hn), Nat.cast_sum]
  exact card_nsmul_le_sum _ _ _ fun u hu ↦ h u (mem_filter.mp hu).2

/-- The Hamming distance between two words on `Fin (n + 1)` is the distance between their tails,
plus one if their first letters differ. -/
theorem hammingDist_cons {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, DecidableEq (X i)]
    (a b : X 0) (x y : ∀ i : Fin n, X i.succ) :
    hammingDist (Fin.cons a x : ∀ i, X i) (Fin.cons b y) =
      hammingDist x y + if a = b then 0 else 1 := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : a = b <;> simp [h, add_comm]

/-- The Hamming distance between two words is the distance between their tails, plus one if
their first letters differ. -/
theorem hammingDist_eq_hammingDist_tail_add {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, DecidableEq (X i)] (x y : ∀ i, X i) :
    hammingDist x y = hammingDist (Fin.tail x) (Fin.tail y) + if x 0 = y 0 then 0 else 1 := by
  simpa only [Fin.cons_self_tail] using
    hammingDist_cons (x 0) (y 0) (Fin.tail x) (Fin.tail y)

/-- The Hamming weight of a word on `Fin (n + 1)` is the weight of its tail, plus one if its first
letter is nonzero. -/
theorem hammingNorm_cons {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, Zero (X i)]
    [∀ i, DecidableEq (X i)] (a : X 0) (x : ∀ i : Fin n, X i.succ) :
    hammingNorm (Fin.cons a x : ∀ i, X i) = hammingNorm x + if a = 0 then 0 else 1 := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : a = 0 <;> simp [h, add_comm]

/-- The Hamming weight of a concatenation of two words is the sum of their weights. -/
@[simp]
theorem hammingNorm_append {A : Type*} [Zero A] [DecidableEq A] {m n : ℕ} (x : Fin m → A)
    (y : Fin n → A) : hammingNorm (Fin.append x y) = hammingNorm x + hammingNorm y := by
  simp [hammingNorm, Finset.card_filter, Fin.sum_univ_add]

/-- Hamming weight splits over a retained coordinate set and its complement. -/
theorem hammingNorm_eq_domRestrict_add_domRestrict_compl {A : ι → Type*} [Fintype ι]
    [∀ i, Zero (A i)] [∀ i, DecidableEq (A i)]
    (s : Set ι) [DecidablePred (· ∈ s)] (x : ∀ i, A i) :
    hammingNorm x = hammingNorm (s.domRestrict x) + hammingNorm (sᶜ.domRestrict x) := by
  simp only [hammingNorm, Finset.card_filter]
  exact (Fintype.sum_subtype_add_sum_subtype (· ∈ s) _).symm

open Finset in
/-- The coordinates where two words agree, together with the coordinates where they differ,
number `n`. -/
theorem card_filter_eq_add_hammingDist {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) : #{i | x i = y i} + hammingDist x y = Fintype.card ι := by
  rw [hammingDist, ← card_univ]
  exact card_filter_add_card_filter_not _

open Finset in
/-- The zero coordinates of a word, together with its weight, number `n`. -/
theorem card_filter_eq_zero_add_hammingNorm {β : ι → Type*} [Fintype ι] [∀ i, Zero (β i)]
    [∀ i, DecidableEq (β i)] (x : ∀ i, β i) :
    #{i | x i = 0} + hammingNorm x = Fintype.card ι := by
  simpa using card_filter_eq_add_hammingDist x 0

open Finset in
/-- A word of weight at least `#t + 2` has two distinct nonzero coordinates outside the finset
`t`. -/
theorem exists_ne_apply_ne_zero_of_card_add_one_lt_hammingNorm {β : ι → Type*} [Fintype ι]
    [∀ i, Zero (β i)] [∀ i, DecidableEq (β i)] {x : ∀ i, β i} {t : Finset ι}
    (h : #t + 1 < hammingNorm x) : ∃ p ∉ t, ∃ q ∉ t, p ≠ q ∧ x p ≠ 0 ∧ x q ≠ 0 := by
  obtain ⟨p, hp, q, hq, hpt, hqt, hpq⟩ := exists_mem_notMem_ne_of_card_add_one_lt_card h
  exact ⟨p, hpt, q, hqt, hpq, (mem_filter.mp hp).2, (mem_filter.mp hq).2⟩

open Finset in
/-- A word with at least `#t + 2` zero coordinates has two distinct zero coordinates outside the
finset `t`. -/
theorem exists_ne_apply_eq_zero_of_card_add_one_add_hammingNorm_lt_card {β : ι → Type*}
    [Fintype ι] [∀ i, Zero (β i)] [∀ i, DecidableEq (β i)] {x : ∀ i, β i} {t : Finset ι}
    (h : #t + 1 + hammingNorm x < Fintype.card ι) :
    ∃ p ∉ t, ∃ q ∉ t, p ≠ q ∧ x p = 0 ∧ x q = 0 := by
  have hcard := card_filter_eq_zero_add_hammingNorm x
  obtain ⟨p, hp, q, hq, hpt, hqt, hpq⟩ := exists_mem_notMem_ne_of_card_add_one_lt_card
    (s := t) (t := ({i | x i = 0} : Finset ι)) (by omega)
  exact ⟨p, hpt, q, hqt, hpq, (mem_filter.mp hp).2, (mem_filter.mp hq).2⟩

/-- The support of a word, as a subtype, has as many elements as the Hamming weight of the
word. -/
theorem natCard_subtype_apply_ne_zero {β : ι → Type*} [Fintype ι] [∀ i, Zero (β i)]
    [∀ i, DecidableEq (β i)] (x : ∀ i, β i) : Nat.card {i // x i ≠ 0} = hammingNorm x := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hammingNorm]

/-- The complement of the support of a word, as a subtype, has `card ι - wt x` elements. -/
theorem natCard_subtype_apply_eq_zero {β : ι → Type*} [Fintype ι] [∀ i, Zero (β i)]
    [∀ i, DecidableEq (β i)] (x : ∀ i, β i) :
    Nat.card {i // x i = 0} = Fintype.card ι - hammingNorm x := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_eq_zero_add_hammingNorm x,
    Nat.add_sub_cancel]

open Finset in
/-- A product with factor `a` where two words agree and `b` where they differ depends only
on the length and their Hamming distance. Only the zero-word specialization below is a simp
rule, so that products testing for zero simplify directly to Hamming weights. -/
theorem prod_ite_eq_pow_mul_pow_hammingDist {M : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (β i)] [CommMonoid M] (x y : ∀ i, β i) (a b : M) :
    ∏ i, (if x i = y i then a else b) =
      a ^ (Fintype.card ι - hammingDist x y) * b ^ hammingDist x y := by
  have h := card_filter_eq_add_hammingDist x y
  -- The second filter in `prod_ite` counts disagreements by definition.
  have hne : #{i | ¬ x i = y i} = hammingDist x y := rfl
  simp only [prod_ite, prod_const, Nat.eq_sub_of_add_eq h, hne]

/-- A product over the coordinates which takes the value `a` at the zero coordinates of a word
and `b` elsewhere is `a ^ (n - wt x) * b ^ (wt x)`, where `n` is the length and `wt` is the
Hamming weight. -/
@[simp] theorem prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm {M : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, Zero (β i)] [∀ i, DecidableEq (β i)] [CommMonoid M] (x : ∀ i, β i) (a b : M) :
    ∏ i, (if x i = 0 then a else b) = a ^ (Fintype.card ι - hammingNorm x) * b ^ hammingNorm x := by
  simpa only [Pi.zero_apply, hammingDist_zero_right] using
    prod_ite_eq_pow_mul_pow_hammingDist x 0 a b

/-! ### Binary words, exponential moments and greedy codes -/

section Codes

open Finset

/-- The Hamming weight of a Boolean word is the number of its coordinates equal to `true`. -/
theorem hammingNorm_eq_card_filter [Fintype ι] (ω : ι → Bool) :
    hammingNorm ω = #{i | ω i = true} := by
  simp only [hammingNorm, Bool.zero_eq_false, Bool.ne_false_iff]

/-- A Boolean cube of dimension `k` has `2 ^ (k - 1)` vertices of even weight.
In dimension zero this counts the unique vertex, since subtraction in `ℕ` truncates at zero. -/
@[simp↓] -- Count the vertices before simplifying the weight predicate or rewriting `Nat.card`.
theorem natCard_even_hammingNorm [Fintype ι] :
    Nat.card {ω : ι → Bool // Even (hammingNorm ω)} = 2 ^ (Fintype.card ι - 1) := by
  simp_rw [hammingNorm_eq_card_filter, ← Set.ncard_coe_finset, coe_filter_univ]
  rw [Nat.card_congr (equivSetOfEqTrue fun S : Set ι ↦ Even S.ncard),
    Fintype.card_eq_nat_card, ← card_even_card_finset]
  refine (Nat.card_congr (Fintype.finsetEquivSet.subtypeEquiv fun s ↦ ?_)).symm
  rw [Fintype.finsetEquivSet_apply, Set.ncard_coe_finset]

/-- The exponential moment of the Hamming distance to a fixed word over a finite alphabet `A`:
`∑ y, x ^ hammingDist y c = (1 + (|A| - 1) x) ^ n` over the words `y : ι → A`, with `n = card ι`.
For binary words the factor `|A| - 1` is `1`. -/
theorem sum_pow_hammingDist_eq {ι A R : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] [CommSemiring R] (c : ι → A) (x : R) :
    ∑ y : ι → A, x ^ hammingDist y c =
      (1 + ((Fintype.card A - 1 : ℕ) : R) * x) ^ Fintype.card ι := by
  have h (y : ι → A) : x ^ hammingDist y c = ∏ i, if y i = c i then 1 else x := by
    rw [prod_ite_eq_pow_mul_pow_hammingDist, one_pow, one_mul]
  have hb (i : ι) :
      ∑ b : A, (if b = c i then 1 else x) = 1 + ((Fintype.card A - 1 : ℕ) : R) * x := by
    simp [sum_ite, filter_eq', filter_ne', card_erase_of_mem, nsmul_eq_mul]
  calc ∑ y : ι → A, x ^ hammingDist y c
      = ∏ i, ∑ b : A, (if b = c i then 1 else x) := by
        simp only [h]
        exact (Fintype.prod_sum fun i (b : A) ↦ if b = c i then 1 else x).symm
    _ = _ := by simp only [hb, prod_const, card_univ]

/-- A greedy code: for every radius `D` and word `a`, some finite code containing `a` has distinct
words at distance more than `D` and meets the closed ball of radius `D` about every word. -/
theorem exists_finset_pairwise_lt_hammingDist_forall_exists {ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, Finite (β i)] [∀ i, DecidableEq (β i)] (D : ℕ) (a : ∀ i, β i) :
    ∃ C : Finset (∀ i, β i), a ∈ C ∧
      (C : Set (∀ i, β i)).Pairwise (fun x y ↦ D < hammingDist x y) ∧
      ∀ y, ∃ x ∈ C, hammingDist y x ≤ D := by
  classical
  -- A maximal `D`-separated set through `a` is a `D`-cover of the whole space.
  let R : SetRel (∀ i, β i) (∀ i, β i) := {p | hammingDist p.1 p.2 ≤ D}
  have : R.IsRefl := ⟨fun x ↦ by simp [R]⟩
  have : R.IsSymm := ⟨fun x y h ↦ by simpa [R, hammingDist_comm] using h⟩
  obtain ⟨N, haN, hN⟩ := Finite.exists_le_maximal
    (p := fun N : Set (∀ i, β i) ↦ N ⊆ Set.univ ∧ R.IsSeparated N) (a := {a})
    ⟨Set.subset_univ _, .singleton⟩
  have hcover := SetRel.IsCover.of_maximal_isSeparated hN
  refine ⟨N.toFinite.toFinset, by simpa using haN rfl, ?_, fun y ↦ ?_⟩
  · simpa [SetRel.IsSeparated, R] using hN.1.2
  · obtain ⟨x, hx, hxy⟩ := hcover (Set.mem_univ y)
    exact ⟨x, by simpa using hx, hxy⟩

/-- The sum of the distances over the ordered pairs of words of a code `C`, plus the number of
pairs that agree in each coordinate, summed over the coordinates, is `n |C|²`. The pairs that agree
in the coordinate `i` number `∑_{a ∈ A i} m_{i,a}²`, where `m_{i,a}` is the number of words with
letter `a` at `i`, for any finite sets `A i` that contain the letters of `C` at `i`. -/
theorem _root_.Finset.sum_sum_hammingDist_add_sum_sum_sq {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (β i)] (C : Finset (∀ i, β i)) {A : ∀ i, Finset (β i)}
    (hA : ∀ x ∈ C, ∀ i, x i ∈ A i) :
    ∑ x ∈ C, ∑ y ∈ C, hammingDist x y + ∑ i, ∑ a ∈ A i, #{x ∈ C | x i = a} ^ 2 =
      Fintype.card ι * #C ^ 2 := by
  have hpair (x y : ∀ i, β i) :
      hammingDist x y + ∑ i, (if x i = y i then 1 else 0) = Fintype.card ι := by
    rw [sum_boole, Nat.cast_id, add_comm]
    exact card_filter_eq_add_hammingDist x y
  have hswap : ∑ i, ∑ x ∈ C, ∑ y ∈ C, (if x i = y i then 1 else 0) =
      ∑ x ∈ C, ∑ y ∈ C, ∑ i, (if x i = y i then 1 else 0 : ℕ) :=
    sum_comm_cycle.symm
  have hfib (i : ι) : ∑ x ∈ C, ∑ y ∈ C, (if x i = y i then 1 else 0) =
      ∑ a ∈ A i, #{x ∈ C | x i = a} ^ 2 :=
    sum_sum_ite_eq_sum_card_filter_sq C (fun x ↦ x i) fun x hx ↦ hA x hx i
  simp_rw [← hfib]
  rw [hswap, ← sum_add_distrib]
  simp_rw [← sum_add_distrib, hpair, sum_const, smul_eq_mul]
  ring

end Codes

/-! ### Changing one coordinate -/

section Update

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (β i)]

/-- Changing coordinate `i` of `y` to `b` replaces the contribution of `i` to the Hamming distance
from `x`, `1` if `x i ≠ y i`, by `1` if `x i ≠ b`. -/
theorem hammingDist_update_right_add (x y : ∀ i, β i) (i : ι) (b : β i) :
    hammingDist x (Function.update y i b) + (if x i = y i then 0 else 1) =
      hammingDist x y + (if x i = b then 0 else 1) := by
  have h : (fun j ↦ if x j ≠ Function.update y i b j then 1 else 0 : ι → ℕ) =
      Function.update (fun j ↦ if x j ≠ y j then 1 else 0) i (if x i ≠ b then 1 else 0) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  simp only [hammingDist, Finset.card_filter]
  rw [h, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ite_not]
  omega

/-- Updating one coordinate increases the Hamming distance exactly when an agreeing coordinate
is changed to a different letter. -/
theorem hammingDist_update_right_eq_add_one_iff (x y : ∀ i, β i) (i : ι) (b : β i) :
    hammingDist x (Function.update y i b) = hammingDist x y + 1 ↔
      x i = y i ∧ x i ≠ b := by
  have h := hammingDist_update_right_add x y i b
  by_cases hy : x i = y i <;> by_cases hb : x i = b <;> simp_all
  omega

/-- A genuine coordinate change decreases the Hamming distance exactly when it copies the
corresponding letter of the reference word. -/
theorem hammingDist_update_right_eq_sub_one_iff (x y : ∀ i, β i) (i : ι) (b : β i)
    (hb : b ≠ y i) :
    hammingDist x (Function.update y i b) = hammingDist x y - 1 ↔ x i = b := by
  have h := hammingDist_update_right_add x y i b
  by_cases hy : x i = y i
  · have hx : x i ≠ b := by simpa [hy] using hb.symm
    simp only [ite_eq_left hy, ite_eq_right hx, add_zero] at h
    exact iff_of_false (by omega) hx
  · have hp : 0 < hammingDist x y := hammingDist_pos.2 fun he ↦ hy (congrFun he i)
    simp only [ite_eq_right hy] at h
    by_cases hx : x i = b
    · simp only [ite_eq_left hx, add_zero] at h
      exact iff_of_true (by omega) hx
    · simp only [ite_eq_right hx] at h
      exact iff_of_false (by omega) hx

/-- Changing one coordinate of a word moves it by Hamming distance at most `1`. -/
theorem hammingDist_update_le_one (x : ∀ i, β i) (i : ι) (b : β i) :
    hammingDist x (Function.update x i b) ≤ 1 := by
  have h := hammingDist_update_right_add x x i b
  simp only [hammingDist_self, ↓reduceIte, add_zero, zero_add] at h
  split_ifs at h <;> omega

/-- Replacing one coordinate by a different value moves a word by Hamming distance exactly `1`. -/
@[simp]
theorem hammingDist_update_eq_one (x : ∀ i, β i) (i : ι) {b : β i} (h : x i ≠ b) :
    hammingDist x (Function.update x i b) = 1 := by
  simpa [h] using hammingDist_update_right_add x x i b

/-- Copying into `x` a coordinate at which `x` and `y` differ lowers their Hamming distance by
exactly one. -/
theorem hammingDist_update_add_one {x y : ∀ i, β i} {i : ι} (h : x i ≠ y i) :
    hammingDist (Function.update x i (y i)) y + 1 = hammingDist x y := by
  simpa [h, Ne.symm h, hammingDist_comm] using hammingDist_update_right_add y x i (y i)

omit [DecidableEq ι] in
/-- Two words over a subsingleton index type, such as data sets of one record, are at Hamming
distance at most `1`. -/
theorem hammingDist_le_one_of_subsingleton [Subsingleton ι] (x y : ∀ i, β i) :
    hammingDist x y ≤ 1 :=
  hammingDist_le_card_fintype.trans (Fintype.card_le_one_iff_subsingleton.2 ‹_›)

omit [DecidableEq ι] in
/-- Two words at Hamming distance at most `k + 1` are joined through a word at distance at most
`1` from the first and at most `k` from the second. -/
theorem exists_hammingDist_le_one_and_hammingDist_le {x y : ∀ i, β i} {k : ℕ}
    (h : hammingDist x y ≤ k + 1) : ∃ z, hammingDist x z ≤ 1 ∧ hammingDist z y ≤ k := by
  classical
  by_cases hxy : x = y
  · exact ⟨x, by simp, by simp [hxy]⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    have := hammingDist_update_add_one hi
    exact ⟨Function.update x i (y i), hammingDist_update_le_one x i (y i), by omega⟩

omit [DecidableEq ι] in
/-- Two words at Hamming distance at most `s + t` are joined through a word at distance at most
`s` from the first and at most `t` from the second. -/
theorem exists_hammingDist_le_of_le_add {x y : ∀ i, β i} {s t : ℕ}
    (h : hammingDist x y ≤ s + t) :
    ∃ z, hammingDist x z ≤ s ∧ hammingDist z y ≤ t := by
  induction s generalizing x with
  | zero =>
    refine ⟨x, by simp, by simpa using h⟩
  | succ s ih =>
    obtain ⟨z, hxz, hzy⟩ :=
      exists_hammingDist_le_one_and_hammingDist_le (x := x) (y := y) (k := s + t) (by omega)
    obtain ⟨w, hzw, hwy⟩ := ih hzy
    refine ⟨w, ?_, hwy⟩
    calc hammingDist x w ≤ hammingDist x z + hammingDist z w := hammingDist_triangle x z w
      _ ≤ 1 + s := add_le_add hxz hzw
      _ = s + 1 := by omega

omit [DecidableEq ι] in
/-- Two words at Hamming distance at most `2 * t` have a common word within distance `t` of
both. -/
theorem exists_hammingDist_le_of_le_two_mul {x y : ∀ i, β i} {t : ℕ}
    (h : hammingDist x y ≤ 2 * t) :
    ∃ z, hammingDist x z ≤ t ∧ hammingDist y z ≤ t := by
  obtain ⟨z, hxz, hzy⟩ :=
    exists_hammingDist_le_of_le_add (s := t) (t := t) (by simpa [two_mul] using h)
  exact ⟨z, hxz, by simpa [hammingDist_comm] using hzy⟩

omit [DecidableEq ι] in
/-- Two words have Hamming distance `1` exactly when they differ at a unique coordinate. -/
theorem hammingDist_eq_one_iff_existsUnique {x y : ∀ i, β i} :
    hammingDist x y = 1 ↔ ∃! i, x i ≠ y i := by
  simp only [hammingDist, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter_univ]

/-- Two words are at Hamming distance `1` exactly when they differ at a single coordinate `i`, so
that the second is the first with coordinate `i` changed. -/
theorem hammingDist_eq_one_iff {x y : ∀ i, β i} :
    hammingDist x y = 1 ↔ ∃ i, x i ≠ y i ∧ y = Function.update x i (y i) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hy⟩ ↦ hy ▸ hammingDist_update_eq_one x i hi⟩
  obtain ⟨i, hi, huniq⟩ := hammingDist_eq_one_iff_existsUnique.1 h
  refine ⟨i, hi, funext fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [Function.update_of_ne hj]
    exact (not_not.1 fun hne ↦ hj (huniq j hne)).symm

/-- A word has Hamming weight `1` exactly when it is `Pi.single i a` for a coordinate `i` and a
nonzero letter `a`. -/
theorem hammingNorm_eq_one_iff_exists_eq_single [∀ i, Zero (β i)] {x : ∀ i, β i} :
    hammingNorm x = 1 ↔ ∃ i, ∃ a : β i, a ≠ 0 ∧ x = Pi.single i a := by
  -- `Pi.single i a` is `Function.update 0 i a` by definition. Mathlib has no lemma for this.
  have hs (i : ι) (a : β i) : Pi.single i a = Function.update (0 : ∀ i, β i) i a := rfl
  rw [← hammingDist_zero_left, hammingDist_eq_one_iff]
  exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, x i, hi.symm, by rw [hs]; exact hx⟩,
    fun ⟨i, a, ha, hx⟩ ↦ ⟨i, by simp [hx, ha.symm], by rw [hx, Pi.single_eq_same, hs]⟩⟩

omit [DecidableEq ι] in
/-- Two words that agree off one coordinate are at Hamming distance at most `1`. -/
theorem hammingDist_le_one_of_forall_ne_eq {x y : ∀ i, β i} {i : ι}
    (h : ∀ j, j ≠ i → x j = y j) : hammingDist x y ≤ 1 := by
  refine Finset.card_le_one.2 fun j hj k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
  exact (not_imp_comm.1 (h j) hj).trans (not_imp_comm.1 (h k) hk).symm

/-- Changing the same coordinate of two words, to the values `b` and `b'`, increases their Hamming
distance by at most `1`, and not at all when `b = b'`. -/
theorem hammingDist_update_update_le (x y : ∀ i, β i) (i : ι) (b b' : β i) :
    hammingDist (Function.update x i b) (Function.update y i b') ≤
      hammingDist x y + if b = b' then 0 else 1 := by
  have hxy : hammingDist (Function.update x i b) (Function.update y i b) ≤ hammingDist x y := by
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases eq_or_ne j i with rfl | hji
    · simp at hj
    · simpa [Function.update_of_ne hji] using hj
  have hyy : hammingDist (Function.update y i b) (Function.update y i b') ≤
      if b = b' then 0 else 1 := by
    split_ifs with hb
    · simp [hb]
    · simpa [Function.update_idem] using hammingDist_update_le_one (Function.update y i b) i b'
  exact (hammingDist_triangle _ (Function.update y i b) _).trans (add_le_add hxy hyy)

end Update

end TauCeti

namespace Hamming

open TauCeti

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- Distinct words of Hamming space are at distance at least `1`. -/
theorem one_le_dist_of_ne {a b : Hamming β} (h : a ≠ b) : 1 ≤ dist a b := by
  rw [dist_eq_hammingDist]
  exact_mod_cast hammingDist_pos.2 (ofHamming.injective.ne h)

/-- Hamming space has diameter at most the number of coordinates. -/
theorem diam_univ_le_card : Metric.diam (Set.univ : Set (Hamming β)) ≤ Fintype.card ι :=
  Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg _) fun a _ b _ ↦ by
    rw [dist_eq_hammingDist]
    exact_mod_cast hammingDist_le_card_fintype

/-- In Hamming space, two words that are neither equal nor at distance `1` have a third word
between them, distinct from both. -/
theorem exists_dist_add_dist_eq_of_dist_ne_one {a b : Hamming β} (hab : a ≠ b)
    (hd : dist a b ≠ 1) : ∃ z, z ≠ a ∧ z ≠ b ∧ dist a z + dist z b = dist a b := by
  simp only [dist_eq_hammingDist] at hd ⊢
  have hd1 : 1 ≤ hammingDist (ofHamming a) (ofHamming b) :=
    hammingDist_pos.2 (ofHamming.injective.ne hab)
  have hd2 : hammingDist (ofHamming a) (ofHamming b) ≠ 1 := by exact_mod_cast hd
  obtain ⟨z, hz1, hz2⟩ := exists_hammingDist_le_one_and_hammingDist_le
    (x := ofHamming a) (y := ofHamming b)
    (k := hammingDist (ofHamming a) (ofHamming b) - 1) (by omega)
  have htri := hammingDist_triangle (ofHamming a) z (ofHamming b)
  refine ⟨toHamming z, fun hza ↦ ?_, fun hzb ↦ ?_, ?_⟩
  · rw [← hza] at hz2
    simp only [ofHamming_toHamming] at hz2
    omega
  · rw [← hzb] at hd1 hd2
    simp only [ofHamming_toHamming] at hd1 hd2
    omega
  · simp only [ofHamming_toHamming]
    exact_mod_cast (by omega : hammingDist (ofHamming a) z + hammingDist z (ofHamming b) =
      hammingDist (ofHamming a) (ofHamming b))

end Hamming

namespace Equiv

variable {α ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

/-- Permuting the coordinates along `σ` and the letters at each coordinate along bijections `τ k`
preserves the Hamming distance. -/
@[simp]
theorem hammingDist_piCongr {W : κ → Type*} {Z : ι → Type*} [∀ k, DecidableEq (W k)]
    [∀ i, DecidableEq (Z i)] (σ : κ ≃ ι) (τ : ∀ k, W k ≃ Z (σ k)) (x y : ∀ k, W k) :
    hammingDist (σ.piCongr τ x) (σ.piCongr τ y) = hammingDist x y := by
  simp only [hammingDist]
  refine (Finset.card_equiv σ fun k ↦ ?_).symm
  simp [Equiv.piCongr_apply_apply]

/-- Relabelling coordinates along an equivalence preserves the Hamming distance. -/
theorem hammingDist_comp (e : κ ≃ ι) (x y : ι → α) :
    hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  simp only [hammingDist, Function.comp_apply]
  exact Finset.card_equiv e (by simp)

/-- Relabelling coordinates along an equivalence preserves the Hamming weight. -/
theorem hammingNorm_comp [Zero α] (e : κ ≃ ι) (x : ι → α) :
    hammingNorm (x ∘ e) = hammingNorm x := by
  simp only [hammingNorm, Function.comp_apply]
  exact Finset.card_equiv e (by simp)

section Relabelling

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Relabelling a word along an equivalence of finite coordinate types preserves its Hamming
weight, when the relabelling is expressed as a linear map between function spaces. -/
@[simp]
theorem hammingNorm_funLeft [DecidableEq M] (e : κ ≃ ι) (x : ι → M) :
    hammingNorm (LinearMap.funLeft R M e x) = hammingNorm x :=
  Equiv.hammingNorm_comp e x

/-- Relabelling two words along an equivalence of finite coordinate types preserves their Hamming
distance, when the relabelling is expressed as a linear map between function spaces. -/
@[simp]
theorem hammingDist_funLeft [DecidableEq M] (e : κ ≃ ι) (x y : ι → M) :
    hammingDist (LinearMap.funLeft R M e x) (LinearMap.funLeft R M e y) = hammingDist x y :=
  Equiv.hammingDist_comp e x y

end Relabelling

end Equiv
