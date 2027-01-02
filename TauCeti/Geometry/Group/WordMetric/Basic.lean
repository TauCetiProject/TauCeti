/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.List
import TauCeti.Algebra.Group.Pointwise.Set.Pow
import TauCeti.Algebra.Group.Semiconj

/-!
# Comparing word lengths

A bound on the lengths of the images of the generators controls a homomorphism on the
whole group, both for a target with a word length and for a seminormed target; the second gives
lower bounds for word lengths, for instance from homomorphisms to `ℝ`. For a finite source family we
take the supremum of those lengths. It is zero for an empty family and the maximum otherwise.
Applying this in both directions to the identity compares two finite generating families
(Drutu and Kapovich, *Geometric Group Theory*, Exercise 7.83).

The ball of radius `n` is the `n`-th power of the unit ball. Thus two families induce the same
word length exactly when they have the same unit ball, consisting of the generators, their
inverses and the identity.

We use Mathlib's signed words throughout. In particular a generator may be the identity,
and a finite family may be empty. Successive word prefixes differ by at most one in the
word metric, word lengths depend only on the set of generators and are preserved by group
isomorphisms, and finite-index subgroups admit a uniform bound on the distance of group
elements to the subgroup; conversely such a bound for a finite family gives finite index. The
elements `g` with `|g| + |g⁻¹h| = |h|` are the products of the prefixes of the geodesic words for
`h`. The word length of `g ^ n` is subadditive in `n`, so by Fekete's lemma it grows at a linear
rate, the stable length of `g`. If a conjugate of `a` is the power `a ^ m`, then the elements
`a ^ m ^ k` have length at most linear in `k`. In a commutative group the product of a word over a
finite family is a product of powers of the generators, with exponents bounded by the length of the
word.
-/

public section

open scoped Pointwise
open Filter Topology

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Group.Generators G ι)

/-- A generator has length at most one, since the identity is allowed as a generator. -/
@[to_additive wordLength_val_le_one /-- An additive generator has length at most one. -/]
theorem wordLength_val_le_one (i : ι) : P.wordLength (P.val i) ≤ 1 := by
  simpa [wordProd_singleton] using P.wordLength_wordProd_le [(i, true)]

/-- For the family of all elements of a group, all word lengths are at most one. -/
@[to_additive wordLength_ofSet_univ_le_one /-- For the family of all elements of an additive group,
all word lengths are at most one. -/]
theorem wordLength_ofSet_univ_le_one (g : G) :
    (ofSet (Subgroup.closure_univ (G := G))).wordLength g ≤ 1 := by
  simpa only [ofSet_val] using
    (ofSet Subgroup.closure_univ).wordLength_val_le_one ⟨g, Set.mem_univ g⟩

/-- Distances between successive prefix products of any word are at most one. -/
@[to_additive /-- Distances between successive prefix sums of any word are at most one. -/]
theorem wordLength_inv_wordProd_take_mul_wordProd_take_succ
    (l : List (ι × Bool)) (k : ℕ) :
    P.wordLength ((P.wordProd (l.take k))⁻¹ * P.wordProd (l.take (k + 1))) ≤ 1 := by
  rw [List.take_add_one]
  by_cases hk : k < l.length
  · simp only [List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
      inv_mul_cancel_left]
    exact P.wordLength_wordProd_le [l[k]]
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hk)]

/-- An element `g` lies on a geodesic from `1` to `h`, that is `|g| + |g⁻¹h| = |h|`, exactly when it
is the product of a prefix of a geodesic word for `h`. -/
@[to_additive /-- An element `g` lies on a geodesic from `0` to `h`, that is `|g| + |-g + h| = |h|`,
exactly when it is the sum of a prefix of a geodesic word for `h`. -/]
theorem wordLength_add_wordLength_inv_mul_eq_iff {g h : G} :
    P.wordLength g + P.wordLength (g⁻¹ * h) = P.wordLength h ↔
      ∃ l, P.IsGeodesic l ∧ P.wordProd l = h ∧ ∃ k, P.wordProd (l.take k) = g := by
  constructor
  · intro hgh
    obtain ⟨u, hu, rfl⟩ := P.exists_isGeodesic g
    obtain ⟨v, hv, hvh⟩ := P.exists_isGeodesic ((P.wordProd u)⁻¹ * h)
    have hw : P.wordProd (u ++ v) = h := by rw [wordProd_append, hvh, mul_inv_cancel_left]
    refine ⟨u ++ v, ?_, hw, u.length, by rw [List.take_left]⟩
    rw [IsGeodesic, hw, ← hgh, ← hvh, hu.eq, hv.eq, List.length_append]
  · rintro ⟨l, hl, rfl, k, rfl⟩
    refine le_antisymm ?_ ((congrArg P.wordLength (mul_inv_cancel_left _ _).symm).trans_le
      (P.wordLength_mul_le _ _))
    have hd : (P.wordProd (l.take k))⁻¹ * P.wordProd l = P.wordProd (l.drop k) := by
      rw [inv_mul_eq_iff_eq_mul, ← wordProd_append, List.take_append_drop]
    rw [hd, hl.eq]
    refine (add_le_add (P.wordLength_wordProd_le _) (P.wordLength_wordProd_le _)).trans_eq ?_
    rw [← List.length_append, List.take_append_drop]

/-- For a finite-index subgroup every element lies within a uniformly bounded word distance
of the subgroup. The bound uses representatives of the left cosets of the inverses. -/
@[to_additive /-- For a finite-index additive subgroup every element lies within a uniformly bounded
word distance of the subgroup. The bound uses representatives of the left cosets of the
negatives. -/]
theorem exists_wordLength_le_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] (g : G) :
    ∃ h ∈ H, P.wordLength (g⁻¹ * h) ≤ ⨆ q : G ⧸ H, P.wordLength q.out := by
  obtain ⟨h, he⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  exact ⟨h, h.property, by
    rw [← he]
    exact Finite.le_ciSup (fun q : G ⧸ H ↦ P.wordLength q.out) (QuotientGroup.mk g⁻¹)⟩

-- List.apply_prod_le_sum_map has no to_additive translation.
/-- A sum of elements of length at most `M` has length at most `M` times the number of summands. -/
theorem _root_.AddGroup.Generators.wordLength_sum_le {A ι : Type*} [AddGroup A]
    (P : AddGroup.Generators A ι) {M : ℕ} {l : List A} (hl : ∀ x ∈ l, P.wordLength x ≤ M) :
    P.wordLength l.sum ≤ M * l.length := by
  refine (List.le_sum_of_subadditive P.wordLength (by simp) P.wordLength_add_le l).trans ?_
  exact (List.sum_le_length_nsmul _ M (by simpa using hl)).trans_eq (by simp [mul_comm])

/-- A product of elements of length at most `M` has length at most `M` times the
number of factors. -/
@[to_additive existing]
theorem wordLength_prod_le {M : ℕ} {l : List G} (hl : ∀ x ∈ l, P.wordLength x ≤ M) :
    P.wordLength l.prod ≤ M * l.length := by
  refine (List.apply_prod_le_sum_map l P.wordLength (by simp) P.wordLength_mul_le).trans ?_
  exact (List.sum_le_length_nsmul _ M (by simpa using hl)).trans_eq (by simp [mul_comm])

/-- The `n`-th power of an element has length at most `n` times that of the element. -/
@[to_additive /-- The multiple `n • g` has length at most `n` times that of `g`. -/]
theorem wordLength_pow_le (g : G) (n : ℕ) : P.wordLength (g ^ n) ≤ n * P.wordLength g := by
  simpa [mul_comm] using P.wordLength_prod_le (l := List.replicate n g) (M := P.wordLength g)
    (fun x hx ↦ (List.eq_of_mem_replicate hx ▸ le_rfl))

/-- The `n`-th power of an element, for an integer `n`, has length at most `|n|` times that of the
element. -/
@[to_additive /-- The multiple `n • g`, for an integer `n`, has length at most `|n|` times that of
`g`. -/]
theorem wordLength_zpow_le (g : G) (n : ℤ) :
    P.wordLength (g ^ n) ≤ n.natAbs * P.wordLength g := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using P.wordLength_pow_le g m

/-- The word lengths of the powers of an element `g`, divided by the exponent, converge. The limit
is the *stable length* of `g`. -/
@[to_additive exists_tendsto_wordLength_nsmul_div /-- The word lengths of the multiples of an
element `g`, divided by the multiplier, converge. The limit is the *stable length* of `g`. -/]
theorem exists_tendsto_wordLength_pow_div (g : G) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (P.wordLength (g ^ n) : ℝ) / n) atTop (𝓝 L) := by
  have hsub : Subadditive fun n : ℕ ↦ (P.wordLength (g ^ n) : ℝ) := fun m n ↦ by
    simpa only [pow_add, Nat.cast_add] using
      Nat.cast_le (α := ℝ).2 (P.wordLength_mul_le (g ^ m) (g ^ n))
  exact ⟨_, hsub.tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩⟩

/-- If a homomorphism `f` to a seminormed group maps each generator of `P` to an element of norm at
most `M`, then `‖f g‖ ≤ M * P.wordLength g` for every `g`. -/
@[to_additive norm_map_le_mul_wordLength
/-- If a homomorphism `f` to a seminormed additive group maps each generator of `P`
to an element of norm at most `M`, then `‖f g‖ ≤ M * P.wordLength g` for every `g`. -/]
theorem norm_map_le_mul_wordLength {E : Type*} [SeminormedGroup E] (f : G →* E) {M : ℝ}
    (hf : ∀ i, ‖f (P.val i)‖ ≤ M) (g : G) : ‖f g‖ ≤ M * P.wordLength g := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
  rw [hl.eq]
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    have hs : ‖f (cond b (P.val i) (P.val i)⁻¹)‖ ≤ M := by cases b <;> simpa using hf i
    rw [wordProd_cons, map_mul, List.length_cons, Nat.cast_succ, mul_add_one, add_comm]
    exact norm_mul_le_of_le' hs ih

/-- Over a finite generating family, a homomorphism to a seminormed group is bounded by a constant
multiple of the word length. -/
@[to_additive exists_norm_map_le_mul_wordLength
/-- Over a finite generating family, a homomorphism to a seminormed additive group, for example to
`ℝ`, is bounded by a constant multiple of the word length. -/]
theorem exists_norm_map_le_mul_wordLength [Finite ι] {E : Type*} [SeminormedGroup E] (f : G →* E) :
    ∃ M : ℝ, 0 < M ∧ ∀ g : G, ‖f g‖ ≤ M * P.wordLength g := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i ↦ ‖f (P.val i)‖).bddAbove
  exact ⟨max M 1, by positivity, P.norm_map_le_mul_wordLength f fun i ↦
    (hM (Set.mem_range_self i)).trans (le_max_left _ _)⟩

/-- If `f` maps each generator of `P` to an element of `Q`-length at most `M`, then
`Q.wordLength (f g) ≤ M * P.wordLength g` for every `g`, even for infinite generating families. -/
@[to_additive wordLength_map_le_mul
/-- If `f` maps each additive generator of `P` to an element of `Q`-length at most `M`, then
`Q.wordLength (f g) ≤ M * P.wordLength g` for every `g`, even for infinite generating families. -/]
theorem wordLength_map_le_mul (Q : Group.Generators H κ) (f : G →* H) {M : ℕ}
    (hf : ∀ i, Q.wordLength (f (P.val i)) ≤ M) (g : G) :
    Q.wordLength (f g) ≤ M * P.wordLength g := by
  let := Q.normedGroup
  have hnorm (h : H) : ‖h‖ = Q.wordLength h := rfl -- the norm is that of `Q.groupNorm`
  have := P.norm_map_le_mul_wordLength f (M := M) (by simpa only [hnorm, Nat.cast_le] using hf) g
  exact_mod_cast hnorm (f g) ▸ this

/-- If every element of `P` belongs to `Q`, then `Q`-lengths are at most `P`-lengths. -/
@[to_additive /-- If every element of `P` belongs to `Q`, then `Q`-lengths are at most
`P`-lengths. -/]
theorem wordLength_le_of_range_subset (Q : Group.Generators G κ)
    (h : Set.range P.val ⊆ Set.range Q.val) (g : G) : Q.wordLength g ≤ P.wordLength g := by
  simpa using P.wordLength_map_le_mul Q (MonoidHom.id G) (M := 1) (fun i ↦ by
    obtain ⟨j, hj⟩ := h (Set.mem_range_self i)
    simpa [← hj] using Q.wordLength_val_le_one j) g

/-- The word length depends only on the set of generators, not on its indexing. -/
@[to_additive /-- The additive word length depends only on the set of generators, not on its
indexing. -/]
theorem wordLength_eq_of_range_eq (Q : Group.Generators G κ)
    (h : Set.range P.val = Set.range Q.val) (g : G) : P.wordLength g = Q.wordLength g :=
  (Q.wordLength_le_of_range_subset P h.ge g).antisymm (P.wordLength_le_of_range_subset Q h.le g)

/-- The ball of radius `m + n` is contained in the set of products of an element of the ball of
radius `m` with an element of the ball of radius `n`. -/
@[to_additive /-- The ball of radius `m + n` is contained in the set of sums of an element of the
ball of radius `m` with an element of the ball of radius `n`. -/]
theorem setOf_wordLength_le_add_subset_image2_mul (m n : ℕ) :
    {g : G | P.wordLength g ≤ m + n} ⊆
      Set.image2 (· * ·) {g : G | P.wordLength g ≤ m} {g : G | P.wordLength g ≤ n} := by
  intro g hg
  obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).1 hg
  refine ⟨P.wordProd (l.take m), ?_, P.wordProd (l.drop m), ?_, ?_⟩
  · exact (P.wordLength_le_iff _).2 ⟨l.take m, by simp, rfl⟩
  · exact (P.wordLength_le_iff _).2 ⟨l.drop m, by simp; omega, rfl⟩
  · simp only [← wordProd_append, List.take_append_drop]

/-- The ball of radius `n` is the `n`-th power of the set consisting of `1`, the generators and
their inverses. -/
@[to_additive /-- The ball of radius `n` is the `n`-fold sum of the set consisting of `0`, the
generators and their negatives. -/]
theorem setOf_wordLength_le_eq_pow (n : ℕ) :
    {g : G | P.wordLength g ≤ n} = insert 1 (Set.range P.val ∪ (Set.range P.val)⁻¹) ^ n := by
  refine Set.Subset.antisymm ?_ fun g hg ↦ ?_
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Set.image2_mul]
      refine (P.setOf_wordLength_le_add_subset_image2_mul n 1).trans
        (Set.image2_subset ih fun g hg ↦ ?_)
      obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).1 hg
      match l with
      | [] => simp
      | [(i, true)] => simp [wordProd_singleton]
      | [(i, false)] => simp [wordProd_singleton]
      | _ :: _ :: _ => simp at hl
  · refine (Set.le_nsmul_of_mem_pow P.wordLength_one P.wordLength_mul_le (δ := 1) ?_ n
      hg).trans_eq (by simp)
    rintro _ (rfl | ⟨i, rfl⟩ | hg)
    · simp
    · exact P.wordLength_val_le_one i
    · obtain ⟨i, hi⟩ := Set.mem_inv.1 hg
      rw [← P.wordLength_inv, ← hi]
      exact P.wordLength_val_le_one i

/-- Two families give the same word length exactly when adjoining the identity and all
inverse letters gives the same set. Indeed, this set is the unit ball and determines every
ball by taking powers. -/
@[to_additive
/-- Two additive families give the same word length exactly when adjoining zero and all
negatives gives the same set. -/]
theorem wordLength_eq_iff (Q : Group.Generators G κ) :
    P.wordLength = Q.wordLength ↔
      insert 1 (Set.range P.val ∪ (Set.range P.val)⁻¹) =
        insert 1 (Set.range Q.val ∪ (Set.range Q.val)⁻¹) := by
  constructor
  · intro h
    simpa only [h, Q.setOf_wordLength_le_eq_pow, pow_one] using
      (P.setOf_wordLength_le_eq_pow 1).symm
  · intro h
    funext g
    apply eq_of_forall_ge_iff
    intro n
    have hballs : {x | P.wordLength x ≤ n} = {x | Q.wordLength x ≤ n} := by
      rw [P.setOf_wordLength_le_eq_pow, Q.setOf_wordLength_le_eq_pow, h]
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hballs g

/-- Adding the identity to a generating family leaves all word lengths unchanged. -/
@[to_additive
/-- Adding zero to an additive generating family leaves all word lengths unchanged. -/]
theorem wordLength_eq_of_range_eq_insert_one (Q : Group.Generators G κ)
    (h : Set.range Q.val = insert 1 (Set.range P.val)) : Q.wordLength = P.wordLength := by
  rw [Q.wordLength_eq_iff, h, Set.inv_insert, inv_one]
  ext g
  simp only [Set.mem_insert_iff, Set.mem_union]
  tauto

/-- A group isomorphism preserves word lengths when the generating family is transported along
it. -/
@[to_additive (attr := simp) /-- An isomorphism of additive groups preserves word lengths when the
generating family is transported along it. -/]
theorem wordLength_map_mulEquiv (e : G ≃* H) (g : G) :
    (P.map (e : G →* H) e.surjective).wordLength (e g) = P.wordLength g := by
  apply le_antisymm
  · simpa using P.wordLength_map_le_mul (P.map (e : G →* H) e.surjective) (e : G →* H) (M := 1)
      (wordLength_val_le_one _) g
  · simpa using (P.map (e : G →* H) e.surjective).wordLength_map_le_mul P (e.symm : H →* G) (M := 1)
      (fun i ↦ by simpa using P.wordLength_val_le_one i) (e g)

/-- If `t * a * t⁻¹ = a ^ m`, then the length of `a ^ m ^ k` is at most
`2 * k * P.wordLength t + P.wordLength a`, so it grows at most linearly in `k`. -/
theorem wordLength_zpow_pow_le_of_conj_eq_zpow {a t : G} {m : ℤ} (h : t * a * t⁻¹ = a ^ m)
    (k : ℕ) : P.wordLength (a ^ m ^ k) ≤ 2 * k * P.wordLength t + P.wordLength a := by
  have ht : SemiconjBy t a (a ^ m) := h ▸ SemiconjBy.conj_mk t a
  have hconj (x : ℤ) : SemiconjBy t (a ^ x) (a ^ (m * x)) := by
    simpa only [zpow_mul] using ht.zpow_right x
  have hk : t ^ k * a * (t ^ k)⁻¹ = a ^ m ^ k := by
    have hiter := (SemiconjBy.pow_left_iterate hconj k 1).eq
    rw [mul_left_iterate_apply_one, zpow_one] at hiter
    exact mul_inv_eq_of_eq_mul hiter
  have h₁ := P.wordLength_mul_le (t ^ k * a) (t ^ k)⁻¹
  have h₂ := P.wordLength_mul_le (t ^ k) a
  have h₃ := P.wordLength_pow_le t k
  rw [wordLength_inv] at h₁
  rw [← hk]
  linarith

/-- Change of generators with the supremum of the source generator lengths as constant.
Only the source family needs to be finite. The supremum is zero for an empty family
and the maximum otherwise. -/
@[to_additive wordLength_le_iSup_mul_wordLength /-- Change of additive generators with
the supremum of the source generator lengths as constant. It is zero for an empty source
family and the maximum otherwise. -/]
theorem wordLength_le_iSup_mul_wordLength [Finite ι] (Q : Group.Generators G κ) (g : G) :
    Q.wordLength g ≤ (⨆ i, Q.wordLength (P.val i)) * P.wordLength g :=
  P.wordLength_map_le_mul Q (MonoidHom.id G)
    (Finite.le_ciSup (fun j => Q.wordLength (P.val j))) g

/-- There are only finitely many elements of bounded word length over a finite alphabet. -/
@[to_additive /-- There are only finitely many elements of bounded additive word length
over a finite alphabet. -/]
theorem finite_setOf_wordLength_le [Finite ι] (n : ℕ) :
    {g | P.wordLength g ≤ n}.Finite := by
  refine ((List.finite_length_le (ι × Bool) n).image P.wordProd).subset ?_
  intro g hg
  obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).mp hg
  exact ⟨l, hl, rfl⟩

/-- For a finite generating family, a subgroup has finite index if every element of the group lies
within a uniformly bounded word distance of it. -/
@[to_additive /-- For a finite generating family, an additive subgroup has finite index if every
element of the group lies within a uniformly bounded word distance of it. -/]
theorem finiteIndex_of_forall_exists_wordLength_le [Finite ι] {H : Subgroup G} {n : ℕ}
    (h : ∀ g : G, ∃ x ∈ H, P.wordLength (g⁻¹ * x) ≤ n) : H.FiniteIndex := by
  have : Finite (G ⧸ H) := by
    refine Set.finite_univ_iff.1 (((P.finite_setOf_wordLength_le n).image
      (QuotientGroup.mk (s := H))).subset fun q _ ↦ ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx, hn⟩ := h g⁻¹
    exact ⟨g * x, by simpa using hn, QuotientGroup.mk_mul_of_mem g hx⟩
  exact Subgroup.finiteIndex_of_finite_quotient

section CommGroup

variable {A : Type*} [CommGroup A] (Q : Group.Generators A ι)

/-- In a commutative group, the product of a word of length `m` over a finite family is a product
of powers of the generators with exponents of absolute value at most `m`. -/
@[to_additive /-- In a commutative additive group, the sum of a word of length `m` over a finite
family is a combination of the generators with integer coefficients of absolute value at most
`m`. -/]
theorem exists_prod_zpow_eq_wordProd [Fintype ι] (l : List (ι × Bool)) :
    ∃ c : ι → ℤ, (∀ i, |c i| ≤ l.length) ∧ ∏ i, Q.val i ^ c i = Q.wordProd l := by
  classical
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨c, hc, hl⟩ := ih
    obtain ⟨i, b⟩ := x
    refine ⟨fun j ↦ Pi.single (M := fun _ ↦ ℤ) i (cond b 1 (-1)) j + c j, fun j ↦ ?_, ?_⟩
    · have hsingle : |Pi.single (M := fun _ ↦ ℤ) i (cond b 1 (-1)) j| ≤ 1 := by
        rcases eq_or_ne j i with rfl | hj
        · cases b <;> simp
        · simp [hj]
      have := (abs_add_le _ _).trans (add_le_add hsingle (hc j))
      simpa [add_comm] using this
    · simp only [zpow_add, Finset.prod_mul_distrib, hl, wordProd_cons]
      congr 1
      rw [Fintype.prod_eq_single i fun j hj ↦ by simp [hj]]
      cases b <;> simp

end CommGroup

end Group.Generators
