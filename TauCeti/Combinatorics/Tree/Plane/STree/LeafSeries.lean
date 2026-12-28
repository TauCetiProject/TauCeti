/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.STree.Basic
public import TauCeti.Combinatorics.Tree.Plane.DegreeSeries
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Counting plane `S`-trees by their leaves

Let `S` be a set of natural numbers with `1 ∉ S`. Every internal vertex of a plane `S`-tree then
has at least two children, so a plane `S`-tree with `m` leaves has fewer than `2 m` vertices, and
there are finitely many plane `S`-trees with `m` leaves. The leaves alone can therefore carry the
size, and this file counts plane `S`-trees by their number of leaves. If `1 ∈ S` this fails: every
path is a plane `S`-tree with one leaf.

With `P_S(y) = ∑_{k ∈ S, k ≥ 1} yᵏ`, which is `degreeSeries R (S \ {0})`, the generating series
`v_S = ∑_m #{plane S-trees with m leaves} tᵐ` satisfies

  `v_S = t + P_S(v_S)`,

since a plane `S`-tree is either a single leaf or a root with a forest of `k` plane `S`-trees above
it, `k ≥ 1` in `S`. As `P_S` has no terms of degree below `2`, the coefficient of `tᵐ` in `P_S(f)`
depends only on the coefficients of `f` below `tᵐ`, so `v_S` is the only series without constant
term satisfying this equation. The powers `v_Sᵏ` count forests of `k` plane `S`-trees by leaves.

For `S = {2, 3, …}` these trees are the bracketings in which every pair of parentheses encloses at
least two factors, counted by the small Schröder numbers `1, 1, 3, 11, 45, …`; this file does not
compute these numbers.

Trees are unlabelled, that is, labelled by `Unit`.

## Main definitions

* `TauCeti.PlaneTree.leafSTrees S m`: the plane `S`-trees with `m` leaves, of any size.
* `TauCeti.PlaneTree.leafSForests S k m`: the forests of `k` plane `S`-trees with `m` leaves in
  total.
* `TauCeti.PlaneTree.sTreeLeafSeries R S`: the generating series of `leafSTrees S m`.

## Main results

* `TauCeti.PlaneTree.IsSTree.size_lt_two_mul_leafCount`: for `1 ∉ S`, a plane `S`-tree with `m`
  leaves has fewer than `2 m` vertices.
* `TauCeti.PlaneTree.finite_leafSTrees`, `TauCeti.PlaneTree.finite_leafSForests`: for `1 ∉ S`
  these sets are finite.
* `TauCeti.PlaneTree.coeff_pow_sTreeLeafSeries`: the coefficient of `tᵐ` in `v_Sᵏ` is the number
  of forests of `k` plane `S`-trees with `m` leaves.
* `TauCeti.PlaneTree.sTreeLeafSeries_eq`, `TauCeti.PlaneTree.eq_sTreeLeafSeries`: `v_S` satisfies
  `v_S = t + P_S(v_S)`, and it is the only series without constant term that does (for `1 ∈ S`
  there is no such series over a nonzero ring).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, first edition
  1999, Proposition 6.2.4, p. 173.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example I.15 and Note I.41, pp. 69–70.
-/

public section

open PowerSeries

namespace TauCeti.PlaneTree

variable {α : Type*} {S : Set ℕ} {k m : ℕ}

/-! ### Trees and forests by leaves -/

/-- The plane `S`-trees with `m` leaves, of any number of vertices. This set is finite when
`1 ∉ S` (`finite_leafSTrees`), and infinite for `m = 1` when `1 ∈ S`, since every path is a plane
`S`-tree with one leaf. -/
def leafSTrees (S : Set ℕ) (m : ℕ) : Set (PlaneTree Unit) :=
  {t | t.IsSTree S ∧ t.leafCount = m}

/-- The plane forests of `k` plane `S`-trees with `m` leaves in total. -/
def leafSForests (S : Set ℕ) (k m : ℕ) : Set (PlaneForest Unit) :=
  {f | f.length = k ∧ (∀ t ∈ f, t.IsSTree S) ∧ (f.map leafCount).sum = m}

@[simp] theorem mem_leafSTrees {t : PlaneTree Unit} :
    t ∈ leafSTrees S m ↔ t.IsSTree S ∧ t.leafCount = m := by
  rw [leafSTrees, Set.mem_ofPred_eq]

@[simp] theorem mem_leafSForests {f : PlaneForest Unit} :
    f ∈ leafSForests S k m ↔
      f.length = k ∧ (∀ t ∈ f, t.IsSTree S) ∧ (f.map leafCount).sum = m := by
  rw [leafSForests, Set.mem_ofPred_eq]

/-- The plane `S`-trees with `m` leaves are those of `sTrees S n m` for all numbers `n` of
vertices. -/
theorem leafSTrees_eq_iUnion_sTrees (S : Set ℕ) (m : ℕ) :
    leafSTrees S m = ⋃ n, sTrees S n m := by
  ext t
  simp

/-- Allowing zero as an outdegree leaves the set of trees unchanged. -/
@[simp↓] theorem leafSTrees_insert_zero (S : Set ℕ) (m : ℕ) :
    leafSTrees (insert 0 S) m = leafSTrees S m := by
  ext t
  simp

/-- Every plane tree has a leaf. -/
@[simp] theorem leafSTrees_zero (S : Set ℕ) : leafSTrees S 0 = ∅ := by
  ext t
  simp [t.leafCount_pos.ne']

/-- The empty forest is a forest of `k` trees with `m` leaves exactly when `k` and `m` are `0`. -/
theorem nil_mem_leafSForests_iff :
    ([] : PlaneForest Unit) ∈ leafSForests S k m ↔ k = 0 ∧ m = 0 := by
  simp [eq_comm]

/-- A tree `t` followed by a forest `f` is a forest of `S`-trees exactly when `t` and `f` are, and
its number of leaves is the sum of theirs. -/
theorem cons_mem_leafSForests_succ_iff {t : PlaneTree Unit} {f : PlaneForest Unit} :
    t :: f ∈ leafSForests S (k + 1) m ↔
      t.leafCount + (f.map leafCount).sum = m ∧ t ∈ leafSTrees S t.leafCount ∧
        f ∈ leafSForests S k (f.map leafCount).sum := by
  simp only [mem_leafSForests, mem_leafSTrees, List.length_cons, Nat.add_right_cancel_iff,
    List.forall_mem_cons, List.map_cons, List.sum_cons, and_true]
  tauto

/-- Each tree of a forest has a leaf, so for `k > m` there is no forest of `k` trees with `m`
leaves. -/
theorem leafSForests_eq_empty_of_lt (S : Set ℕ) (h : m < k) : leafSForests S k m = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun f hf ↦ ?_
  obtain ⟨rfl, -, rfl⟩ := mem_leafSForests.1 hf
  refine h.not_ge ?_
  simpa using List.length_le_sum_of_one_le (f.map leafCount)
    (List.forall_mem_map.2 fun t _ ↦ Nat.succ_le_of_lt t.leafCount_pos)

/-- **The root decomposition by leaves.** A tree with root `a` and subtrees `f` is a plane
`S`-tree with `m` leaves exactly when it is a single leaf and `m = 1`, or the number of trees of `f`
is a nonzero element of `S` and `f` is a forest of `S`-trees with `m` leaves. -/
theorem node_mem_leafSTrees_iff {a : Unit} {f : PlaneForest Unit} :
    node a f ∈ leafSTrees S m ↔
      f = [] ∧ m = 1 ∨ f.length ∈ S \ {0} ∧ f ∈ leafSForests S f.length m := by
  rcases f with _ | ⟨t, f⟩
  · simp [← leaf_def, eq_comm]
  · simp only [mem_leafSTrees, isSTree_node_iff, reduceCtorEq, false_or, ne_eq,
      not_false_eq_true, leafCount_node_of_ne_nil, false_and, mem_leafSForests, true_and,
      Set.mem_sdiff, Set.mem_singleton_iff, List.length_cons, Nat.add_one_ne_zero, and_true,
      and_assoc]

/-! ### Finiteness -/

/-- If `1 ∉ S`, so that no vertex of a plane `S`-tree has exactly one child, the tree has fewer
than twice as many vertices as leaves. -/
theorem IsSTree.size_lt_two_mul_leafCount (h1 : 1 ∉ S) {t : PlaneTree α} (ht : t.IsSTree S) :
    t.size < 2 * t.leafCount := by
  -- The letters of the word other than `0` are at least `2`, and they add up to `size - 1`.
  have key : ∀ w : List ℕ, (∀ k ∈ w, k = 0 ∨ k ∈ S) → 2 * w.countP (· ≠ 0) ≤ w.sum := by
    intro w hw
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.forall_mem_cons] at hw
      have := ih hw.2
      have ha1 : a ≠ 1 := fun h ↦ hw.1.elim (by omega) fun ha ↦ h1 (h ▸ ha)
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using this
      · rw [List.countP_cons_of_pos (by simpa using ha.ne'), List.sum_cons]
        omega
  have hsum := t.sum_degrees_add_one
  have hcount := t.countP_ne_zero_degrees_add_leafCount
  have hkey := key t.degrees (isSTree_iff.1 ht)
  omega

/-- If `1 ∉ S`, there are finitely many plane `S`-trees with `m` leaves. -/
theorem finite_leafSTrees (h1 : 1 ∉ S) (m : ℕ) : (leafSTrees S m).Finite := by
  refine ((Set.finite_Iio (2 * m)).biUnion (t := fun n ↦ {t : PlaneTree Unit | t.size = n})
    fun n _ ↦ Set.finite_coe_iff.1 (finite_size_eq n)).subset fun t ht ↦ ?_
  obtain ⟨hst, rfl⟩ := mem_leafSTrees.1 ht
  exact Set.mem_biUnion (Set.mem_Iio.2 (hst.size_lt_two_mul_leafCount h1)) rfl

/-- A forest of `k + 1` trees is a tree followed by a forest of `k` trees. -/
private def leafSForestsSuccEquiv (S : Set ℕ) (k m : ℕ) :
    leafSForests S (k + 1) m ≃
      Σ p : Finset.antidiagonal m, leafSTrees S p.val.1 × leafSForests S k p.val.2 where
  toFun
    | ⟨[], h⟩ => absurd (nil_mem_leafSForests_iff.1 h).1 k.succ_ne_zero
    | ⟨t :: f, h⟩ =>
      have h := cons_mem_leafSForests_succ_iff.1 h
      ⟨⟨(t.leafCount, (f.map leafCount).sum), Finset.mem_antidiagonal.2 h.1⟩,
        ⟨t, h.2.1⟩, ⟨f, h.2.2⟩⟩
  invFun x := ⟨x.2.1.val :: x.2.2.val, by
    obtain ⟨⟨⟨i, j⟩, h⟩, ⟨t, ht⟩, ⟨f, hf⟩⟩ := x
    obtain rfl := (mem_leafSTrees.1 ht).2
    obtain rfl := (mem_leafSForests.1 hf).2.2
    exact cons_mem_leafSForests_succ_iff.2 ⟨Finset.mem_antidiagonal.1 h, ht, hf⟩⟩
  left_inv := by
    rintro ⟨_ | ⟨t, f⟩, h⟩
    · simp at h
    · rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, h⟩, ⟨t, ht⟩, ⟨f, hf⟩⟩
    obtain rfl := (mem_leafSTrees.1 ht).2
    obtain rfl := (mem_leafSForests.1 hf).2.2
    rfl

/-- If `1 ∉ S`, there are finitely many forests of `k` plane `S`-trees with `m` leaves. -/
theorem finite_leafSForests (h1 : 1 ∉ S) (k m : ℕ) : (leafSForests S k m).Finite := by
  induction k generalizing m with
  | zero =>
    exact (Set.finite_singleton []).subset fun f hf ↦
      List.length_eq_zero_iff.1 (mem_leafSForests.1 hf).1
  | succ k ih =>
    have := fun i ↦ (finite_leafSTrees h1 i).to_subtype
    have := fun j ↦ (ih j).to_subtype
    exact Set.finite_coe_iff.1 (.of_equiv _ (leafSForestsSuccEquiv S k m).symm)

/-- A plane `S`-tree is a leaf or a root with a forest of `j` trees, `j` a nonzero element
of `S`. -/
private def leafSTreesEquiv (S : Set ℕ) (m : ℕ) :
    leafSTrees S m ≃ {_u : Unit // m = 1} ⊕ Σ j : ↥(S \ {0}), leafSForests S j m where
  toFun
    | ⟨.node _ [], h⟩ => .inl ⟨(), (node_mem_leafSTrees_iff.1 h).elim And.right
        fun h' ↦ absurd rfl h'.1.2⟩
    | ⟨.node _ (t :: f), h⟩ =>
      have h := node_mem_leafSTrees_iff.1 h |>.resolve_left (by simp)
      .inr ⟨⟨(t :: f).length, h.1⟩, ⟨t :: f, h.2⟩⟩
  invFun
    | .inl x => ⟨.node () [], node_mem_leafSTrees_iff.2 (.inl ⟨rfl, x.property⟩)⟩
    | .inr ⟨j, f⟩ => ⟨.node () f.val, node_mem_leafSTrees_iff.2 (.inr (by
        rw [(mem_leafSForests.1 f.property).1]
        exact ⟨j.property, f.property⟩))⟩
  left_inv := by
    rintro ⟨⟨_, _ | ⟨t, f⟩⟩, h⟩ <;> rfl
  right_inv := by
    rintro (⟨⟨⟩, h⟩ | ⟨⟨j, hj⟩, ⟨_ | ⟨t, f⟩, hf⟩⟩)
    · rfl
    · obtain rfl := (mem_leafSForests.1 hf).1
      exact absurd rfl hj.2
    · obtain rfl := (mem_leafSForests.1 hf).1
      rfl

/-- The number of plane `S`-trees with `m` leaves is `1` for the leaf when `m = 1`, plus the numbers
of forests of `j` trees with `m` leaves, `j` a nonzero element of `S`; only `j ≤ m` contribute. -/
private theorem card_leafSTrees_eq (h1 : 1 ∉ S) (m : ℕ) :
    Nat.card (leafSTrees S m) = (if m = 1 then 1 else 0) +
      ∑ᶠ j ∈ (S \ {0}) ∩ Set.Iic m, Nat.card (leafSForests S j m) := by
  have := (finite_leafSTrees h1 m).to_subtype
  have := fun j ↦ (finite_leafSForests h1 j m).to_subtype
  have e := leafSTreesEquiv S m
  have : Finite (Σ j : ↥(S \ {0}), leafSForests S j m) :=
    .of_injective _ (e.symm.injective.comp Sum.inr_injective)
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sigma_eq_finsum,
    finsum_set_coe_eq_finsum_mem (f := fun j ↦ Nat.card (leafSForests S j m))]
  congr 1
  · split_ifs with h <;> simp [h]
  · refine finsum_mem_inter_support_eq' _ _ _ fun j hj ↦ (and_iff_left ?_).symm
    refine Set.mem_Iic.2 <| le_of_not_gt fun hmj ↦ hj ?_
    simp [leafSForests_eq_empty_of_lt S hmj]

/-! ### The generating series -/

section Series

variable (R : Type*) [Semiring R] (S : Set ℕ)

/-- The generating series `∑_m #{plane S-trees with m leaves} Xᵐ` of plane `S`-trees by their
number of leaves. It counts these trees when `1 ∉ S`, the case in which they are finite in
number; a coefficient whose count is infinite, as that of `X` when `1 ∈ S`, is `0`. -/
noncomputable def sTreeLeafSeries : R⟦X⟧ :=
  mk fun m ↦ (Nat.card (leafSTrees S m) : R)

@[simp] theorem coeff_sTreeLeafSeries (m : ℕ) :
    coeff m (sTreeLeafSeries R S) = Nat.card (leafSTrees S m) := by
  rw [sTreeLeafSeries, coeff_mk]

@[simp] theorem constantCoeff_sTreeLeafSeries : constantCoeff (sTreeLeafSeries R S) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sTreeLeafSeries, leafSTrees_zero]
  simp

variable {R} in
@[simp] theorem map_sTreeLeafSeries {R' : Type*} [Semiring R'] (g : R →+* R') :
    map g (sTreeLeafSeries R S) = sTreeLeafSeries R' S := by
  ext m
  simp

/-- Leaves are always allowed, so inserting zero does not change the series. -/
@[simp↓] theorem sTreeLeafSeries_insert_zero :
    sTreeLeafSeries R (insert 0 S) = sTreeLeafSeries R S := by
  ext m
  simp

variable {S} in
/-- If `1 ∉ S`, the coefficient of `Xᵐ` in the `k`-th power of the leaf series is the number of
forests of `k` plane `S`-trees with `m` leaves. -/
theorem coeff_pow_sTreeLeafSeries (h1 : 1 ∉ S) (k m : ℕ) :
    coeff m (sTreeLeafSeries R S ^ k) = Nat.card (leafSForests S k m) := by
  have := fun i ↦ (finite_leafSTrees h1 i).to_subtype
  induction k generalizing m with
  | zero =>
    rw [pow_zero, coeff_one]
    have h : leafSForests S 0 m = {f | f = [] ∧ m = 0} := by
      ext f
      simp only [mem_leafSForests, List.length_eq_zero_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, -, h⟩
        simpa using h.symm
      · rintro ⟨rfl, rfl⟩
        simp
    rw [h]
    split_ifs with hm <;> simp [hm]
  | succ k ih =>
    have := fun j ↦ (finite_leafSForests h1 k j).to_subtype
    rw [pow_succ', coeff_mul, Nat.card_congr (leafSForestsSuccEquiv S k m), Nat.card_sigma,
      Nat.cast_sum]
    simp only [Nat.card_prod, Nat.cast_mul, ih, coeff_sTreeLeafSeries]
    exact (Finset.sum_coe_sort (Finset.antidiagonal m) fun p ↦
      (Nat.card (leafSTrees S p.1) : R) * Nat.card (leafSForests S k p.2)).symm

end Series

/-! ### The functional equation -/

section Equation

variable (R : Type*) [CommRing R]

/-- **The functional equation of the leaf series.** If `1 ∉ S`, the generating series `v` of plane
`S`-trees by leaves satisfies `v = X + ∑_{k ∈ S, k ≥ 1} vᵏ`. -/
theorem sTreeLeafSeries_eq (h1 : 1 ∉ S) :
    sTreeLeafSeries R S = X + (degreeSeries R (S \ {0})).subst (sTreeLeafSeries R S) := by
  have hv : HasSubst (sTreeLeafSeries R S) := .of_constantCoeff_zero' (by simp)
  ext m
  rw [map_add, coeff_X, coeff_subst' hv, coeff_sTreeLeafSeries, card_leafSTrees_eq h1,
    Nat.cast_add, Nat.cast_finsum_mem ((Set.finite_Iic m).inter_of_right _)]
  congr 1
  · split_ifs <;> simp
  · refine finsum_congr fun j ↦ ?_
    by_cases hj : j ∈ S \ {0} <;> by_cases hjm : j ≤ m <;>
      simp [-Set.mem_sdiff, hj, hjm, coeff_pow_sTreeLeafSeries R h1, leafSForests_eq_empty_of_lt,
        not_le.1]

/-- Two series without constant term that both satisfy `f = X + ∑_{k ∈ S, k ≥ 1} fᵏ` with
`1 ∉ S` are equal: they agree modulo every power of `X`. -/
private theorem eq_of_eq_X_add_subst (h1 : 1 ∉ S) {f g : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hf : f = X + (degreeSeries R (S \ {0})).subst f)
    (hg : g = X + (degreeSeries R (S \ {0})).subst g) : f = g := by
  -- If `f ≡ g` modulo `Xᵐ`, then `fʲ ≡ gʲ` modulo `Xᵐ⁺¹` for `j ≥ 2`.
  have hpow {m j : ℕ} (hj : 2 ≤ j) (h : X ^ m ∣ f - g) : X ^ (m + 1) ∣ f ^ j - g ^ j := by
    rw [← geom_sum₂_mul, pow_succ']
    refine mul_dvd_mul (X_dvd_iff.2 ?_) h
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, map_pow, map_pow, hf0, hg0]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [zero_pow (show j - 1 ≠ 0 by omega)]
    · simp [zero_pow hi.ne']
  have hdvd (m : ℕ) : X ^ m ∣ f - g := by
    induction m with
    | zero => simp
    | succ m ih =>
      refine X_pow_dvd_iff.2 fun i hi ↦ ?_
      rw [map_sub, sub_eq_zero, hf, hg, map_add, map_add,
        coeff_subst' (.of_constantCoeff_zero' hf0), coeff_subst' (.of_constantCoeff_zero' hg0)]
      congr 1
      refine finsum_congr fun j ↦ ?_
      by_cases hj : j ∈ S \ {0}
      · have hj2 : 2 ≤ j := by
          obtain ⟨hjS, hj0⟩ := hj
          have : j ≠ 1 := fun h ↦ h1 (h ▸ hjS)
          simp only [Set.mem_singleton_iff] at hj0
          omega
        have h := X_pow_dvd_iff.1 (hpow hj2 ih) i hi
        rw [map_sub, sub_eq_zero] at h
        rw [h]
      · simp [-Set.mem_sdiff, hj]
  ext n
  have h := X_pow_dvd_iff.1 (hdvd (n + 1)) n n.lt_succ_self
  rwa [map_sub, sub_eq_zero] at h

/-- If `1 ∈ S`, the equation `f = X + ∑_{k ∈ S, k ≥ 1} fᵏ` has a solution without constant term
only over the zero ring: comparing the coefficients of `X` gives `1 = 0`. -/
private theorem subsingleton_of_eq_X_add_subst (h1 : 1 ∈ S) {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hf : f = X + (degreeSeries R (S \ {0})).subst f) :
    Subsingleton R := by
  suffices h : coeff 1 f = coeff 1 f + 1 from subsingleton_of_zero_eq_one (left_eq_add.1 h).symm
  conv_lhs => rw [hf]
  simp [coeff_one_subst hf0, h1, add_comm]

variable {R} in
/-- **Uniqueness of the leaf series.** The generating series of plane `S`-trees by leaves is the
only power series `f` without constant term with `f = X + ∑_{k ∈ S, k ≥ 1} fᵏ`. If `1 ∈ S`, such
an `f` exists only over the zero ring. The constant term must be assumed: for `S = {2}` the
equation `f = X + f²` also has a solution with constant term `1`. -/
theorem eq_sTreeLeafSeries {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : f = X + (degreeSeries R (S \ {0})).subst f) : f = sTreeLeafSeries R S := by
  by_cases h1 : 1 ∈ S
  · have := subsingleton_of_eq_X_add_subst R h1 hf0 hf
    exact Subsingleton.elim _ _
  · exact eq_of_eq_X_add_subst R h1 hf0 (constantCoeff_sTreeLeafSeries R S) hf
      (sTreeLeafSeries_eq R h1)

end Equation

end TauCeti.PlaneTree
