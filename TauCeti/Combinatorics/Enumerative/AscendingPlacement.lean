/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Lattice
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.Fin.Tuple.Standardize
import TauCeti.Data.Nat.Count

/-!
# Placements in which adjacent labels increase

Let `V` be a finite linearly ordered set with `n` elements, the labels. This file counts the ways to
put the labels into distinct cells so that a label in the cell directly after that of another label
is the larger of the two. In other words, for labels `i < j` the cell of `i` is neither the cell of
`j` nor the one directly after it.

* For `N` cells in a row, there are `(N + 1 - n) ^ n` such placements
  (`TauCeti.natCard_fin_forall_lt_ne_and_ne_add_one`).
* For the `p` cells of the circle `ZMod p` and `n ≥ 1`, there are `p * (p - n) ^ (n - 1)`
  (`TauCeti.natCard_zmod_forall_lt_ne_and_ne_add_one`).

For `V = Fin n` with `n ≥ 1` and a prime `p`, the placements on the circle are the points `x` of
`(ℤ/p)ⁿ` with `x i - x j ≠ 0, 1` for all `i < j`. These are the points on no hyperplane of the Shi
arrangement over `ℤ/p`. By the finite field method their number is, for large `p`, the value at `p`
of the characteristic polynomial of the Shi arrangement in characteristic zero, which is therefore
`q (q - n) ^ (n - 1)`.

## Implementation notes

Sending each label to the number of empty cells before it is a bijection from the placements in a
row onto all functions from `V` to `Fin (N + 1 - n)`. Its inverse sends `π` to the placement
`v ↦ π v + r v`, where `r v` is the rank of `v` in the lexicographic order of the pairs `(π v, v)`,
that is, the standardization `Tuple.standardize` of `π`.

The placements on the circle are then counted together with a choice of one of their `p - n` empty
cells. Cutting the circle at the chosen cell leaves a row of `p - 1` cells.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, proof of Theorem 3.11.13, for the count on the circle. Stanley fixes the cell of the
  smallest label where this file chooses an empty cell.
* S. Fishel, *A survey of the Shi arrangement*, arXiv:1909.01257, which attributes this count to
  C. A. Athanasiadis.
* The plan is adapted from `EnumerativeCombinatorics/HyperplaneArrangement/Shi.lean` in
  https://github.com/AxiomMath/EnumerativeCombinatorics by Colin Defant, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0): the placement
  `EnumerativeCombinatorics.shiPlacement`, its bijectivity
  `EnumerativeCombinatorics.bijOn_shiPlacement` and the count
  `EnumerativeCombinatorics.card_weakOrderedPartitions`.
-/

public section

open Finset Function

namespace TauCeti

section Row

variable {n N : ℕ}

/-- For an injective `o`, the number of values missed by `o` below `o v`, plus the rank of `v`, is
`o v`. -/
private lemma count_add_standardize {o : Fin n → ℕ} (ho : Injective o) (v : Fin n) :
    Nat.count (· ∉ univ.image o) (o v) + (Tuple.standardize o v : ℕ) = o v := by
  have h : Nat.count (· ∈ univ.image o) (o v) = (Tuple.standardize o v : ℕ) := by
    rw [Nat.count_mem_eq_card_filter_lt, filter_image, card_image_of_injective _ ho,
      Tuple.standardize_def, Equiv.Perm.inv_def, Tuple.val_sort_symm_apply fun _ h ↦ ho h]
  rw [← h, Nat.count_not_add_count]

/-- If no cell between those of `u` and `v` is empty and adjacent labels increase, then `u < v`. -/
private lemma lt_of_count_eq {o : Fin n → ℕ}
    (hadj : ∀ u v, o v = o u + 1 → u < v) (ho : Injective o) {u v : Fin n} (huv : o u < o v)
    (h : Nat.count (· ∉ univ.image o) (o u) = Nat.count (· ∉ univ.image o) (o v)) : u < v := by
  have : Nonempty (Fin n) := ⟨u⟩
  have hocc : ∀ k ∈ Set.Icc (o u) (o v), o (invFun o k) = k := by
    intro k ⟨huk, hkv⟩
    refine invFun_eq ?_
    rcases hkv.eq_or_lt with rfl | hkv
    · exact ⟨v, rfl⟩
    by_contra hk
    exact (h.ge.trans (Nat.count_monotone _ huk)).not_gt
      (Nat.count_strict_mono (by simpa using hk) hkv)
  have := strictMonoOn_of_lt_add_one (f := invFun o) Set.ordConnected_Icc
    (fun k _ hk hk' ↦ hadj _ _ (by rw [hocc _ hk, hocc _ hk']))
  simpa [leftInverse_invFun ho _] using
    this (Set.left_mem_Icc.2 huv.le) (Set.right_mem_Icc.2 huv.le) huv

/-- If adjacent labels increase, the numbers of empty cells before the labels determine their
cells. -/
private lemma count_add_standardize_count {o : Fin n → ℕ} (hadj : ∀ u v, o v = o u + 1 → u < v)
    (ho : Injective o) (v : Fin n) :
    Nat.count (· ∉ univ.image o) (o v) +
      (Tuple.standardize (fun v ↦ Nat.count (· ∉ univ.image o) (o v)) v : ℕ) = o v := by
  have h : (Tuple.standardize fun v ↦ Nat.count (· ∉ univ.image o) (o v)) =
      Tuple.standardize o := by
    refine Tuple.standardize_eq_standardize_iff.2 fun x y hxy ↦
      ⟨fun h ↦ ?_, fun h ↦ Nat.count_monotone _ h⟩
    by_contra! hlt
    exact hxy.not_gt <| lt_of_count_eq hadj ho hlt <| (Nat.count_monotone _ hlt.le).antisymm h
  rw [h, count_add_standardize ho]

/-- In the placement `v ↦ π v + standardize π v`, labels are in distinct cells and adjacent labels
increase. -/
private lemma add_standardize_ne {π : Fin n → ℕ} {i j : Fin n} (hij : i < j) :
    π i + (Tuple.standardize π i : ℕ) ≠ π j + Tuple.standardize π j ∧
      π i + (Tuple.standardize π i : ℕ) ≠ π j + Tuple.standardize π j + 1 := by
  have := Tuple.standardize_le_standardize_iff (i := π) hij.le
  have := Tuple.standardize_lt_standardize_iff_of_lt π hij
  have := (Tuple.standardize π).injective.ne hij.ne
  omega

/-- In the placement `v ↦ π v + standardize π v`, there are `π v` empty cells before `v`. -/
private lemma count_add_standardize_eq (π : Fin n → ℕ) (v : Fin n) :
    Nat.count (· ∉ univ.image fun v ↦ π v + (Tuple.standardize π v : ℕ))
      (π v + Tuple.standardize π v) = π v := by
  have h : (Tuple.standardize fun v ↦ π v + (Tuple.standardize π v : ℕ)) =
      Tuple.standardize π := by
    refine Tuple.standardize_eq_standardize_iff.2 fun x y hxy ↦ ?_
    have := Tuple.standardize_le_standardize_iff (i := π) hxy.le
    have := Tuple.standardize_lt_standardize_iff_of_lt π hxy
    omega
  have := count_add_standardize
    (.of_lt_imp_ne fun _ _ hij ↦ (add_standardize_ne (π := π) hij).1) v
  rw [h] at this
  exact Nat.add_right_cancel this

/-- The count in a row for the labels `Fin n`. -/
private lemma natCard_row_fin (n N : ℕ) :
    Nat.card {o : Fin n → Fin N // ∀ ⦃i j⦄, i < j → o i ≠ o j ∧ (o i : ℕ) ≠ o j + 1} =
      (N + 1 - n) ^ n := by
  have hinj {o : Fin n → Fin N} (h : ∀ ⦃i j⦄, i < j → o i ≠ o j ∧ (o i : ℕ) ≠ o j + 1) :
      Injective fun v ↦ (o v : ℕ) :=
    Fin.val_injective.comp (.of_lt_imp_ne fun _ _ hij ↦ (h hij).1)
  have hadj {o : Fin n → Fin N} (h : ∀ ⦃i j⦄, i < j → o i ≠ o j ∧ (o i : ℕ) ≠ o j + 1)
      (u v : Fin n) (huv : (o v : ℕ) = o u + 1) : u < v := by
    rcases lt_trichotomy u v with huv' | rfl | huv'
    · exact huv'
    · omega
    · exact absurd huv (h huv').2
  let e : {o : Fin n → Fin N // ∀ ⦃i j⦄, i < j → o i ≠ o j ∧ (o i : ℕ) ≠ o j + 1} ≃
      (Fin n → Fin (N + 1 - n)) :=
    { toFun o v := ⟨Nat.count (· ∉ univ.image fun v ↦ (o.val v : ℕ)) (o.val v), by
        have h := Nat.count_not_add_count (· ∈ univ.image fun v ↦ (o.val v : ℕ)) N
        rw [Nat.count_mem_eq_card_filter_lt, filter_true_of_mem (by simp),
          card_image_of_injective _ (hinj o.property), card_fin] at h
        have : Nat.count (· ∉ univ.image fun v ↦ (o.val v : ℕ)) (o.val v) ≤ _ :=
          Nat.count_monotone _ (o.val v).is_lt.le
        omega⟩
      invFun π := ⟨fun v ↦ ⟨π v + Tuple.standardize (fun v ↦ (π v : ℕ)) v, by omega⟩,
        fun i j hij ↦ by simpa using add_standardize_ne (π := fun v ↦ (π v : ℕ)) hij⟩
      left_inv o := Subtype.ext <| funext fun v ↦ Fin.ext <|
        count_add_standardize_count (hadj o.property) (hinj o.property) v
      right_inv π := funext fun v ↦ Fin.ext <| count_add_standardize_eq (fun v ↦ (π v : ℕ)) v }
  rw [Nat.card_congr e]
  simp

/-- **Placements in a row with increasing adjacent labels**: a linearly ordered set `V` with `n`
elements has `(N + 1 - n) ^ n` injections `o` into `Fin N` such that `o i` is never the successor of
`o j` for `i < j`. The subtraction is truncated, so the number is `0` when `N < n`. -/
theorem natCard_fin_forall_lt_ne_and_ne_add_one (V : Type*) [LinearOrder V] [Finite V] (N : ℕ) :
    Nat.card {o : V → Fin N // ∀ ⦃i j⦄, i < j → o i ≠ o j ∧ (o i : ℕ) ≠ o j + 1} =
      (N + 1 - Nat.card V) ^ Nat.card V := by
  have := Fintype.ofFinite V
  let e : Fin (Nat.card V) ≃o V := Fintype.orderIsoFinOfCardEq V Nat.card_eq_fintype_card.symm
  rw [← natCard_row_fin]
  exact Nat.card_congr <| (e.toEquiv.symm.arrowCongr (.refl _)).subtypeEquiv fun o ↦
    ⟨fun h i j hij ↦ h (e.strictMono hij), fun h i j hij ↦ by
      simpa using h (e.symm.strictMono hij)⟩

end Row

section Cycle

variable {V : Type*} [LinearOrder V]

/-- The placements on the circle that leave the cell `e` empty are the placements in the row of the
`p - 1` other cells, which starts at `e + 1`. -/
private lemma natCard_avoiding [Finite V] {p : ℕ} [NeZero p] (e : ZMod p) :
    Nat.card {α : V → ZMod p // (∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1) ∧ ∀ v, α v ≠ e} =
      (p - Nat.card V) ^ Nat.card V := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne p)
  have hcast {a b : ℕ} (ha : a < N + 1) (hb : b < N + 1) : (a : ZMod (N + 1)) = b ↔ a = b :=
    (CharP.natCast_injOn_Iio (ZMod (N + 1)) (N + 1)).eq_iff ha hb
  let φ (x : Fin N) : ZMod (N + 1) := e + 1 + (x : ℕ)
  have hφ (x y : Fin N) : φ x = φ y ↔ x = y := by
    simp only [φ, add_right_inj, hcast (x.is_lt.trans N.lt_succ_self)
      (y.is_lt.trans N.lt_succ_self), Fin.val_inj]
  have hφ_succ (x y : Fin N) : φ x = φ y + 1 ↔ (x : ℕ) = y + 1 := by
    simp only [φ, add_assoc _ _ (1 : ZMod (N + 1)), add_right_inj, ← Nat.cast_add_one,
      hcast (x.is_lt.trans N.lt_succ_self) (Nat.succ_lt_succ y.is_lt)]
  have hφ_ne (x : Fin N) : φ x ≠ e := fun h ↦ by
    have h0 : ((x + 1 : ℕ) : ZMod (N + 1)) = (0 : ℕ) := by
      simpa [φ, add_assoc, add_comm (1 : ZMod (N + 1))] using h
    exact Nat.succ_ne_zero _ ((hcast (Nat.succ_lt_succ x.is_lt) N.succ_pos).1 h0)
  have hφ_surj (y : ZMod (N + 1)) (hy : y ≠ e) : ∃ x, φ x = y := by
    refine ⟨⟨(y - e - 1).val, (Nat.le_of_lt_succ (ZMod.val_lt _)).lt_of_ne fun h ↦ hy ?_⟩, ?_⟩
    · have := ZMod.val_injective _ (h.trans (ZMod.val_neg_one N).symm)
      rwa [sub_eq_neg_self, sub_eq_zero] at this
    · simp [φ]
  rw [← natCard_fin_forall_lt_ne_and_ne_add_one V N]
  refine (Nat.card_eq_of_bijective (fun o ↦ ⟨fun v ↦ φ (o.val v),
    by simpa only [ne_eq, hφ, hφ_succ] using o.property, fun v ↦ hφ_ne _⟩)
    ⟨fun o o' h ↦ ?_, fun α ↦ ?_⟩).symm
  · exact Subtype.ext <| funext fun v ↦ (hφ _ _).1 <| congrFun (congrArg Subtype.val h) v
  · choose o ho using fun v ↦ hφ_surj (α.val v) (α.property.2 v)
    exact ⟨⟨o, by simpa only [ne_eq, ← ho, hφ, hφ_succ] using α.property.1⟩,
      Subtype.ext <| funext ho⟩

/-- The placements on the circle with a chosen empty cell, counted in two ways. -/
private lemma natCard_mul [Finite V] (p : ℕ) [NeZero p] :
    Nat.card {α : V → ZMod p // ∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1} * (p - Nat.card V) =
      p * (p - Nat.card V) ^ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.subtype_card {α : V → ZMod p | ∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1} (by simp)]
  refine .trans (card_mul_eq_card_mul (t := univ) (fun α e ↦ ∀ v, α v ≠ e) (fun α hα ↦ ?_)
    fun e _ ↦ ?_) (by rw [card_univ, ZMod.card])
  · have hinj : Injective α := .of_lt_imp_ne fun _ _ hij ↦ ((mem_filter.1 hα).2 hij).1
    have : univ.bipartiteAbove (fun (α : V → ZMod p) e ↦ ∀ v, α v ≠ e) α = (univ.image α)ᶜ := by
      ext; simp [mem_bipartiteAbove]
    rw [this, card_compl, card_image_of_injective _ hinj, ZMod.card, card_univ,
      Nat.card_eq_fintype_card]
  · rw [← natCard_avoiding e, bipartiteBelow, filter_filter]
    exact (Nat.subtype_card _ (by simp)).symm

/-- A placement of at least two labels on the circle leaves a cell empty: otherwise the smallest
label would be directly after a larger one. -/
private lemma card_lt_of_forall_lt [Finite V] [Nontrivial V] {p : ℕ} [NeZero p] {α : V → ZMod p}
    (hα : ∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1) : Nat.card V < p := by
  have hinj : Injective α := .of_lt_imp_ne fun _ _ hij ↦ (hα hij).1
  by_contra! hle
  have hsurj : Surjective α := (hinj.bijective_of_nat_card_le (by simpa using hle)).2
  obtain ⟨i, hi⟩ := Finite.exists_min (id : V → V)
  obtain ⟨j, hj⟩ := hsurj (α i - 1)
  have hij : i ≠ j := by
    rintro rfl
    have := hinj.nontrivial
    exact one_ne_zero (sub_eq_self.1 hj.symm)
  exact (hα ((hi j).lt_of_ne hij)).2 (by simp [hj])

/-- On `ZMod 0`, the ring of integers, there are infinitely many placements. -/
private lemma infinite_zmod_zero [Finite V] [Nonempty V] :
    Infinite {α : V → ZMod 0 // ∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1} := by
  have := Fintype.ofFinite V
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  refine .of_injective (fun k : ℤ ↦
    ⟨fun v ↦ Int.cast (R := ZMod 0) ((e v : ℕ) + k), fun i j hij ↦ ?_⟩) ?_
  · have : (e i : ℕ) < e j := e.strictMono hij
    refine ⟨Int.cast_injective.ne (by omega), ?_⟩
    rw [← Int.cast_one, ← Int.cast_add]
    exact Int.cast_injective.ne (by omega)
  · intro k l h
    simpa using congrFun (congrArg Subtype.val h) (Classical.arbitrary V)

/-- **Placements on a circle with increasing adjacent labels**: a nonempty linearly ordered set `V`
with `n` elements has `p * (p - n) ^ (n - 1)` functions `α` to `ZMod p` with `α i ≠ α j` and
`α i ≠ α j + 1` for all `i < j`. The subtraction is truncated, so for `n ≥ 2` the number is `0` when
`p ≤ n`. For `p = 0` there are infinitely many such functions and both sides are `0`. -/
theorem natCard_zmod_forall_lt_ne_and_ne_add_one (V : Type*) [LinearOrder V] [Finite V]
    [Nonempty V] (p : ℕ) :
    Nat.card {α : V → ZMod p // ∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1} =
      p * (p - Nat.card V) ^ (Nat.card V - 1) := by
  rcases eq_zero_or_neZero p with rfl | _
  · have := infinite_zmod_zero (V := V)
    rw [Nat.card_eq_zero_of_infinite, zero_mul]
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hV' : Nat.card V = 1 := Nat.card_eq_one_iff_unique.2 ⟨hV, ‹_›⟩
    have (α : V → ZMod p) : ∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1 :=
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), Nat.card_fun, hV', Nat.card_zmod]
    simp
  have hcard := Finite.one_lt_card (α := V)
  rcases lt_or_ge (Nat.card V) p with hp | hp
  · refine Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp) ?_
    rw [natCard_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel hcard.le]
  · have : IsEmpty {α : V → ZMod p // ∀ ⦃i j⦄, i < j → α i ≠ α j ∧ α i ≠ α j + 1} :=
      ⟨fun α ↦ (card_lt_of_forall_lt α.property).not_ge hp⟩
    rw [Nat.card_of_isEmpty, Nat.sub_eq_zero_of_le hp, zero_pow (by omega), mul_zero]

end Cycle

end TauCeti
