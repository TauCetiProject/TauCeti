/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Partial products of tuples

This file collects facts about the partial products `Fin.partialProd` and partial sums
`Fin.partialSum` of a tuple, and about products over `Fin n` of families equal to `1` beyond an
index.

## Main results

* `Fin.sum_univ_eq_sum_castLE_add`: a sum over `Fin n` of a family vanishing beyond `i`
  splits as its sum over the first `i` indices plus its value at `i`.
* `Fin.map_partialProd`, `Fin.comp_partialProd`: applying a monoid homomorphism entrywise commutes
  with `Fin.partialProd` (`Fin.map_partialSum` and `Fin.comp_partialSum` for `Fin.partialSum`).
* `Fin.apply_partialProd_of_forall_comp_eq`: homomorphisms which intertwine two families of
  endomorphisms step by step intertwine their partial composites.
* `Fin.forall_eq_prod_Iio_iff`, `Fin.forall_eq_sum_Iio_iff`: a family on `Fin k` is the family of
  partial products (sums) over `Finset.Iio` of `f` exactly when it starts at `1` (`0`) and each
  step multiplies by (adds) the corresponding value of `f`.
* `Fin.partialProd_one`, `Fin.partialSum_one`: the first partial product (sum) of a tuple in a
  monoid is its first entry.
* `Fin.partialProd_fin_zero`, `Fin.partialSum_fin_zero`: the partial products (sums) of the empty
  tuple are constantly `1` (`0`).
* `Fin.partialProd_snoc`, `Fin.partialSum_snoc`: appending an entry to a tuple appends one partial
  product (sum).
* `Fin.partialProd_eq_prod_range`, `Fin.partialSum_eq_sum_range`: the partial products (sums) of
  the first terms of a sequence are products (sums) over `Finset.range`.
* `Fin.partialProd_const`, `Fin.partialSum_const`: the partial products (sums) of a constant tuple
  are the powers (multiples) of its value.
* `Fin.partialProd_last_eq_mul_tail`, `Fin.partialProd_last_eq_init_mul`: the final partial
  product of a tuple in a monoid, split at its first or its last entry.
* `Fin.partialProd_last_eq_prod_ofFn` and `Fin.partialSum_last_eq_sum_ofFn`: the final partial
  product (sum) is the ordered product (sum) of all the entries, in any monoid.
* `Fin.partialProd_last`: the final partial product is the product of all the entries.
* `Fin.partialSum_last`: the final partial sum is the sum of all the entries.
* `Fin.last_mul_partialProd`: the last entry times the final partial product of the initial
  segment is the product of all the entries of a tuple in a commutative monoid.
* `Fin.apply_last_mul_inv_mul_partialProd_last`: in a group, for a tuple `y` and an element `g`,
  `y (last n) * (g * partialProd y (last (n + 1)))⁻¹ = (g * partialProd (init y) (last n))⁻¹`,
  that is, the last entry of `y` cancels on the left of the inverse of `g` times the final partial
  product.
* `Fin.partialProd_contractNth_castSucc`: multiplying two adjacent entries of a tuple does not
  change its final partial product.
* `Fin.prod_contractNth_castSucc` and `Fin.sum_contractNth_castSucc`: multiplying (adding) two
  adjacent entries of a tuple does not change the product (sum) of all its entries.
-/

public section

namespace Fin

/-- The partial products of a constant tuple are the powers of its value. -/
@[to_additive (attr := simp) /-- The partial sums of a constant tuple are the multiples of its
value. -/]
theorem partialProd_const {M : Type*} [Monoid M] {n : ℕ} (x : M) (i : Fin (n + 1)) :
    partialProd (fun _ : Fin n ↦ x) i = x ^ (i : ℕ) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [partialProd_succ, ih, val_castSucc, val_succ, pow_succ]

/-- The only partial product of the empty tuple is the empty product. -/
@[to_additive (attr := simp) /-- The only partial sum of the empty tuple is the empty sum. -/]
theorem partialProd_fin_zero {M : Type*} [Monoid M] (f : Fin 0 → M) : partialProd f = 1 := by
  ext i
  simp [fin_one_eq_zero i]

/-- The partial products of a tuple with one more entry appended are those of the tuple, followed
by the product of the last of them with the new entry. -/
@[to_additive (attr := simp) /-- The partial sums of a tuple with one more entry appended are
those of the tuple, followed by the sum of the last of them and the new entry. -/]
theorem partialProd_snoc {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) (x : M) :
    partialProd (snoc f x : Fin (n + 1) → M) =
      snoc (partialProd f) (partialProd f (last n) * x) := by
  have hinit (i : Fin (n + 1)) :
      partialProd (snoc f x : Fin (n + 1) → M) i.castSucc = partialProd f i := by
    rw [← partialProd_init, init_snoc]
  refine funext fun i ↦ lastCases ?_ (fun i ↦ ?_) i
  · rw [snoc_last, ← succ_last, partialProd_succ, hinit, snoc_last]
  · rw [snoc_castSucc, hinit]

/-- The partial products of the first `n` terms of a sequence are the products over
`Finset.range`. -/
@[to_additive /-- The partial sums of the first `n` terms of a sequence are the sums over
`Finset.range`. -/]
theorem partialProd_eq_prod_range {M : Type*} [CommMonoid M] {n : ℕ} (f : ℕ → M)
    (i : Fin (n + 1)) : partialProd (fun j : Fin n ↦ f j) i = ∏ j ∈ Finset.range i, f j := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [partialProd_succ, ih, val_succ, Finset.prod_range_succ, val_castSucc]

/-- The final partial product is the ordered product of all the entries. -/
@[to_additive /-- The final partial sum is the ordered sum of all the entries. -/]
theorem partialProd_last_eq_prod_ofFn {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) :
    partialProd f (last n) = (List.ofFn f).prod := by
  rw [partialProd, val_last, (List.take_eq_self_iff _).mpr (by simp)]

/-- The final partial product is the product of all the entries. -/
@[to_additive /-- The final partial sum is the sum of all the entries. -/]
theorem partialProd_last {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    partialProd f (last n) = ∏ i, f i := by
  rw [partialProd_last_eq_prod_ofFn, prod_ofFn]

/-- The partial product up to the `i`-th entry is the product of the entries of index less than
`i`. -/
@[to_additive /-- The partial sum up to the `i`-th entry is the sum of the entries of index less
than `i`. -/]
theorem partialProd_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M)
    (i : Fin (n + 1)) : partialProd f i.castSucc = ∏ k < i, f k := by
  rw [partialProd, val_castSucc, List.prod_take_ofFn]
  congr 1
  ext k
  simp

/-- The last entry times the preceding partial product is the product of all entries. -/
theorem last_mul_partialProd {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    f (last n) * partialProd (init f) (last n) = ∏ i, f i := by
  rw [mul_comm, partialProd_last, init_def, ← prod_univ_castSucc f]

/-- Multiplying two adjacent entries of a tuple does not change the product of all its
entries. -/
@[to_additive (attr := simp)
  /-- Adding two adjacent entries of a tuple does not change the sum of all its entries. -/]
theorem prod_contractNth_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (j : Fin (n + 1))
    (g : Fin (n + 2) → M) : ∏ k, contractNth j.castSucc (· * ·) g k = ∏ k, g k := by
  have hlast : j.castSucc.succ.succAbove (last (n + 1)) = last (n + 2) :=
    succAbove_of_le_castSucc _ _ (by simp [le_def]; omega)
  rw [← partialProd_last, ← partialProd_last, partialProd_contractNth, Function.comp_apply,
    hlast]

/-- The first partial product of a tuple is its first entry. -/
@[to_additive (attr := simp) partialSum_one
  /-- The first partial sum of a tuple is its first entry. -/]
theorem partialProd_one {M : Type*} [Monoid M] {n : ℕ} (g : Fin (n + 1) → M) :
    partialProd g 1 = g 0 := by
  simpa using partialProd_succ g 0

/-- The final partial product of a tuple is its first entry times the final partial product of
its tail. -/
theorem partialProd_last_eq_mul_tail {M : Type*} [Monoid M] {n : ℕ} (y : Fin (n + 1) → M) :
    partialProd y (last (n + 1)) = y 0 * partialProd (fun i ↦ y i.succ) (last n) := by
  rw [← succ_last, partialProd_succ']
  rfl

/-- The final partial product of a tuple is the final partial product of its initial segment
times its last entry. -/
theorem partialProd_last_eq_init_mul {M : Type*} [Monoid M] {n : ℕ} (y : Fin (n + 1) → M) :
    partialProd y (last (n + 1)) = partialProd (init y) (last n) * y (last n) := by
  rw [← succ_last, partialProd_succ, partialProd_init]

/-- The last entry of a tuple cancels against the inverse of `g` times the final partial
product. -/
theorem apply_last_mul_inv_mul_partialProd_last {G : Type*} [Group G] {n : ℕ}
    (y : Fin (n + 1) → G) (g : G) :
    y (last n) * (g * partialProd y (last (n + 1)))⁻¹ =
      (g * partialProd (init y) (last n))⁻¹ := by
  rw [partialProd_last_eq_init_mul, ← mul_assoc, mul_inv_rev, mul_inv_cancel_left]

/-- Multiplying two adjacent entries of a tuple does not change its final partial product. -/
theorem partialProd_contractNth_castSucc {M : Type*} [Monoid M] {n : ℕ} (j : Fin n)
    (y : Fin (n + 1) → M) :
    partialProd (contractNth j.castSucc (· * ·) y) (last n) = partialProd y (last (n + 1)) := by
  rw [partialProd_contractNth, Function.comp_apply, succAbove_of_le_castSucc, succ_last]
  simp [le_def]

/-- Applying a monoid homomorphism to a partial product applies it to each entry. -/
@[to_additive /-- Applying an additive monoid homomorphism to a partial sum applies it to each
entry. -/]
theorem map_partialProd {G H F : Type*} [Monoid G] [Monoid H] [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) {n : ℕ} (x : Fin n → G) (i : Fin (n + 1)) :
    φ (partialProd x i) = partialProd (φ ∘ x) i := by
  simp [partialProd, map_list_prod, List.map_take, List.map_ofFn]

/-- Composing a monoid homomorphism with `Fin.partialProd` applies it entrywise. -/
@[to_additive /-- Composing an additive monoid homomorphism with `Fin.partialSum` applies it
entrywise. -/]
theorem comp_partialProd {G H F : Type*} [Monoid G] [Monoid H] [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) {n : ℕ} (x : Fin n → G) :
    φ ∘ partialProd x = partialProd (φ ∘ x) :=
  funext (map_partialProd φ x)

/-- If the homomorphisms `κ` intertwine the endomorphisms `θ i` with the `θ' i` step by step, then
they intertwine the partial composites: `κ 0` after the first `j` of the `θ i` is the composite of
the first `j` of the `θ' i` after `κ j`. -/
theorem apply_partialProd_of_forall_comp_eq {M N : Type*} [MulOne M] [MulOne N] {n : ℕ}
    {κ : Fin (n + 1) → M →* N} {θ : Fin n → Monoid.End M} {θ' : Fin n → Monoid.End N}
    (h : ∀ i, (κ i.castSucc).comp (θ i) = (θ' i).comp (κ i.succ)) (j : Fin (n + 1)) (x : M) :
    κ 0 (partialProd θ j x) = partialProd θ' j (κ j x) := by
  induction j using Fin.induction generalizing x with
  | zero =>
    rw [partialProd_zero, partialProd_zero, Monoid.End.coe_one, Monoid.End.coe_one, id_eq, id_eq]
  | succ i ih =>
    have hi : κ i.castSucc (θ i x) = θ' i (κ i.succ x) := DFunLike.congr_fun (h i) x
    rw [partialProd_succ, partialProd_succ, Monoid.End.coe_mul, Monoid.End.coe_mul,
      Function.comp_apply, Function.comp_apply, ih, hi]

/-- A product over `Fin n` of a family equal to `1` beyond `i` is its product over the first
`i` indices times its value at `i`. -/
@[to_additive /-- A sum over `Fin n` of a family vanishing beyond `i` is its sum over the
first `i` indices plus its value at `i`. -/]
theorem prod_univ_eq_prod_castLE_mul {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n)
    (f : Fin n → M) (hf : ∀ j, i < j → f j = 1) :
    ∏ j, f j = (∏ j : Fin i, f (castLE i.is_lt.le j)) * f i := by
  have hIio : Finset.univ.map (castLEEmb i.is_lt.le) = Finset.Iio i := by
    simp [← Finset.coe_inj, Set.Iio_def]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.Iic i))
      fun j _ hj => hf j (by simpa using hj),
    ← Finset.insert_Iio, Finset.prod_insert Finset.notMem_Iio_self, mul_comm, ← hIio,
    Finset.prod_map]
  simp only [castLEEmb_apply]

/-- A family on `Fin k` is the family of partial products over `Finset.Iio` of `f` exactly when
it starts at `1` and each successive term is the previous one times the corresponding value
of `f`. -/
@[to_additive /-- A family on `Fin k` is the family of partial sums over `Finset.Iio` of `f`
exactly when it starts at `0` and each successive term is the previous one plus the
corresponding value of `f`. -/]
theorem forall_eq_prod_Iio_iff {M : Type*} [CommMonoid M] {k : ℕ} (s f : Fin k → M) :
    (∀ i, s i = ∏ l ∈ Finset.Iio i, f l) ↔
      (∀ i : Fin k, i.val = 0 → s i = 1) ∧
        ∀ i j : Fin k, j.val = i.val + 1 → s j = s i * f i := by
  have hzero (i : Fin k) (hi : i.val = 0) : Finset.Iio i = ∅ := by
    ext l
    simp [Fin.lt_def, hi]
  have hprod (i j : Fin k) (hij : j.val = i.val + 1) :
      ∏ l ∈ Finset.Iio j, f l = (∏ l ∈ Finset.Iio i, f l) * f i := by
    have hstep : Finset.Iio j = insert i (Finset.Iio i) := by
      ext l
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hstep, Finset.prod_insert Finset.notMem_Iio_self, mul_comm]
  refine ⟨fun h ↦ ⟨fun i hi ↦ by simp [h i, hzero i hi],
    fun i j hij ↦ by rw [h i, h j, hprod i j hij]⟩, fun ⟨h0, hs⟩ ↦ ?_⟩
  rintro ⟨i, hi⟩
  induction i with
  | zero => simp [h0 ⟨0, hi⟩ rfl, hzero ⟨0, hi⟩ rfl]
  | succ i ih =>
    rw [hs ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl, ih (by omega), hprod ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl]

end Fin
