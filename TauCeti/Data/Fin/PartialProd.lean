/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.OfFn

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
* `Fin.eq_partialProd_iff`, `Fin.eq_partialSum_iff`: a tuple is the tuple of partial products (sums)
  of `f` exactly when it starts at `1` (`0`) and its `i`-th step multiplies by (adds) `f i` on the
  right, in any monoid.
* `Fin.partialProd_succ_div_partialProd_castSucc`, `Fin.partialSum_succ_sub_partialSum_castSucc`:
  in a commutative group, the quotient (difference) of consecutive partial products (sums) is the
  corresponding entry.
* `Fin.partialProd_one`, `Fin.partialSum_one`: the first partial product (sum) of a tuple in a
  monoid is its first entry.
* `Fin.cons_one_partialProd_succ`, `Fin.partialProd_inv_cons_one_mul`: a tuple with `1` in front
  as the tuple of partial products of its successive quotients (`Fin.cons_zero_partialSum_succ`,
  `Fin.partialSum_neg_cons_zero_add` for sums and differences).
* `Fin.partialProd_fin_zero`, `Fin.partialSum_fin_zero`: the partial products (sums) of the empty
  tuple are constantly `1` (`0`).
* `Fin.partialProd_snoc`, `Fin.partialSum_snoc`: appending an entry to a tuple appends one partial
  product (sum).
* `Fin.partialProd_append_castLE`, `Fin.partialSum_append_castLE`: the first partial products (sums)
  of a concatenation of two tuples are those of the first tuple.
* `Fin.partialProd_eq_prod_range`, `Fin.partialSum_eq_sum_range`: the partial products (sums) of
  the first terms of a sequence are products (sums) over `Finset.range`.
* `Fin.partialProd_eq_prod_castLE`, `Fin.partialSum_eq_sum_castLE`: the `i`-th partial product (sum)
  as a product (sum) over `Fin i`.
* `Fin.partialProd_const`, `Fin.partialSum_const`: the partial products (sums) of a constant tuple
  are the powers (multiples) of its value.
* `Fin.partialProd_last_eq_mul_tail`, `Fin.partialProd_last_eq_init_mul`: the final partial
  product of a tuple in a monoid, split at its first or its last entry.
* `Fin.partialProd_last_eq_prod_ofFn` and `Fin.partialSum_last_eq_sum_ofFn`: the final partial
  product (sum) is the ordered product (sum) of all the entries, in any monoid.
* `Fin.last_eq_prod_ofFn_of_succ_eq_mul`, `Fin.last_eq_sum_ofFn_of_succ_eq_add`: a tuple which
  starts at `1` (`0`) and whose `i`-th step multiplies by (adds) `f i` on the right ends at the
  ordered product (sum) of the entries of `f`.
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

/-- A tuple `p` is the tuple of partial products of `f` exactly when it starts at `1` and each
successive term is the previous one times the corresponding entry of `f`. -/
@[to_additive /-- A tuple `p` is the tuple of partial sums of `f` exactly when it starts at `0` and
each successive term is the previous one plus the corresponding entry of `f`. -/]
theorem eq_partialProd_iff {M : Type*} [Monoid M] {n : ℕ} {p : Fin (n + 1) → M} {f : Fin n → M} :
    p = partialProd f ↔ p 0 = 1 ∧ ∀ i : Fin n, p i.succ = p i.castSucc * f i := by
  refine ⟨?_, fun ⟨h0, hs⟩ ↦ funext fun i ↦ ?_⟩
  · rintro rfl
    exact ⟨partialProd_zero f, partialProd_succ f⟩
  · induction i using Fin.induction with
    | zero => rw [h0, partialProd_zero]
    | succ i ih => rw [hs, ih, partialProd_succ]

/-- In a commutative group, the quotient of consecutive partial products of a tuple is its
corresponding entry. -/
@[to_additive (attr := simp) /-- In a commutative additive group, the difference of consecutive
partial sums of a tuple is its corresponding entry. -/]
theorem partialProd_succ_div_partialProd_castSucc {G : Type*} [CommGroup G] {n : ℕ} (f : Fin n → G)
    (i : Fin n) : partialProd f i.succ / partialProd f i.castSucc = f i := by
  rw [partialProd_succ, mul_div_cancel_left]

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

/-- The first partial products of a concatenation of two tuples are those of the first tuple. -/
@[to_additive (attr := simp) /-- The first partial sums of a concatenation of two tuples are those
of the first tuple. -/]
theorem partialProd_append_castLE {M : Type*} [Monoid M] {m n : ℕ} (f : Fin m → M) (g : Fin n → M)
    (h : m + 1 ≤ m + n + 1) (i : Fin (m + 1)) :
    partialProd (append f g) (castLE h i) = partialProd f i := by
  rw [partialProd, partialProd, val_castLE, List.ofFn_fin_append,
    List.take_append_of_le_length (by simpa using Nat.lt_succ_iff.mp i.isLt)]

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

/-- If a tuple `p` starts at `1` and each successive term is the previous one times the
corresponding entry of `f`, then its last term is the ordered product of the entries of `f`. -/
@[to_additive /-- If a tuple `p` starts at `0` and each successive term is the previous one plus the
corresponding entry of `f`, then its last term is the ordered sum of the entries of `f`. -/]
theorem last_eq_prod_ofFn_of_succ_eq_mul {M : Type*} [Monoid M] {n : ℕ} {p : Fin (n + 1) → M}
    {f : Fin n → M} (h₀ : p 0 = 1) (h : ∀ i : Fin n, p i.succ = p i.castSucc * f i) :
    p (last n) = (List.ofFn f).prod := by
  rw [eq_partialProd_iff.2 ⟨h₀, h⟩, partialProd_last_eq_prod_ofFn]

/-- The partial products of a tuple up to position `m` are the partial products of its first
`m` entries. -/
@[to_additive /-- The partial sums of a tuple up to position `m` are the partial sums of its first
`m` entries. -/]
theorem partialProd_comp_castAdd {M : Type*} [Monoid M] {m n : ℕ} (f : Fin (m + n) → M)
    (i : Fin (m + 1)) :
    partialProd f ⟨i, by have := i.isLt; omega⟩ = partialProd (f ∘ castAdd n) i := by
  have h := partialProd_append_castLE (f ∘ castAdd n) (f ∘ natAdd m)
    (by omega : m + 1 ≤ m + n + 1) i
  have hf : append (f ∘ castAdd n) (f ∘ natAdd m) = f := append_castAdd_natAdd
  rw [hf] at h
  exact (congrArg (partialProd f) (Fin.ext rfl)).trans h

/-- The partial products of a tuple after position `m` are the product of its first `m` entries,
followed by the partial products of its remaining entries. -/
@[to_additive /-- The partial sums of a tuple after position `m` are the sum
of its first `m` entries, followed by the partial sums of its remaining entries. -/]
theorem partialProd_comp_natAdd {M : Type*} [Monoid M] {m n : ℕ} (f : Fin (m + n) → M)
    (j : Fin (n + 1)) :
    partialProd f ⟨m + j, by have := j.isLt; omega⟩ =
      (List.ofFn (f ∘ castAdd n)).prod * partialProd (f ∘ natAdd m) j := by
  induction j using Fin.induction with
  | zero =>
    rw [partialProd_zero, mul_one, ← partialProd_last_eq_prod_ofFn, ← partialProd_comp_castAdd]
    exact congrArg (partialProd f) (Fin.ext (Nat.add_zero m))
  | succ l ih =>
    have h : (⟨m + (l.succ : ℕ), by have := l.succ.isLt; omega⟩ : Fin (m + n + 1)) =
        (natAdd m l).succ := Fin.ext (by simp [Nat.add_assoc])
    have h' : (natAdd m l).castSucc =
        (⟨m + (l.castSucc : ℕ), by have := l.castSucc.isLt; omega⟩ : Fin (m + n + 1)) :=
      Fin.ext rfl
    rw [h, partialProd_succ, partialProd_succ, h', ih, mul_assoc, Function.comp_apply]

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

/-- The `i`-th partial product is the product of the first `i` entries, indexed by `Fin i`. -/
@[to_additive /-- The `i`-th partial sum is the sum of the first `i` entries, indexed by
`Fin i`. -/]
theorem partialProd_eq_prod_castLE {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M)
    (i : Fin (n + 1)) : partialProd f i = ∏ l : Fin i, f (castLE i.is_le l) := by
  induction i using Fin.induction with
  | zero => exact (partialProd_zero f).trans (prod_univ_zero _).symm
  | succ i ih =>
    rw [partialProd_succ, ih]
    exact (prod_univ_castSucc fun l : Fin (i + 1) => f (castLE i.isLt l)).symm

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

/-- The partial products of a tuple after the first one, with `1` in front, are all its partial
products. -/
@[to_additive (attr := simp) /-- The partial sums of a tuple after the first one, with `0` in
front, are all its partial sums. -/]
theorem cons_one_partialProd_succ {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) :
    (cons 1 fun i : Fin n ↦ partialProd f i.succ : Fin (n + 1) → M) = partialProd f := by
  simpa [tail_def] using cons_self_tail (partialProd f)

/-- A tuple `x` with `1` in front is the tuple of partial products of its successive quotients
`xᵢ₋₁⁻¹ * xᵢ`, where the first quotient is the first entry of `x`. -/
@[to_additive /-- A tuple `x` with `0` in front is the tuple of partial sums of its successive
differences `-xᵢ₋₁ + xᵢ`, where the first difference is the first entry of `x`. -/]
theorem partialProd_inv_cons_one_mul {G : Type*} [Group G] {n : ℕ} (x : Fin n → G) :
    partialProd (fun i ↦ ((cons 1 x : Fin (n + 1) → G) i.castSucc)⁻¹ * x i) = cons 1 x := by
  simpa using partialProd_left_inv (cons 1 x : Fin (n + 1) → G)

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
