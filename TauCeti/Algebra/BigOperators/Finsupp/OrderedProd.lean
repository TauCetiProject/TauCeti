/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.OrderedProd
public import TauCeti.Data.Finsupp.Nat
import TauCeti.Data.Finset.Sort

/-!
# Ordered products of powers

For a family `y : ι → M` in a monoid, indexed by a linear order, and finitely supported exponents
`b : ι →₀ ℕ`, `prodPow y b` is the product of the powers `y i ^ b i` in increasing order of `i`.
No commutativity is needed; in a commutative monoid it is `b.prod fun i k ↦ y i ^ k`.

For a sequence `y : ℕ → M` this is the product `y 0 ^ b 0 * y 1 ^ b 1 * y 2 ^ b 2 * ⋯`, and one can
split off its first factor.

## Main definitions

* `TauCeti.prodPow y b`: the ordered product of the powers `y i ^ b i`.

## Main results

* `TauCeti.prodPow_eq_prod`: the comparison with `Finsupp.prod` in a commutative monoid.
* `TauCeti.map_prodPow`: homomorphisms map ordered products of powers to such products.
* `TauCeti.prodPow_eq_prod_range`: for a sequence, the ordered product as a product over
  `0, …, n - 1`, if the exponents vanish from `n` on.
* `TauCeti.prodPow_eq_pow_mul`, `TauCeti.prodPow_natCons`: the first factor of the ordered product
  for a sequence.
-/

public section

noncomputable section

namespace TauCeti

variable {ι M N : Type*} [LinearOrder ι] [Monoid M] [Monoid N]

/-- The product of the powers `y i ^ b i` in increasing order of `i`, for finitely supported
exponents `b`. For a sequence `y` this is `y 0 ^ b 0 * y 1 ^ b 1 * y 2 ^ b 2 * ⋯`. -/
def prodPow (y : ι → M) (b : ι →₀ ℕ) : M :=
  orderedProd (fun i ↦ y i ^ b i) b.support

/-- The ordered product of powers is an ordered product over the support of the exponents. -/
theorem prodPow_def (y : ι → M) (b : ι →₀ ℕ) :
    prodPow y b = orderedProd (fun i ↦ y i ^ b i) b.support := by
  rfl

/-- In a commutative monoid the ordered product of powers is the usual product over the support of
the exponents. -/
theorem prodPow_eq_prod {M : Type*} [CommMonoid M] (y : ι → M) (b : ι →₀ ℕ) :
    prodPow y b = b.prod fun i k ↦ y i ^ k := by
  rw [prodPow_def, orderedProd_eq_prod, Finsupp.prod]

@[simp]
theorem prodPow_zero (y : ι → M) : prodPow y 0 = 1 := by
  simp [prodPow]

@[simp]
theorem prodPow_single (y : ι → M) (i : ι) (k : ℕ) : prodPow y (.single i k) = y i ^ k := by
  obtain rfl | hk := eq_or_ne k 0
  · simp
  · simp [prodPow, hk]

/-- Homomorphisms map ordered products of powers to ordered products of powers. -/
@[simp]
theorem map_prodPow {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (φ : F) (y : ι → M)
    (b : ι →₀ ℕ) : φ (prodPow y b) = prodPow (fun i ↦ φ (y i)) b := by
  simp [prodPow]

/-- If `b` vanishes from `n` on, then `prodPow y b = y 0 ^ b 0 * ⋯ * y (n - 1) ^ b (n - 1)`. -/
theorem prodPow_eq_prod_range (y : ℕ → M) {b : ℕ →₀ ℕ} {n : ℕ} (hn : ∀ i, n ≤ i → b i = 0) :
    prodPow y b = ((List.range n).map fun i ↦ y i ^ b i).prod := by
  have hsub : b.support ⊆ Finset.range n := fun i hi ↦
    Finset.mem_range.2 <| not_le.1 fun h ↦ Finsupp.mem_support_iff.1 hi (hn i h)
  rw [prodPow, orderedProd_def, Finset.prod_map_sort_subset hsub _ fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.1 hi, pow_zero], Finset.sort_range]

/-- The first factor of an ordered product; the others form the ordered product for the sequence
`y 1, y 2, …` and the exponents `b 1, b 2, …`. -/
theorem prodPow_eq_pow_mul (y : ℕ → M) (b : ℕ →₀ ℕ) :
    prodPow y b = y 0 ^ b 0 * prodPow (fun n ↦ y (n + 1)) b.natTail := by
  obtain ⟨n, hn⟩ := b.exists_forall_le_eq_zero
  rw [prodPow_eq_prod_range y (n := n + 1) fun i hi ↦ hn i (by omega),
    prodPow_eq_prod_range (n := n) _ fun i hi ↦ by simpa using hn (i + 1) (by omega),
    List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  simp [Function.comp_def]

/-- The ordered product for exponents with a prescribed first term. -/
@[simp]
theorem prodPow_natCons (y : ℕ → M) (m : ℕ) (b : ℕ →₀ ℕ) :
    prodPow y (.natCons m b) = y 0 ^ m * prodPow (fun n ↦ y (n + 1)) b := by
  simp [prodPow_eq_pow_mul y (.natCons m b)]

end TauCeti
