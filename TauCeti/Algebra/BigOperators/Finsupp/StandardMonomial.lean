/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Order.Sum.Order
import TauCeti.Algebra.BigOperators.GroupWithZero.List
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Multiset.Sort

/-!
# Standard monomials in a monoid

For a family `x : ι → R` in a monoid, indexed by a linear order, and an exponent vector
`f : ι →₀ ℕ`, the standard monomial `TauCeti.standardMonomial x f` is the product
`x_{i₁}^{f i₁} ⋯ x_{i_k}^{f i_k}` over the support `i₁ < ⋯ < i_k` of `f`. No commutativity is
needed; in a commutative monoid it is `f.prod fun i n ↦ x i ^ n`
(`TauCeti.standardMonomial_eq_prod`). Standard monomials are the usual spanning families of
algebras whose generators commute up to correction terms, such as free graded-commutative algebras
and enveloping algebras.

## Main definitions

* `TauCeti.standardMonomial x f`: the ordered product of the `x i` with multiplicities `f i`.

## Main results

* `TauCeti.map_standardMonomial`: homomorphisms preserve standard monomials.
* `TauCeti.standardMonomial_comp`, `TauCeti.standardMonomial_mapDomain`: reindexing along strictly
  monotone and monotone maps.
* `TauCeti.standardMonomial_add_of_le` and `TauCeti.standardMonomial_sumElim_ofLex`: the
  standard monomial of `f + g`, every index of `f` preceding every index of `g`, is the product
  of those of `f` and `g`; in particular a standard monomial over an ordered sum `ι ⊕ₗ κ` is that
  of its restriction to `ι` followed by that of its restriction to `κ`.
* `TauCeti.standardMonomial_eq_zero_of_two_le`: a standard monomial vanishes if a generator with
  square zero occurs at least twice.
* `TauCeti.standardMonomial_mem_of_forall_le`: a standard monomial lies in a left ideal which
  contains the `x j` for all `j` from some index in the support on.
-/

public section

namespace TauCeti

open Finsupp

variable {ι : Type*} [LinearOrder ι] {R : Type*}

/-- The standard monomial `x_{i₁}^{f i₁} ⋯ x_{i_k}^{f i_k}` of an exponent vector `f`, the
indices `i₁ < ⋯ < i_k` of its support taken in increasing order: the product of the `x i` over
the elements of the multiset `f.toMultiset`, sorted increasingly. -/
noncomputable def standardMonomial [Monoid R] (x : ι → R) (f : ι →₀ ℕ) : R :=
  ((Multiset.sort f.toMultiset).map x).prod

section Monoid

variable [Monoid R] (x : ι → R)

/-- A standard monomial is the product of the `x i` over the sorted multiset of its exponent
vector. -/
theorem standardMonomial_def (f : ι →₀ ℕ) :
    standardMonomial x f = ((Multiset.sort f.toMultiset).map x).prod :=
  (rfl)

@[simp]
theorem standardMonomial_zero : standardMonomial x 0 = 1 := by
  simp [standardMonomial]

@[simp]
theorem standardMonomial_single (i : ι) (n : ℕ) : standardMonomial x (single i n) = x i ^ n := by
  rw [standardMonomial_def, toMultiset_single, Multiset.nsmul_singleton, Multiset.sort_replicate,
    List.map_replicate, List.prod_replicate]

/-- The standard monomial of the indicator `∑ j ∈ s, single j 1` of a finset `s` is the product of
the `x j`, `j ∈ s`, in increasing order. -/
theorem standardMonomial_finsetSum_single_one (s : Finset ι) :
    standardMonomial x (∑ j ∈ s, single j 1) = (s.sort.map x).prod := by
  rw [standardMonomial_def, toMultiset_sum_single, one_smul, Finset.sort_val]

/-- A monoid homomorphism maps standard monomials in the `x i` to standard monomials in their
images. -/
theorem map_standardMonomial {S F : Type*} [Monoid S] [FunLike F R S] [MonoidHomClass F R S]
    (φ : F) (f : ι →₀ ℕ) : φ (standardMonomial x f) = standardMonomial (φ ∘ x) f := by
  simp [standardMonomial, map_list_prod]

/-- Standard monomials are compatible with reindexing along a strictly monotone map `e`: the
standard monomial of `g` in the `x (e k)` is that of the pushforward of `g` along `e` in the
`x i`. -/
theorem standardMonomial_comp {κ : Type*} [LinearOrder κ] {e : κ → ι} (he : StrictMono e)
    (g : κ →₀ ℕ) : standardMonomial (x ∘ e) g = standardMonomial x (g.mapDomain e) := by
  rw [standardMonomial, standardMonomial, ← toMultiset_map,
    ← Multiset.map_sort e _ (· ≤ ·) (· ≤ ·) fun _ _ _ _ => he.le_iff_le.symm, List.map_map]

/-- Reindexing a monomial along a monotone map preserves its ordered product. -/
theorem standardMonomial_mapDomain {κ : Type*} [LinearOrder κ]
    (f : ι → κ) (hf : Monotone f) (y : κ → R) (v : ι →₀ ℕ) :
    standardMonomial y (v.mapDomain f) = standardMonomial (y ∘ f) v := by
  rw [standardMonomial_def, standardMonomial_def, ← Finsupp.toMultiset_map,
    ← Multiset.map_sort_of_imp (· ≤ ·) (· ≤ ·) v.toMultiset
      (fun _ _ _ _ h ↦ hf h), List.map_map]

/-- If every index of `f` precedes every index of `g`, the standard monomial of `f + g` is the
standard monomial of `f` followed by that of `g`. -/
theorem standardMonomial_add_of_le {f g : ι →₀ ℕ}
    (h : ∀ i ∈ f.support, ∀ j ∈ g.support, i ≤ j) :
    standardMonomial x (f + g) = standardMonomial x f * standardMonomial x g := by
  rw [standardMonomial_def, toMultiset_add,
    Multiset.sort_add (· ≤ ·) fun i hi j hj ↦
      h i ((mem_toMultiset _ _).1 hi) j ((mem_toMultiset _ _).1 hj),
    List.map_append, List.prod_append, ← standardMonomial_def, ← standardMonomial_def]

/-- A standard monomial in a family on `ι ⊕ₗ κ` splits as the standard monomial in its left part
followed by the standard monomial in its right part. -/
theorem standardMonomial_sumElim_ofLex {κ : Type*} [LinearOrder κ] (y : κ → R) (g : ι →₀ ℕ)
    (h : κ →₀ ℕ) :
    standardMonomial (Sum.elim x y ∘ ofLex) (g.mapDomain (toLex ∘ Sum.inl) +
      h.mapDomain (toLex ∘ Sum.inr)) = standardMonomial x g * standardMonomial y h := by
  classical
  have hl : (Sum.elim x y ∘ ofLex) ∘ (toLex ∘ Sum.inl) = x := by
    funext i
    simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inl]
  have hr : (Sum.elim x y ∘ ofLex) ∘ (toLex ∘ Sum.inr) = y := by
    funext j
    simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inr]
  rw [standardMonomial_add_of_le, ← standardMonomial_comp _ Sum.Lex.inl_strictMono,
    ← standardMonomial_comp _ Sum.Lex.inr_strictMono, hl, hr]
  intro a ha b hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support ha)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hb)
  exact Sum.Lex.inl_le_inr i j

end Monoid

/-- A standard monomial vanishes if a generator with square zero occurs at least twice.
This only uses the adjacent repeated factors in the sorted monomial; no commutation relation is
needed. -/
theorem standardMonomial_eq_zero_of_two_le [MonoidWithZero R] (x : ι → R) {i : ι}
    (hi : x i * x i = 0) {f : ι →₀ ℕ} (hf : 2 ≤ f i) : standardMonomial x f = 0 := by
  rw [standardMonomial_def]
  apply List.Pairwise.prod_map_eq_zero_of_two_le_count (Multiset.pairwise_sort _ _) x hi
  simpa only [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset] using hf

/-- In a commutative monoid a standard monomial is the product of the powers `x i ^ f i`. -/
theorem standardMonomial_eq_prod [CommMonoid R] (x : ι → R) (f : ι →₀ ℕ) :
    standardMonomial x f = f.prod fun i n => x i ^ n := by
  rw [standardMonomial, Multiset.prod_map_sort, prod_map_toMultiset]

/-- Let `U` be a left ideal which contains `x j` for every `j` from an index `i` on. Then `U`
contains the standard monomials in which `x i` occurs, since their last factor lies in `U`. -/
theorem standardMonomial_mem_of_forall_le [Semiring R] {U : Submodule R R} {x : ι → R}
    {f : ι →₀ ℕ} {i : ι} (hi : f i ≠ 0) (hU : ∀ j, i ≤ j → x j ∈ U) :
    standardMonomial x f ∈ U := by
  have hmem : i ∈ f.toMultiset.sort := by simpa using hi
  have hsort := Multiset.pairwise_sort f.toMultiset (· ≤ ·)
  rw [standardMonomial_def]
  obtain h | ⟨l, j, h⟩ := List.eq_nil_or_concat f.toMultiset.sort
  · simp [h] at hmem
  rw [h, List.concat_eq_append] at hmem hsort ⊢
  have hij : i ≤ j := by
    rcases List.mem_append.1 hmem with hi | hi
    · exact (List.pairwise_append.1 hsort).2.2 i hi j (List.mem_singleton_self j)
    · exact (List.mem_singleton.1 hi).le
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  exact U.smul_mem _ (hU j hij)

end TauCeti
