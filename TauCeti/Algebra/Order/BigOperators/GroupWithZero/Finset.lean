/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Comparing exponents in finite products

`Nat.eq_of_prod_pow_eq_of_le` shows that ordered exponent families on natural-number bases
above `1` agree on a finite set if their products of powers over that set agree. It is used to
compare the numbers of maps between finite semisimple modules in
`TauCeti/RingTheory/Semisimple/Multiplicity.lean`.

`Finset.prod_nonneg_of_nonempty` and `Finset.prod_le_prod_of_nonneg_of_le` are the nonnegativity
and monotonicity of finite products, which need no `ZeroLEOneClass`. Nonnegativity needs a nonempty
index set, since the empty product `1` is the only place where `0 ≤ 1` would be used; monotonicity
holds for every index set, the empty case being `1 ≤ 1`.

`Finset.prod_le_pow_card_sdiff_mul_prod` bounds a product over `t ⊆ B` by its product over `B`:
if `1 ≤ C * f k` for every `k ∈ B \ t`, dropping these factors costs at most `C ^ #(B \ t)`.
`Finset.prod_eq_prod_iff_of_le₀` is the equality case of `Finset.prod_le_prod₀` for positive
factors: if `0 < f i ≤ g i` on `s`, the two products agree exactly when `f = g` on `s`.

`Finset.exists_mul_le_mul_of_prod_le_prod` compares consecutive factors along a self-map `σ` that
maps a nonempty finset `s` injectively into itself: if `f` and `g` are nonnegative on `s` and
`∏ i ∈ s, f i ≤ ∏ i ∈ s, g i`, then `f i * f (σ i) ≤ g i * g (σ i)` for some `i ∈ s`, because
the products over `s` of `f i * f (σ i)` and of `g i * g (σ i)` are the squares of the two
products.

`Finset.mul_prod_le_prod_of_card_eq` compares the products of one function over two distinct finsets
`s` and `t` with equally many elements: if the function is nonnegative on `s`, `1 ≤ r`, and the
values on `t \ s` are at least `r` times those on `s \ t`, the product over `t` is at least `r`
times that over `s`.

`Finset.prod_le_of_forall_one_lt_eq` bounds a product by a common upper bound `C ≥ 1` of its
factors, if at most one factor is greater than `1`.

`Finset.prod_pow_nonneg` and `Finset.prod_pow_le_prod_pow_mul_prod_pow` are about the weights
`∏ i ∈ s, f i ^ n i` of exponent families `n : ι → ℕ`, as used for the weighted Mahler
coefficients in `TauCeti/NumberTheory/Padics/MahlerBasis/BinomialAnalytic.lean`: they are
nonnegative on nonnegative bases, and submultiplicative along `γ ≤ α + β` on bases `f i ≥ 1`.
-/

public section

namespace Nat

/-- If `1 < C i` and `f i ≤ g i` for every `i ∈ s`, and
`∏ i ∈ s, C i ^ f i = ∏ i ∈ s, C i ^ g i`, then `f i = g i` for every `i ∈ s`. -/
theorem eq_of_prod_pow_eq_of_le {ι : Type*} {s : Finset ι} {C f g : ι → ℕ}
    (hC : ∀ i ∈ s, 1 < C i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (h : ∏ i ∈ s, C i ^ f i = ∏ i ∈ s, C i ^ g i) (i : ι) (hi : i ∈ s) : f i = g i := by
  by_contra hne
  refine (Finset.prod_lt_prod₀ (fun j hj ↦ Nat.pow_pos (zero_lt_one.trans (hC j hj)))
    (fun j hj ↦ Nat.pow_le_pow_right (zero_lt_one.trans (hC j hj)) (hfg j hj))
    ⟨i, hi, Nat.pow_lt_pow_right (hC i hi) ((hfg i hi).lt_of_ne hne)⟩).ne h

end Nat

namespace Finset

variable {ι R : Type*} [CommMonoidWithZero R] {s : Finset ι} {f g : ι → R}

section PosMulMono

variable [Preorder R] [PosMulMono R]

/-- A product of nonnegative terms over a nonempty finset is nonnegative, without
`ZeroLEOneClass`. -/
theorem prod_nonneg_of_nonempty (hs : s.Nonempty) (h0 : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∏ i ∈ s, f i :=
  prod_induction_nonempty _ (0 ≤ ·) (fun _ _ ha hb ↦ mul_nonneg ha hb) hs h0

/-- **Monotonicity of finite products.** If `0 ≤ f i ≤ g i` on a finset `s`, then
`∏ i ∈ s, f i ≤ ∏ i ∈ s, g i`, without `ZeroLEOneClass`: the empty product is `1 ≤ 1`. -/
theorem prod_le_prod_of_nonneg_of_le (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  have := PosMulMono.toMulPosMono (α := R)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h1 a (by simp)
  | cons a s ha hs ih =>
    rw [prod_cons, prod_cons]
    exact mul_le_mul (h1 a (by simp)) (ih (fun i hi ↦ h0 i (by simp [hi]))
      fun i hi ↦ h1 i (by simp [hi]))
      (prod_nonneg_of_nonempty hs fun i hi ↦ h0 i (by simp [hi]))
      ((h0 a (by simp)).trans (h1 a (by simp)))

/-- If `t ⊆ B`, the values `f k` are nonnegative on `t` and `1 ≤ C * f k` for every `k ∈ B \ t`,
then the product of `f` over `t` is at most `C ^ #(B \ t)` times its product over `B`. -/
theorem prod_le_pow_card_sdiff_mul_prod [ZeroLEOneClass R] [DecidableEq ι] {t B : Finset ι}
    (htB : t ⊆ B) (hf : ∀ k ∈ t, 0 ≤ f k) {C : R} (hC : ∀ k ∈ B \ t, 1 ≤ C * f k) :
    ∏ k ∈ t, f k ≤ C ^ #(B \ t) * ∏ k ∈ B, f k := by
  have := PosMulMono.toMulPosMono (α := R)
  rw [← prod_sdiff htB]
  calc ∏ k ∈ t, f k = 1 * ∏ k ∈ t, f k := (one_mul _).symm
    _ ≤ (∏ k ∈ B \ t, C * f k) * ∏ k ∈ t, f k :=
        mul_le_mul_of_nonneg_right (one_le_prod₀ hC) (prod_nonneg hf)
    _ = C ^ #(B \ t) * ((∏ k ∈ B \ t, f k) * ∏ k ∈ t, f k) := by
        rw [prod_mul_distrib, prod_const, mul_assoc]

/-- Let `s ≠ t` be finsets with equally many elements and `1 ≤ r`. If `f` is nonnegative on `s` and
`r * f i ≤ f j` for `i ∈ s \ t` and `j ∈ t \ s`, then `r * ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i`. -/
theorem mul_prod_le_prod_of_card_eq [DecidableEq ι] {t : Finset ι} (hcard : #s = #t) (hne : s ≠ t)
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : R} (hr : 1 ≤ r) (h : ∀ i ∈ s \ t, ∀ j ∈ t \ s, r * f i ≤ f j) :
    r * ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have := PosMulMono.toMulPosMono (α := R)
  obtain ⟨a, ha⟩ : (s \ t).Nonempty :=
    sdiff_nonempty.2 fun hsub ↦ hne (eq_of_subset_of_card_le hsub hcard.ge)
  have hf' (i : ↥(s \ t)) : 0 ≤ f i := hf i (mem_sdiff.1 i.property).1
  have hle (i : ↥(s \ t)) : f i ≤ r * f i := le_mul_of_one_le_left (hf' i) hr
  -- Pair the elements of `s \ t` with those of `t \ s`, and let the factor at `a` absorb `r`.
  let e : ↥(s \ t) ≃ ↥(t \ s) := Finset.equivOfCardEq (card_sdiff_comm hcard)
  have hsdiff : r * ∏ i ∈ s \ t, f i ≤ ∏ j ∈ t \ s, f j := by
    rw [← prod_coe_sort (s \ t), ← prod_coe_sort (t \ s), ← e.prod_comp]
    calc r * ∏ i : ↥(s \ t), f i = ∏ i : ↥(s \ t), (if i = ⟨a, ha⟩ then r else 1) * f i := by
          rw [prod_mul_distrib, prod_ite_eq' univ, ite_eq_left (mem_univ _)]
      _ ≤ ∏ i : ↥(s \ t), f (e i) := by
          refine prod_le_prod_of_nonneg_of_le (fun i _ ↦ ?_) fun i _ ↦ ?_
          · split_ifs
            exacts [(hf' i).trans (hle i), (one_mul (f i)).symm ▸ hf' i]
          · split_ifs
            exacts [h i i.property _ (e i).property,
              (one_mul (f i)).symm ▸ (hle i).trans (h i i.property _ (e i).property)]
  rw [← prod_inter_mul_prod_sdiff s t f, ← prod_inter_mul_prod_sdiff t s f, inter_comm t s,
    mul_left_comm]
  rcases (s ∩ t).eq_empty_or_nonempty with hst | hst
  · simpa [hst] using hsdiff
  · exact mul_le_mul_of_nonneg_left hsdiff
      (prod_nonneg_of_nonempty hst fun i hi ↦ hf i (mem_inter.1 hi).1)

section ZeroLEOneClass

variable [ZeroLEOneClass R]

/-- If `0 ≤ f i` for every `i ∈ s`, then the weight `∏ i ∈ s, f i ^ n i` is nonnegative. -/
theorem prod_pow_nonneg (hf : ∀ i ∈ s, 0 ≤ f i) (n : ι → ℕ) : 0 ≤ ∏ i ∈ s, f i ^ n i :=
  prod_nonneg fun i hi ↦ pow_nonneg (hf i hi) _

/-- If `1 ≤ f i` and `γ i ≤ α i + β i` for every `i ∈ s`, then the weight
`∏ i ∈ s, f i ^ γ i` is at most `(∏ i ∈ s, f i ^ α i) * ∏ i ∈ s, f i ^ β i`. -/
theorem prod_pow_le_prod_pow_mul_prod_pow (hf : ∀ i ∈ s, 1 ≤ f i) {α β γ : ι → ℕ}
    (h : ∀ i ∈ s, γ i ≤ α i + β i) :
    ∏ i ∈ s, f i ^ γ i ≤ (∏ i ∈ s, f i ^ α i) * ∏ i ∈ s, f i ^ β i := by
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun i hi ↦ pow_nonneg (zero_le_one.trans (hf i hi)) _) fun i hi ↦ ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (hf i hi) (h i hi)

end ZeroLEOneClass

end PosMulMono

section PosMulStrictMono

variable [PartialOrder R] [ZeroLEOneClass R] [PosMulStrictMono R] [Nontrivial R]

/-- If `0 < f i ≤ g i` on a finset `s`, then `∏ i ∈ s, f i = ∏ i ∈ s, g i` exactly when
`f i = g i` for every `i ∈ s`: the analogue of `Finset.prod_eq_prod_iff_of_le` for positive
factors in an ordered semiring. -/
theorem prod_eq_prod_iff_of_le₀ (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i ↔ ∀ i ∈ s, f i = g i := by
  refine ⟨fun h ↦ ?_, prod_congr rfl⟩
  by_contra hne
  push Not at hne
  obtain ⟨i, hi, hfgi⟩ := hne
  exact (prod_lt_prod₀ hf hfg ⟨i, hi, (hfg i hi).lt_of_ne hfgi⟩).ne h

end PosMulStrictMono

section LinearOrder

variable [LinearOrder R] [ZeroLEOneClass R] [PosMulStrictMono R]

/-- Let `σ` map a nonempty finset `s` injectively into itself, and let `f` and `g` be nonnegative
on `s`. If `∏ i ∈ s, f i ≤ ∏ i ∈ s, g i`, then `f i * f (σ i) ≤ g i * g (σ i)` for some
`i ∈ s`. -/
theorem exists_mul_le_mul_of_prod_le_prod {σ : ι → ι} (hσ : Set.MapsTo σ s s)
    (hσi : Set.InjOn σ s) (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (h : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i) : ∃ i ∈ s, f i * f (σ i) ≤ g i * g (σ i) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, (Subsingleton.elim _ _).le⟩
  have := PosMulMono.toMulPosMono (α := R)
  -- `σ` restricts to a bijection of `s`, so it reindexes each product over `s`
  have hcomp (u : ι → R) : ∏ i ∈ s, u (σ i) = ∏ i ∈ s, u i :=
    prod_nbij σ hσ hσi (surjOn_of_injOn_of_card_le σ hσ hσi le_rfl) fun _ _ ↦ rfl
  have hle : ∏ i ∈ s, f i * f (σ i) ≤ ∏ i ∈ s, g i * g (σ i) := by
    rw [prod_mul_distrib, prod_mul_distrib, hcomp f, hcomp g]
    exact mul_self_le_mul_self (prod_nonneg hf) h
  have hg₂ (i : ι) (hi : i ∈ s) : 0 ≤ g i * g (σ i) := mul_nonneg (hg i hi) (hg _ (hσ hi))
  by_contra! hlt
  by_cases hpos : ∀ i ∈ s, 0 < g i * g (σ i)
  · exact (prod_lt_prod_of_nonempty₀ hpos hlt hs).not_ge hle
  · push Not at hpos
    obtain ⟨i, hi, hgi⟩ := hpos
    have h0 : ∏ i ∈ s, g i * g (σ i) = 0 := prod_eq_zero hi (le_antisymm hgi (hg₂ i hi))
    exact (h0 ▸ hle).not_gt (prod_pos fun j hj ↦ (hg₂ j hj).trans_lt (hlt j hj))

end LinearOrder

section LinearOrder

variable [LinearOrder R] [ZeroLEOneClass R] [PosMulMono R]

/-- If `0 ≤ f i ≤ C` on a finset `s`, `1 ≤ C` and at most one `i ∈ s` has `1 < f i`, then
`∏ i ∈ s, f i ≤ C`. -/
theorem prod_le_of_forall_one_lt_eq {C : R} (h0 : ∀ i ∈ s, 0 ≤ f i) (hC : 1 ≤ C)
    (hf : ∀ i ∈ s, f i ≤ C) (h : ∀ i ∈ s, ∀ j ∈ s, 1 < f i → 1 < f j → i = j) :
    ∏ i ∈ s, f i ≤ C := by
  classical
  by_cases! hs : ∃ i ∈ s, 1 < f i
  · obtain ⟨i, hi, hi1⟩ := hs
    rw [← mul_prod_erase s f hi]
    refine (mul_le_of_le_one_right (h0 i hi) (prod_le_one₀
      (fun j hj ↦ h0 j (mem_of_mem_erase hj)) fun j hj ↦ ?_)).trans (hf i hi)
    exact not_lt.1 fun hj1 ↦ ne_of_mem_erase hj (h j (mem_of_mem_erase hj) i hi hj1 hi1)
  · exact (prod_le_one₀ h0 hs).trans hC

end LinearOrder

end Finset
