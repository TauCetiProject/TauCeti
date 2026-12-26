/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Basic

/-!
# The Craig–Sakamoto–Matusita determinant identity

For real symmetric matrices `A` and `B`, the determinant identity

`det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)`

holds for all `(s, t)` in a neighbourhood of `(0, 0)` if and only if `A * B = 0` — in which case
it holds for all real `s` and `t`.

The reverse direction is purely algebraic and holds over any commutative ring without symmetry:
`(1 - s • A) * (1 - t • B) = 1 - s • A - t • B + (s * t) • (A * B) = 1 - s • A - t • B`.
For the forward direction, for `t` near `0` the matrix `1 - t • B` is invertible with inverse
`R t = (1 - t • B)⁻¹`, and the polynomial identity in `s` forces `det (1 - s • (R t * A)) =
det (1 - s • A)` for all `s`. Comparing the coefficients of `s` and `s²` yields
`tr ((R t * A) ^ 2) = tr (A ^ 2)` near `t = 0`. Expanding `R t = 1 + t • B + t² • B² +
t³ • (B³ * R t)` and letting `t → 0` gives the trace identity
`2 * tr (A² * B²) + tr (A * B * A * B) = 0`. For `G = A * B` (with `Gᵀ = B * A` by symmetry),
this rewrites as `tr (G * Gᵀ) + (1 / 2) * tr ((G + Gᵀ) ^ 2) = 0`, a sum of squares of matrix
entries, forcing `G = 0`.

## Main results

* `Matrix.det_one_sub_smul_sub_smul_of_mul_eq_zero`: over any commutative ring, `A * B = 0`
  implies `det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)` for all `s`, `t`.
* `Matrix.coeff_one_det_one_sub_X_smul`, `Matrix.two_mul_coeff_two_det_one_sub_X_smul`:
  coefficients of `X` and `X²` in `det (1 - X • M)` over any commutative ring are `-tr M` and
  `((tr M)² - tr (M²)) / 2` (with denominator cleared).
* `Matrix.trace_mul_sq_add_trace_sq_eq_zero_iff`: for real symmetric `A`, `B`,
  `2 * tr (A² * B²) + tr (A * B * A * B) = 0 ↔ A * B = 0`.
* `Matrix.eventually_det_eq_mul_det_iff_mul_eq_zero`: the Craig–Sakamoto–Matusita theorem.

## References

* J. Ogawa and I. Olkin, *A tale of two countries: the Craig–Sakamoto–Matusita theorem*,
  J. Statist. Plann. Inference 138 (2008), 3419–3428.
-/

public section

open Finset Filter Matrix Polynomial Topology

namespace Matrix

section PolyProd

variable {ι R : Type*} [CommRing R]

/-- Constant term of `∏ i ∈ s, (1 - C (c i) * X)` is `1`. -/
private theorem coeff_zero_prod_one_sub_C_mul_X (s : Finset ι) (c : ι → R) :
    (∏ i ∈ s, (1 - C (c i) * X)).coeff 0 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, mul_coeff_zero, coeff_sub, Polynomial.coeff_one, coeff_C_mul_X]
    simp [ih]

/-- Coefficient of `X` in `∏ i ∈ s, (1 - C (c i) * X)` is `-∑ i ∈ s, c i`. -/
private theorem coeff_one_prod_one_sub_C_mul_X (s : Finset ι) (c : ι → R) :
    (∏ i ∈ s, (1 - C (c i) * X)).coeff 1 = -∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sub_mul, one_mul, mul_assoc, coeff_sub, ih,
      coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_prod_one_sub_C_mul_X]
    ring

/-- Twice the `X²` coefficient of `∏ i ∈ s, (1 - C (c i) * X)` is
`(∑ i ∈ s, c i) ^ 2 - ∑ i ∈ s, c i ^ 2`. -/
private theorem two_mul_coeff_two_prod_one_sub_C_mul_X (s : Finset ι) (c : ι → R) :
    2 * (∏ i ∈ s, (1 - C (c i) * X)).coeff 2 = (∑ i ∈ s, c i) ^ 2 - ∑ i ∈ s, c i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, sub_mul, one_mul, mul_assoc, coeff_sub,
      coeff_C_mul, show (2 : ℕ) = 1 + 1 from rfl, coeff_X_mul,
      coeff_one_prod_one_sub_C_mul_X]
    calc 2 * ((∏ i ∈ s, (1 - C (c i) * X)).coeff 2 - c a * -∑ i ∈ s, c i)
        = 2 * (∏ i ∈ s, (1 - C (c i) * X)).coeff 2 + 2 * c a * ∑ i ∈ s, c i := by ring
      _ = ((∑ i ∈ s, c i) ^ 2 - ∑ i ∈ s, c i ^ 2) + 2 * c a * ∑ i ∈ s, c i := by rw [ih]
      _ = (c a + ∑ i ∈ s, c i) ^ 2 - (c a ^ 2 + ∑ i ∈ s, c i ^ 2) := by ring

end PolyProd

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Over any commutative ring, if `A * B = 0`, then
`det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)` for all `s` and `t`. -/
theorem det_one_sub_smul_sub_smul_of_mul_eq_zero {A B : Matrix ι ι R} (hAB : A * B = 0)
    (s t : R) :
    (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det := by
  rw [← det_mul]
  congr 1
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hAB,
    smul_zero, sub_zero]

/-- A permutation never moves exactly one element. -/
private theorem card_moved_ne_one (σ : Equiv.Perm ι) : #{i : ι | σ i ≠ i} ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  have ha_mem : a ∈ univ.filter fun i ↦ σ i ≠ i := by rw [ha]; simp
  have ha_ne : σ a ≠ a := (mem_filter.1 ha_mem).2
  have hσa_ne : σ (σ a) ≠ σ a := fun heq ↦ ha_ne (σ.injective heq)
  have hσa_mem : σ a ∈ univ.filter fun i ↦ σ i ≠ i := mem_filter.2 ⟨mem_univ _, hσa_ne⟩
  rw [ha, mem_singleton] at hσa_mem
  exact ha_ne hσa_mem

/-- A permutation moving exactly two elements is a transposition `Equiv.swap a b`. -/
private theorem eq_swap_of_card_moved_eq_two {σ : Equiv.Perm ι} (h : #{i : ι | σ i ≠ i} = 2) :
    ∃ a b : ι, a ≠ b ∧ σ = Equiv.swap a b := by
  obtain ⟨a, b, hab, hs⟩ := card_eq_two.1 h
  have ha : σ a ≠ a :=
    (mem_filter.1 (show a ∈ univ.filter fun i ↦ σ i ≠ i by rw [hs]; simp)).2
  have hb : σ b ≠ b :=
    (mem_filter.1 (show b ∈ univ.filter fun i ↦ σ i ≠ i by rw [hs]; simp)).2
  have hσa : σ a = b := by
    have hm : σ a ∈ ({a, b} : Finset ι) := by
      rw [← hs]; exact mem_filter.2 ⟨mem_univ _, fun heq ↦ ha (σ.injective heq)⟩
    rcases mem_insert.1 hm with h1 | h2
    · exact (ha h1).elim
    · exact mem_singleton.1 h2
  have hσb : σ b = a := by
    have hm : σ b ∈ ({a, b} : Finset ι) := by
      rw [← hs]; exact mem_filter.2 ⟨mem_univ _, fun heq ↦ hb (σ.injective heq)⟩
    rcases mem_insert.1 hm with h1 | h2
    · exact h1
    · exact (hb (mem_singleton.1 h2)).elim
  refine ⟨a, b, hab, Equiv.ext fun x ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa; simp [hσa]
  by_cases hxb : x = b
  · subst hxb; simp [hσb]
  have hx : x ∉ ({a, b} : Finset ι) := by simp [hxa, hxb]
  rw [← hs, mem_filter] at hx
  push Not at hx
  rw [hx (mem_univ x), Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Every entry `i` moved by `σ` contributes a factor of `X` to the Leibniz term of
`det (1 - X • M)`, so `X ^ k` divides the product whenever `σ` moves at least `k` elements. -/
private theorem X_pow_dvd_leibniz_term (M : Matrix ι ι R) (σ : Equiv.Perm ι) :
    (X : R[X]) ^ #{i : ι | σ i ≠ i} ∣
      ∏ i : ι, (1 - (X : R[X]) • M.map C) (σ i) i := by
  set s := univ.filter fun i : ι ↦ σ i ≠ i
  rw [← prod_filter_mul_prod_filter_not univ (fun i : ι ↦ σ i ≠ i)]
  refine dvd_mul_of_dvd_left ?_ _
  have hcard : (X : R[X]) ^ #s = ∏ _i ∈ s, (X : R[X]) := by rw [prod_const]
  rw [hcard]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
  have hne : σ i ≠ i := (mem_filter.1 hi).2
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, hne, ↓reduceIte, zero_sub]
  exact ⟨-C (M (σ i) i), by ring⟩

/-- Coefficient of `X` in `det (1 - X • M)` is `-M.trace` over any commutative ring. -/
theorem coeff_one_det_one_sub_X_smul (M : Matrix ι ι R) :
    ((1 - (X : R[X]) • M.map C).det).coeff 1 = -M.trace := by
  rw [det_apply, show ∀ f : Equiv.Perm ι → R[X], (∑ σ, f σ).coeff 1 = ∑ σ, (f σ).coeff 1 from
    fun f ↦ map_sum (Polynomial.lcoeff R 1) f univ, sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
      Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, mul_comm (X : R[X])]
    simpa [Matrix.trace, Matrix.diag] using coeff_one_prod_one_sub_C_mul_X univ (fun i ↦ M i i)
  · intro σ _ hσ1
    have hpos : 0 < #{i : ι | σ i ≠ i} := by
      refine card_pos.2 ?_
      by_contra! hemp
      apply hσ1
      ext i
      by_contra hne
      exact Finset.notMem_empty i (hemp ▸ mem_filter.2 ⟨mem_univ i, hne⟩)
    have hge2 : 2 ≤ #{i : ι | σ i ≠ i} := by
      have hne1 := card_moved_ne_one σ
      omega
    have hdvd : (X : R[X]) ^ 2 ∣ ∏ i, (1 - (X : R[X]) • M.map C) (σ i) i :=
      (pow_dvd_pow (X : R[X]) hge2).trans (X_pow_dvd_leibniz_term M σ)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, coeff_X_pow_mul']
  · simp

/-- For a transposition `Equiv.swap a b` (`a ≠ b`), the `X²` coefficient of its Leibniz term in
`det (1 - X • M)` is `-(M b a * M a b)`. -/
private theorem coeff_two_leibniz_swap (M : Matrix ι ι R) {a b : ι} (hab : a ≠ b) :
    ((Equiv.Perm.sign (Equiv.swap a b) : ℤ) •
        ∏ i : ι, (1 - (X : R[X]) • M.map C) (Equiv.swap a b i) i).coeff 2 = -(M b a * M a b) := by
  set t : Finset ι := (univ.erase a).erase b
  have ha_t : a ∉ t := by simp [t]
  have hb_t : b ∉ t := by simp [t]
  have hab_ins : insert a (insert b t) = univ := by
    ext x
    simp only [t, mem_insert, mem_erase, mem_univ, iff_true]
    tauto
  have hprod : ∏ i : ι, (1 - (X : R[X]) • M.map C) (Equiv.swap a b i) i =
      (X : R[X]) ^ 2 * (C (M b a * M a b) * ∏ i ∈ t, (1 - C (M i i) * X)) := by
    rw [← hab_ins, prod_insert (by simp [ha_t, hab]), prod_insert hb_t]
    have hrest : ∏ i ∈ t, (1 - (X : R[X]) • M.map C) (Equiv.swap a b i) i =
        ∏ i ∈ t, (1 - C (M i i) * X) := by
      refine prod_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := (mem_erase.1 (mem_erase.1 hi).2).1
      have hib : i ≠ b := (mem_erase.1 hi).1
      simp only [Equiv.swap_apply_of_ne_of_ne hia hib, Matrix.sub_apply, Matrix.one_apply,
        ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm (X : R[X])]
    rw [hrest]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.sub_apply, Matrix.one_apply,
      hab.symm, hab, ↓reduceIte, zero_sub, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_mul]
    ring
  rw [Equiv.Perm.sign_swap hab, Units.val_neg, Units.val_one, neg_smul, one_smul, coeff_neg,
    hprod, coeff_X_pow_mul, coeff_C_mul, coeff_zero_prod_one_sub_C_mul_X, mul_one]

/-- For distinct `a ≠ b`, the ordered pairs `(x, y)` with `x ≠ y` whose transposition equals
`Equiv.swap a b` are precisely `⟨a, b⟩` and `⟨b, a⟩`. -/
private theorem filter_swap_eq_pair {a b : ι} (hab : a ≠ b) :
    ((univ.sigma fun x : ι ↦ univ.erase x).filter
        fun p ↦ Equiv.swap p.1 p.2 = Equiv.swap a b) = {⟨a, b⟩, ⟨b, a⟩} := by
  ext ⟨x, y⟩
  simp only [mem_filter, mem_sigma, mem_univ, mem_erase, true_and, and_true, mem_insert,
    mem_singleton, Sigma.mk.inj_iff, heq_eq_eq]
  constructor
  · rintro ⟨hyx, hsw⟩
    have hx : Equiv.swap a b x = y := by
      simpa [Equiv.swap_apply_left] using congrArg (fun e ↦ e x) hsw.symm
    have hxm : x ∈ ({a, b} : Finset ι) := by
      by_contra hnot
      simp only [mem_insert, mem_singleton, not_or] at hnot
      rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2] at hx
      exact hyx hx.symm
    rcases mem_insert.1 hxm with rfl | hxb
    · left; exact ⟨rfl, by simpa using hx.symm⟩
    · right
      have rfl_b : x = b := mem_singleton.1 hxb
      subst rfl_b
      exact ⟨rfl, by simpa using hx.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hab.symm, rfl⟩
    · exact ⟨hab, Equiv.swap_comm x y⟩

/-- Summing a function over all ordered pairs `(a, b)` with `a ≠ b` equals twice its sum over all
transpositions (permutations moving exactly two elements). -/
private theorem sum_swap_eq_two_mul_sum_transpositions (f : Equiv.Perm ι → R) :
    ∑ a : ι, ∑ b ∈ univ.erase a, f (Equiv.swap a b) =
      2 * ∑ σ ∈ (univ.filter fun σ : Equiv.Perm ι ↦ #{i : ι | σ i ≠ i} = 2), f σ := by
  have hsig : ∑ a : ι, ∑ b ∈ univ.erase a, f (Equiv.swap a b) =
      ∑ p ∈ univ.sigma (fun a : ι ↦ univ.erase a), f (Equiv.swap p.1 p.2) :=
    sum_sigma' univ (fun a : ι ↦ univ.erase a) fun a b ↦ f (Equiv.swap a b)
  rw [hsig]
  have hmaps : ∀ p ∈ univ.sigma (fun a : ι ↦ univ.erase a),
      Equiv.swap p.1 p.2 ∈ univ.filter fun σ : Equiv.Perm ι ↦ #{i : ι | σ i ≠ i} = 2 := by
    intro p hp
    have hne : p.2 ≠ p.1 := (mem_erase.1 (mem_sigma.1 hp).2).1
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hset : (univ.filter fun i : ι ↦ Equiv.swap p.1 p.2 i ≠ i) = {p.1, p.2} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      by_cases h1 : i = p.1
      · subst h1; simp [hne]
      by_cases h2 : i = p.2
      · subst h2; simp [hne.symm]
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
    rw [hset, card_pair hne.symm]
  rw [← sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine sum_congr rfl fun σ hσ ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := eq_swap_of_card_moved_eq_two (mem_filter.1 hσ).2
  rw [filter_swap_eq_pair hab, sum_pair (by intro h; exact hab (congrArg Sigma.fst h)),
    Equiv.swap_comm b a]
  ring

/-- Twice the `X²` coefficient of `det (1 - X • M)` is `(M.trace) ^ 2 - (M ^ 2).trace` over any
commutative ring. -/
theorem two_mul_coeff_two_det_one_sub_X_smul (M : Matrix ι ι R) :
    2 * ((1 - (X : R[X]) • M.map C).det).coeff 2 = M.trace ^ 2 - (M ^ 2).trace := by
  set f : Equiv.Perm ι → R := fun σ ↦
    ((Equiv.Perm.sign σ : ℤ) • ∏ i : ι, (1 - (X : R[X]) • M.map C) (σ i) i).coeff 2
  have hdet : ((1 - (X : R[X]) • M.map C).det).coeff 2 = ∑ σ : Equiv.Perm ι, f σ := by
    rw [det_apply]
    exact map_sum (Polynomial.lcoeff R 2) _ univ
  set S2 : Finset (Equiv.Perm ι) := univ.filter fun σ ↦ #{i : ι | σ i ≠ i} = 2
  have hsum : ∑ σ : Equiv.Perm ι, f σ = f 1 + ∑ σ ∈ S2, f σ := by
    rw [← sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm ι ↦ #{i : ι | σ i ≠ i} = 2),
      add_comm]
    congr 1
    refine sum_eq_single (1 : Equiv.Perm ι) (fun σ hσ hσ1 ↦ ?_) (by simp)
    have hne2 : #{i : ι | σ i ≠ i} ≠ 2 := (mem_filter.1 hσ).2
    have hne1 := card_moved_ne_one σ
    have hne0 : #{i : ι | σ i ≠ i} ≠ 0 := fun h0 ↦ hσ1 <| Equiv.ext fun i ↦ by
      by_contra hne
      exact Finset.notMem_empty i (card_eq_zero.1 h0 ▸ mem_filter.2 ⟨mem_univ i, hne⟩)
    obtain ⟨q, hq⟩ := (pow_dvd_pow (X : R[X]) (show 3 ≤ #{i : ι | σ i ≠ i} by omega)).trans
      (X_pow_dvd_leibniz_term M σ)
    dsimp only [f]
    rw [hq]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, coeff_X_pow_mul']
  have hf1 : 2 * f 1 = M.trace ^ 2 - ∑ i : ι, M i i ^ 2 := by
    simp only [f, Equiv.Perm.sign_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq,
      Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, mul_comm (X : R[X])]
    simpa [Matrix.trace, Matrix.diag] using
      two_mul_coeff_two_prod_one_sub_C_mul_X univ (fun i ↦ M i i)
  have hf2 : 2 * ∑ σ ∈ S2, f σ = -∑ a : ι, ∑ b ∈ univ.erase a, M b a * M a b := by
    rw [← sum_swap_eq_two_mul_sum_transpositions f, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b hb ↦ coeff_two_leibniz_swap M (mem_erase.1 hb).1.symm
  rw [hdet, hsum, mul_add, hf1, hf2]
  have htr2 : (M ^ 2).trace = ∑ a : ι, (M a a ^ 2 + ∑ b ∈ univ.erase a, M b a * M a b) := by
    simp only [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← add_sum_erase univ (fun b ↦ M a b * M b a) (mem_univ a)]
    exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun b _ ↦ mul_comm _ _)
  rw [htr2, sum_add_distrib]
  ring

end CommRing

section Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For real symmetric matrices `A` and `B`, `2 * tr (A² * B²) + tr (A * B * A * B) ≥ 0`, with
equality if and only if `A * B = 0`. -/
theorem trace_mul_sq_add_trace_sq_eq_zero_iff {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    2 * (A ^ 2 * B ^ 2).trace + (A * B * A * B).trace = 0 ↔ A * B = 0 := by
  have hAT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hBT : Bᵀ = B := by simpa [conjTranspose_eq_transpose_of_trivial] using hB.eq
  set G : Matrix ι ι ℝ := A * B
  have hGT : Gᵀ = B * A := by simp [G, transpose_mul, hAT, hBT]
  have h1 : (A ^ 2 * B ^ 2).trace = (G * Gᵀ).trace := by
    calc (A ^ 2 * B ^ 2).trace = (A * (A * B * B)).trace := by simp [sq, Matrix.mul_assoc]
      _ = ((A * B * B) * A).trace := trace_mul_comm _ _
      _ = (G * Gᵀ).trace := by simp [G, hGT, Matrix.mul_assoc]
  have h2 : (A * B * A * B).trace = (G * G).trace := by simp [G, Matrix.mul_assoc]
  have hsum1 : (G * Gᵀ).trace = ∑ i, ∑ j, G i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hsum2 : ((G + Gᵀ) * (G + Gᵀ)).trace = ∑ i, ∑ j, (G i j + G j i) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
      Matrix.transpose_apply]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  have hdecomp : 2 * (G * Gᵀ).trace + (G * G).trace =
      (G * Gᵀ).trace + 2⁻¹ * ((G + Gᵀ) * (G + Gᵀ)).trace := by
    have hexp : ((G + Gᵀ) * (G + Gᵀ)).trace =
        (G * G).trace + (G * Gᵀ).trace + (Gᵀ * G).trace + (Gᵀ * Gᵀ).trace := by
      simp only [mul_add, add_mul, trace_add]
      ring
    have hGGt : (Gᵀ * G).trace = (G * Gᵀ).trace := trace_mul_comm Gᵀ G
    have hGtGt : (Gᵀ * Gᵀ).trace = (G * G).trace := by
      rw [← transpose_mul, trace_transpose]
    rw [hexp, hGGt, hGtGt]
    ring
  rw [h1, h2, hdecomp, hsum1, hsum2]
  constructor
  · intro h0
    have hnonneg1 : 0 ≤ ∑ i, ∑ j, G i j ^ 2 :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnonneg2 : 0 ≤ 2⁻¹ * ∑ i, ∑ j, (G i j + G j i) ^ 2 :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq0 : ∑ i, ∑ j, G i j ^ 2 = 0 := by linarith
    ext i j
    have hi : ∑ j, G i j ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).1 hsq0 i
        (mem_univ i)
    have hij : G i j ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hi j (mem_univ j)
    exact sq_eq_zero_iff.1 hij
  · intro hG
    simp [G, hG]

/-- If `(1 - s • X).det = (1 - s • Y).det` holds for all `s` in a neighbourhood of `0`, then
`X` and `Y` have the same trace and the same trace of squares. -/
private theorem trace_sq_eq_of_eventually_det_eq {X Y : Matrix ι ι ℝ}
    (h : ∀ᶠ s : ℝ in 𝓝 0, (1 - s • X).det = (1 - s • Y).det) :
    (X ^ 2).trace = (Y ^ 2).trace := by
  set p : ℝ[X] := (1 - (Polynomial.X : ℝ[X]) • X.map C).det
  set q : ℝ[X] := (1 - (Polynomial.X : ℝ[X]) • Y.map C).det
  have hpq_eval : ∀ᶠ s : ℝ in 𝓝 0, (p - q).eval s = 0 := by
    refine h.mono fun s hs ↦ ?_
    simp only [eval_sub, p, q]
    have hev (M : Matrix ι ι ℝ) :
        ((1 - (Polynomial.X : ℝ[X]) • M.map C).det).eval s = (1 - s • M).det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j <;> simp [Matrix.smul_apply, hij] <;> ring
    rw [hev X, hev Y, hs, sub_self]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpq_eval
  have hinf : ({s : ℝ | (p - q).IsRoot s}).Infinite := by
    refine (Set.Ioo_infinite (show (-ε : ℝ) < ε by linarith)).mono fun s hs ↦ ?_
    exact hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)
  have hpq : p = q := sub_eq_zero.1 (Polynomial.eq_zero_of_infinite_isRoot _ hinf)
  have htr1 : X.trace = Y.trace := by
    have h1 := congrArg (fun r : ℝ[X] ↦ r.coeff 1) hpq
    simp only [p, q, coeff_one_det_one_sub_X_smul, neg_inj] at h1
    exact h1
  have h2 := congrArg (fun r : ℝ[X] ↦ 2 * r.coeff 2) hpq
  simp only [p, q, two_mul_coeff_two_det_one_sub_X_smul, htr1] at h2
  linarith

/-- Near `0`, `(1 - t • B)` is invertible and its inverse `R t = (1 - t • B)⁻¹` satisfies the
third-order Neumann expansion `R t = 1 + t • B + t² • B² + t³ • (B³ * R t)` with `R t → 1`. -/
private theorem eventually_inv_one_sub_smul (B : Matrix ι ι ℝ) :
    (∀ᶠ t : ℝ in 𝓝 0, IsUnit (1 - t • B).det ∧
        (1 - t • B)⁻¹ = 1 + t • B + t ^ 2 • B ^ 2 + t ^ 3 • (B ^ 3 * (1 - t • B)⁻¹)) ∧
      Tendsto (fun t : ℝ ↦ (1 - t • B)⁻¹) (𝓝 0) (𝓝 1) := by
  have hcont_mat : Continuous fun t : ℝ ↦ (1 : Matrix ι ι ℝ) - t • B :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hcont_det : Continuous fun t : ℝ ↦ (1 - t • B).det := hcont_mat.matrix_det
  have hdet0 : ((1 : Matrix ι ι ℝ) - (0 : ℝ) • B).det ≠ 0 := by simp
  have hne : ∀ᶠ t : ℝ in 𝓝 0, (1 - t • B).det ≠ 0 :=
    hcont_det.continuousAt.eventually_ne hdet0
  have hcont_adj : Continuous fun t : ℝ ↦ (1 - t • B).adjugate := hcont_mat.matrix_adjugate
  have htend : Tendsto (fun t : ℝ ↦ (1 - t • B)⁻¹) (𝓝 0) (𝓝 1) := by
    have hinv_eq (t : ℝ) : (1 - t • B)⁻¹ = (1 - t • B).det⁻¹ • (1 - t • B).adjugate := by
      rw [inv_def, Ring.inverse_eq_inv']
    simp_rw [hinv_eq]
    have h1 : Tendsto (fun t : ℝ ↦ (1 - t • B).det⁻¹) (𝓝 0) (𝓝 (1 : ℝ)) := by
      simpa using (hcont_det.tendsto 0).inv₀ hdet0
    have h2 : Tendsto (fun t : ℝ ↦ (1 - t • B).adjugate) (𝓝 0) (𝓝 (1 : Matrix ι ι ℝ)) := by
      simpa using hcont_adj.tendsto 0
    simpa using h1.smul h2
  refine ⟨hne.mono fun t ht ↦ ?_, htend⟩
  have hu : IsUnit (1 - t • B).det := isUnit_iff_ne_zero.2 ht
  refine ⟨hu, ?_⟩
  set R := (1 - t • B)⁻¹
  have hR : (1 - t • B) * R = 1 := mul_nonsing_inv _ hu
  have hstep : R = 1 + t • (B * R) := by
    have := congrArg (fun M ↦ M + t • (B * R)) hR
    simpa [sub_mul, one_mul, smul_mul_assoc, add_comm] using this
  calc R = 1 + t • (B * R) := hstep
    _ = 1 + t • (B * (1 + t • (B * R))) := by conv_lhs => rw [hstep]
    _ = 1 + t • B + t ^ 2 • (B ^ 2 * R) := by
        simp [mul_add, smul_add, smul_smul, sq, Matrix.mul_assoc]; abel
    _ = 1 + t • B + t ^ 2 • (B ^ 2 * (1 + t • (B * R))) := by conv_lhs => rw [hstep]
    _ = 1 + t • B + t ^ 2 • B ^ 2 + t ^ 3 • (B ^ 3 * R) := by
        simp [mul_add, smul_add, smul_smul, pow_succ, Matrix.mul_assoc]; abel

/-- Algebraic expansion of `tr ((R * A) ^ 2) - tr (A ^ 2)` when
`R = 1 + t • B + t² • B² + t³ • (B³ * R)`. -/
private theorem trace_sq_neumann_expand (A B R : Matrix ι ι ℝ) (t : ℝ)
    (hR : R = 1 + t • B + t ^ 2 • B ^ 2 + t ^ 3 • (B ^ 3 * R)) :
    ∃ r : ℝ,
      ((R * A) ^ 2).trace - (A ^ 2).trace =
        t * (2 * (A ^ 2 * B).trace) +
          t ^ 2 * (2 * (A ^ 2 * B ^ 2).trace + (A * B * A * B).trace) +
          t ^ 3 * r ∧
      r = (2 * (B ^ 3 * R * A ^ 2).trace + 2 * (B * A * B ^ 2 * A).trace) +
        t * (2 * (B * A * B ^ 3 * R * A).trace + ((B ^ 2 * A) ^ 2).trace) +
        t ^ 2 * (2 * (B ^ 2 * A * B ^ 3 * R * A).trace) +
        t ^ 3 * ((B ^ 3 * R * A) ^ 2).trace := by
  refine ⟨_, ?_, rfl⟩
  set U := B ^ 3 * R
  have hRA : R * A = A + t • (B * A) + t ^ 2 • (B ^ 2 * A) + t ^ 3 • (U * A) := by
    rw [hR]; simp only [add_mul, one_mul, smul_mul_assoc, U]
  have h1 : (A * (B * A)).trace = (A ^ 2 * B).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (A * B) A, ← Matrix.mul_assoc, sq]
  have h2 : ((B * A) * A).trace = (A ^ 2 * B).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm B (A * A), sq]
  have h3 : (A * (B ^ 2 * A)).trace = (A ^ 2 * B ^ 2).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (A * B ^ 2) A, ← Matrix.mul_assoc, ← sq]
  have h4 : ((B ^ 2 * A) * A).trace = (A ^ 2 * B ^ 2).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm (B ^ 2) (A * A), ← sq]
  have h5 : ((B * A) * (B * A)).trace = (A * B * A * B).trace := by
    rw [show (B * A) * (B * A) = B * (A * B * A) by simp [Matrix.mul_assoc],
      trace_mul_comm B (A * B * A)]
  have h6 : (A * (U * A)).trace = (U * A ^ 2).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (A * U) A, ← Matrix.mul_assoc,
      trace_mul_comm (A * A) U, ← sq]
  have h7 : ((U * A) * A).trace = (U * A ^ 2).trace := by rw [Matrix.mul_assoc, ← sq]
  have h8 : ((B ^ 2 * A) * (B * A)).trace = (B * A * B ^ 2 * A).trace := by
    rw [trace_mul_comm (B ^ 2 * A) (B * A)]; simp only [Matrix.mul_assoc]
  have h9 : ((U * A) * (B * A)).trace = (B * A * U * A).trace := by
    rw [trace_mul_comm (U * A) (B * A)]; simp only [Matrix.mul_assoc]
  have h10 : ((U * A) * (B ^ 2 * A)).trace = (B ^ 2 * A * U * A).trace := by
    rw [trace_mul_comm (U * A) (B ^ 2 * A)]; simp only [Matrix.mul_assoc]
  have h8' : ((B * A) * (B ^ 2 * A)).trace = (B * A * B ^ 2 * A).trace := by
    simp only [Matrix.mul_assoc]
  have h9' : ((B * A) * (U * A)).trace = (B * A * U * A).trace := by simp only [Matrix.mul_assoc]
  have h10' : ((B ^ 2 * A) * (U * A)).trace = (B ^ 2 * A * U * A).trace := by
    simp only [Matrix.mul_assoc]
  have hsq1 : ((B ^ 2 * A) * (B ^ 2 * A)).trace = ((B ^ 2 * A) ^ 2).trace := by rw [← sq]
  have hsq2 : ((U * A) * (U * A)).trace = ((U * A) ^ 2).trace := by rw [← sq]
  have hAA : (A * A).trace = (A ^ 2).trace := by rw [← sq]
  conv_lhs => rw [sq, hRA]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul, smul_eq_mul,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h8', h9', h10', hsq1, hsq2, hAA]
  simp only [U, Matrix.mul_assoc]
  ring

/-- Extracting the first- and second-order coefficients from `t * a + t² * b + t³ * r t = 0` near
`0` when `r` has a finite limit at `0`. -/
private theorem eq_zero_of_cubic_remainder {a b : ℝ} {r : ℝ → ℝ} {L : ℝ}
    (h0 : ∀ᶠ t : ℝ in 𝓝 0, t * a + t ^ 2 * b + t ^ 3 * r t = 0)
    (hr : Tendsto r (𝓝 0) (𝓝 L)) : a = 0 ∧ b = 0 := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : ∀ᶠ t : ℝ in 𝓝[≠] 0, a + t * b + t ^ 2 * r t = 0 := by
    rw [eventually_nhdsWithin_iff]
    refine h0.mono fun t ht hne ↦ ?_
    have : t * (a + t * b + t ^ 2 * r t) = 0 := by linear_combination ht
    exact (mul_eq_zero.1 this).resolve_left hne
  have ha : a = 0 := by
    have htend : Tendsto (fun t : ℝ ↦ a + t * b + t ^ 2 * r t) (𝓝[≠] 0) (𝓝 a) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * b) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hid.mul tendsto_const_nhds
      have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 * r t) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hid.pow 2).mul (hr.mono_left nhdsWithin_le_nhds)
      simpa using (tendsto_const_nhds.add h1).add h2
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hlin.mono fun _ h ↦ h.symm))
  have hquad : ∀ᶠ t : ℝ in 𝓝[≠] 0, b + t * r t = 0 := by
    rw [eventually_nhdsWithin_iff]
    refine (eventually_nhdsWithin_iff.1 hlin).mono fun t ht hne ↦ ?_
    have h1 := ht hne
    have : t * (b + t * r t) = 0 := by rw [ha, zero_add] at h1; linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left hne
  have hb : b = 0 := by
    have htend : Tendsto (fun t : ℝ ↦ b + t * r t) (𝓝[≠] 0) (𝓝 b) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * r t) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hid.mul (hr.mono_left nhdsWithin_le_nhds)
      simpa using tendsto_const_nhds.add h1
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hquad.mono fun _ h ↦ h.symm))
  exact ⟨ha, hb⟩

/-- Continuity at `0` of the cubic remainder term in the Neumann expansion of
`tr (((1 - t • B)⁻¹ * A) ^ 2)`. -/
private theorem continuousAt_neumann_remainder (A B : Matrix ι ι ℝ)
    {R : ℝ → Matrix ι ι ℝ} (hR : ContinuousAt R 0) :
    ContinuousAt
      (fun t : ℝ ↦
        (2 * (B ^ 3 * R t * A ^ 2).trace + 2 * (B * A * B ^ 2 * A).trace) +
          t * (2 * (B * A * B ^ 3 * R t * A).trace + ((B ^ 2 * A) ^ 2).trace) +
          t ^ 2 * (2 * (B ^ 2 * A * B ^ 3 * R t * A).trace) +
          t ^ 3 * ((B ^ 3 * R t * A) ^ 2).trace) 0 := by
  have htr (g : Matrix ι ι ℝ → Matrix ι ι ℝ) (hg : Continuous g) :
      ContinuousAt (fun t ↦ (g (R t)).trace) 0 :=
    hg.matrix_trace.continuousAt.comp hR
  have hc1 := htr (fun M ↦ B ^ 3 * M * A ^ 2)
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hc2 := htr (fun M ↦ B * A * B ^ 3 * M * A)
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hc3 := htr (fun M ↦ B ^ 2 * A * B ^ 3 * M * A)
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hc4 := htr (fun M ↦ (B ^ 3 * M * A) ^ 2)
    (((continuous_const.mul continuous_id).mul continuous_const).pow 2)
  exact ((((continuousAt_const.mul hc1).add continuousAt_const).add
    (continuousAt_id.mul ((continuousAt_const.mul hc2).add continuousAt_const))).add
    ((continuousAt_id.pow 2).mul (continuousAt_const.mul hc3))).add
    ((continuousAt_id.pow 3).mul hc4)

/-- **The Craig–Sakamoto–Matusita theorem.** For real symmetric matrices `A` and `B`, the
determinant identity `det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)` holds on a
neighbourhood of `(0, 0)` if and only if `A * B = 0`. -/
theorem eventually_det_eq_mul_det_iff_mul_eq_zero {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∀ᶠ st : ℝ × ℝ in 𝓝 (0, 0),
        (1 - st.1 • A - st.2 • B).det = (1 - st.1 • A).det * (1 - st.2 • B).det) ↔
      A * B = 0 := by
  refine ⟨fun hdet ↦ ?_, fun hAB ↦ Eventually.of_forall fun st ↦
    det_one_sub_smul_sub_smul_of_mul_eq_zero hAB st.1 st.2⟩
  rw [nhds_prod_eq] at hdet
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.1 hdet
  obtain ⟨hinv, htend⟩ := eventually_inv_one_sub_smul B
  have htr : ∀ᶠ t : ℝ in 𝓝 0, (((1 - t • B)⁻¹ * A) ^ 2).trace = (A ^ 2).trace := by
    refine (hV.and hinv).mono fun t ⟨htV, hu, _⟩ ↦ ?_
    refine trace_sq_eq_of_eventually_det_eq (hU.mono fun s hsU ↦ ?_)
    have hmul : (1 - t • B) * (1 - s • ((1 - t • B)⁻¹ * A)) = 1 - s • A - t • B := by
      rw [mul_sub, mul_one, mul_smul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, one_mul]
      abel
    have h1 := congrArg Matrix.det hmul
    rw [det_mul, hUV hsU htV] at h1
    exact mul_left_cancel₀ hu.ne_zero (by linear_combination h1)
  set R : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t • B)⁻¹
  set r : ℝ → ℝ := fun t ↦
    (2 * (B ^ 3 * R t * A ^ 2).trace + 2 * (B * A * B ^ 2 * A).trace) +
      t * (2 * (B * A * B ^ 3 * R t * A).trace + ((B ^ 2 * A) ^ 2).trace) +
      t ^ 2 * (2 * (B ^ 2 * A * B ^ 3 * R t * A).trace) +
      t ^ 3 * ((B ^ 3 * R t * A) ^ 2).trace
  have hcube : ∀ᶠ t : ℝ in 𝓝 0,
      t * (2 * (A ^ 2 * B).trace) +
        t ^ 2 * (2 * (A ^ 2 * B ^ 2).trace + (A * B * A * B).trace) + t ^ 3 * r t = 0 := by
    refine (htr.and hinv).mono fun t ⟨ht_tr, _, hR⟩ ↦ ?_
    obtain ⟨r', hr', rfl⟩ := trace_sq_neumann_expand A B (R t) t hR
    have : (((R t * A) ^ 2).trace - (A ^ 2).trace) = 0 := sub_eq_zero.2 ht_tr
    linarith
  have hr_tend : Tendsto r (𝓝 0) (𝓝 (r 0)) :=
    continuousAt_neumann_remainder A B (by simpa [ContinuousAt, R] using htend)
  exact (trace_mul_sq_add_trace_sq_eq_zero_iff hA hB).1 (eq_zero_of_cubic_remainder hcube hr_tend).2

end Real

end Matrix
