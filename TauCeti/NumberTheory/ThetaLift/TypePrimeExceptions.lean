/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Data.ZMod.RootsOfUnity
import TauCeti.Data.ZMod.OrderOf

/-!
# Disjoint exceptional sets for type primes

The exceptional set at `g` consists of `g` itself and the primes whose primary part in some
`g ^ e - 1` is large compared with `g ^ e`. The construction is that of L. Alpöge,
`Formalism.CyclotomicNorms.Exc`. The count of incompatible partners permits two type primes to be
chosen with disjoint exceptional sets from a sufficiently large supply in a dyadic interval.
-/

public section

open Finset

namespace TauCeti

/-- The contribution of the single exponent `e` to the exceptional set at `g`. -/
private def typePrimeExceptionsAt (g e : ℕ) : Finset ℕ :=
  (g ^ e - 1).primeFactors.filter fun p ↦ g ^ e < (p ^ (g ^ e - 1).factorization p) ^ 4

/-- The exceptional set for the type prime `g` with exponent cutoff `N`. -/
def typePrimeExceptions (N g : ℕ) : Finset ℕ :=
  insert g ((Icc 1 N).biUnion (typePrimeExceptionsAt g))

/-- Membership in the exceptional set means being the type prime or having a large primary
part in one of the specified powers minus one. -/
@[simp] theorem mem_typePrimeExceptions {N g p : ℕ} : p ∈ typePrimeExceptions N g ↔
    p = g ∨ ∃ e ∈ Icc 1 N, p ∈ (g ^ e - 1).primeFactors ∧
      g ^ e < (p ^ (g ^ e - 1).factorization p) ^ 4 := by
  simp [typePrimeExceptions, typePrimeExceptionsAt]

/-- Outside the exceptional set with a positive exponent cutoff, the `ℓ`-primary part of `g - 1`
is at most the fourth root of a positive `g`: this is the test at the exponent `1`. -/
theorem ordProj_sub_one_pow_four_le_of_notMem_typePrimeExceptions {N g ℓ : ℕ} (hg : 0 < g)
    (hN : 0 < N) (hℓ : ℓ ∉ typePrimeExceptions N g) : ordProj[ℓ] (g - 1) ^ 4 ≤ g := by
  by_contra! hgt
  have hmem : ℓ ∈ (g - 1).primeFactors := by
    by_contra hnot
    have hzero : (g - 1).factorization ℓ = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hnot)
    simp only [hzero, pow_zero, one_pow] at hgt
    omega
  exact hℓ (mem_typePrimeExceptions.mpr (Or.inr ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩,
    by simpa using hmem, by simpa using hgt⟩))

/-- For a fixed power, at most three distinct prime factors have primary part greater than
its fourth root. -/
private theorem card_typePrimeExceptionsAt_le (g e : ℕ) :
    (typePrimeExceptionsAt g e).card ≤ 3 := by
  unfold typePrimeExceptionsAt
  let n := g ^ e - 1
  let f (p : ℕ) := p ^ n.factorization p
  let s := n.primeFactors.filter fun p ↦ g ^ e < f p ^ 4
  by_contra! h
  have hs : 4 ≤ s.card := h
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < s.card by omega)
  have hn : n ≠ 0 := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.2
  have hle : g ^ e + 1 ≤ (∏ p ∈ s, f p) := by
    -- Compare fourth powers of the product: all factors exceed the same threshold.
    have hprod := Finset.pow_card_le_prod s (fun p ↦ f p ^ 4) (g ^ e + 1)
      (fun p hp ↦ (mem_filter.mp hp).2)
    rw [Finset.prod_pow] at hprod
    apply (Nat.pow_le_pow_iff_left (by decide : (4 : ℕ) ≠ 0)).mp
    exact (Nat.pow_le_pow_right (by positivity) hs).trans hprod
  have hprod : (∏ p ∈ s, f p) ≤ n := by
    calc
      (∏ p ∈ s, f p) ≤ ∏ p ∈ n.primeFactors, f p :=
        prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ ↦
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  omega

/-- The exceptional set contains at most three primes per exponent, plus its type prime. -/
theorem card_typePrimeExceptions_le (N g : ℕ) : (typePrimeExceptions N g).card ≤ 3 * N + 1 := by
  unfold typePrimeExceptions
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_biUnion_le.trans ?_) 1)
  calc
    _ ≤ ∑ _ ∈ Icc 1 N, 3 := sum_le_sum fun e _ ↦ card_typePrimeExceptionsAt_le g e
    _ = 3 * N := by simp [Nat.card_Icc, mul_comm]

/-- The interval `[⌈Y⌉, ⌊2Y⌋]` has length at most `Y`, so dividing its length by a modulus
`q ≥ Y^(1/4)` leaves at most `Y^(3/4)`. -/
private theorem dyadic_length_div_le_rpow {Y : ℝ} (hY : 1 ≤ Y) {q : ℕ}
    (hq : Y ^ (1 / 4 : ℝ) ≤ q) : (((⌊2 * Y⌋₊ - ⌈Y⌉₊) / q : ℕ) : ℝ) ≤ Y ^ (3 / 4 : ℝ) := by
  have hdiv := Nat.div_mul_le_self (⌊2 * Y⌋₊ - ⌈Y⌉₊) q
  have hlength : ((⌊2 * Y⌋₊ - ⌈Y⌉₊ : ℕ) : ℝ) ≤ Y := by
    by_cases h : ⌈Y⌉₊ ≤ ⌊2 * Y⌋₊
    · rw [Nat.cast_sub h]
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Y), Nat.le_ceil (a := Y)]
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h), show 0 ≤ Y by linarith]
  have hcast : (((⌊2 * Y⌋₊ - ⌈Y⌉₊) / q : ℕ) : ℝ) * (q : ℝ) ≤
      (↑(⌊2 * Y⌋₊ - ⌈Y⌉₊ : ℕ) : ℝ) := by exact_mod_cast hdiv
  apply le_of_mul_le_mul_right ?_ (by positivity : 0 < Y ^ (1 / 4 : ℝ))
  rw [← Real.rpow_add (by positivity), show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans (hcast.trans hlength)

/-- At a given exponent, a fixed prime can be exceptional for only a bounded number of bases
in the dyadic interval. The root count is taken modulo a single prime power for all bases. -/
private theorem card_filter_mem_typePrimeExceptionsAt_le {Y : ℝ} (hY : 1 ≤ Y) (p e : ℕ) :
    (((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun g ↦ p ∈ typePrimeExceptionsAt g e).card : ℝ) ≤
      2 * e * (Y ^ (3 / 4 : ℝ) + 1) := by
  classical
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [typePrimeExceptionsAt]
  by_cases hnp : ¬ p.Prime
  · simpa [typePrimeExceptionsAt, Nat.mem_primeFactors, hnp] using
      (show (0 : ℝ) ≤ 2 * e * (Y ^ (3 / 4 : ℝ) + 1) by positivity)
  have hp := not_not.mp hnp
  -- Take the least power `p ^ a` above the fourth root of `Y ^ e`. Every exceptional base is
  -- then an `e`-th root of unity modulo `p ^ a`, and each root accounts for at most
  -- `Y^(3/4) + 1` bases of the interval.
  have hex : ∃ a : ℕ, Y ^ e < ((p ^ a : ℕ) : ℝ) ^ 4 := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (Y ^ e) (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
    refine ⟨a, ha.trans_le ?_⟩
    push_cast
    exact le_self_pow₀ (one_le_pow₀ (by exact_mod_cast hp.one_lt.le)) (by decide)
  let a := Nat.find hex
  have ha : Y ^ e < ((p ^ a : ℕ) : ℝ) ^ 4 := Nat.find_spec hex
  have hmod : Y ^ (1 / 4 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by
    have hy : Y ≤ Y ^ e := le_self_pow₀ hY he.ne'
    have hroot : Y ^ (4 : ℝ)⁻¹ < ((p ^ a : ℕ) : ℝ) :=
      (Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num)).2 (by
        simpa only [Real.rpow_ofNat] using hy.trans_lt ha)
    simpa only [one_div] using hroot.le
  have hf : ((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun g ↦ p ∈ typePrimeExceptionsAt g e) ⊆
      (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun g : ℕ ↦ (g : ZMod (p ^ a)) ^ e = 1 := by
    intro g hg
    obtain ⟨hi, hmem⟩ := mem_filter.mp hg
    obtain ⟨hn, hbig⟩ := mem_filter.mp hmem
    have hgY : Y ≤ g := (Nat.le_ceil (a := Y)).trans (by exact_mod_cast (mem_Icc.mp hi).1)
    have hmin : a ≤ (g ^ e - 1).factorization p := Nat.find_min' hex
      ((pow_le_pow_left₀ (by positivity : 0 ≤ Y) hgY _).trans_lt (by exact_mod_cast hbig))
    have hdvd := (hp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp hn).2.2).mpr hmin
    have hg : 0 < g := by exact_mod_cast (show 0 < Y by positivity).trans_le hgY
    exact mem_filter.mpr ⟨hi, orderOf_dvd_iff_pow_eq_one.mp
      ((ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hg e).mp hdvd)⟩
  have hc := (card_le_card hf).trans (ZMod.card_Icc_filter_pow_eq_one_le (m := p ^ a) he.ne')
  have hd := dyadic_length_div_le_rpow hY hmod
  refine (Nat.cast_le.mpr (hc.trans (Nat.mul_le_mul_right _
    (ZMod.card_rootsOfUnity_prime_pow_le hp he)))).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add_left hd 1) (by positivity)

/-- For a fixed prime or integer `p`, at most `1 + 2 * N² * (Y^(3/4) + 1)` bases in
`[Y, 2Y]` have `p` in their exceptional set. -/
private theorem card_filter_mem_typePrimeExceptions_le {Y : ℝ} (hY : 1 ≤ Y) (N p : ℕ) :
    (((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun g ↦ p ∈ typePrimeExceptions N g).card : ℝ) ≤
      1 + 2 * (N : ℝ) ^ 2 * (Y ^ (3 / 4 : ℝ) + 1) := by
  let t := Icc ⌈Y⌉₊ ⌊2 * Y⌋₊
  let s (e : ℕ) := t.filter fun g ↦ p ∈ typePrimeExceptionsAt g e
  have hsub : (t.filter fun g ↦ p ∈ typePrimeExceptions N g) ⊆
      insert p ((Icc 1 N).biUnion s) := by
    intro g hg
    obtain ⟨ht, h⟩ := mem_filter.mp hg
    rcases mem_typePrimeExceptions.mp h with rfl | ⟨e, he, hpart⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨e, he, mem_filter.mpr ⟨ht, mem_filter.mpr hpart⟩⟩)
  have hs (e : ℕ) (he : e ∈ Icc 1 N) : (#(s e) : ℝ) ≤ 2 * N * (Y ^ (3 / 4 : ℝ) + 1) := by
    refine (card_filter_mem_typePrimeExceptionsAt_le hY p e).trans ?_
    gcongr
    exact_mod_cast (mem_Icc.mp he).2
  have hc := (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_biUnion_le 1))
  calc
    _ ≤ (∑ e ∈ Icc 1 N, (#(s e) : ℝ)) + 1 := by exact_mod_cast hc
    _ ≤ (∑ _ ∈ Icc 1 N, (2 * N * (Y ^ (3 / 4 : ℝ) + 1))) + 1 :=
      add_le_add_left (sum_le_sum hs) _
    _ = _ := by simp [Nat.card_Icc]; ring

/-- In `[Y, 2Y]`, at most `(3N + 1)(1 + 2N²(Y^(3/4) + 1))` bases have an exceptional
prime in common with a fixed base. The bound includes the fixed base if it lies in the interval. -/
theorem card_filter_not_disjoint_typePrimeExceptions_le {Y : ℝ} (hY : 1 ≤ Y) (N g₀ : ℕ) :
    (((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun g ↦
      ¬ Disjoint (typePrimeExceptions N g₀) (typePrimeExceptions N g)).card : ℝ) ≤
        (3 * (N : ℝ) + 1) * (1 + 2 * (N : ℝ) ^ 2 * (Y ^ (3 / 4 : ℝ) + 1)) := by
  let t := Icc ⌈Y⌉₊ ⌊2 * Y⌋₊
  let s (p : ℕ) := t.filter fun g ↦ p ∈ typePrimeExceptions N g
  have hsub : (t.filter fun g ↦ ¬ Disjoint (typePrimeExceptions N g₀) (typePrimeExceptions N g)) ⊆
      (typePrimeExceptions N g₀).biUnion s := by
    intro g hg
    obtain ⟨ht, hd⟩ := mem_filter.mp hg
    obtain ⟨p, hp₀, hp⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨p, hp₀, mem_filter.mpr ⟨ht, hp⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ p ∈ typePrimeExceptions N g₀, (#(s p) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _ ∈ typePrimeExceptions N g₀, (1 + 2 * (N : ℝ) ^ 2 * (Y ^ (3 / 4 : ℝ) + 1)) :=
      sum_le_sum fun p _ ↦ card_filter_mem_typePrimeExceptions_le hY N p
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_typePrimeExceptions_le N g₀)
        (by positivity)

/-- A supply of at least `Y^(9/10)` candidates in `[Y, 2Y]` contains two distinct bases with
disjoint type-prime exceptional sets outside any list of fewer than `Y^(9/10) / 2` exclusions,
provided `1 ≤ Y`, `0 < N` and `20 * N³ < Y^(3/20)`. In particular, a supply of primes gives two
such primes. -/
theorem exists_disjoint_typePrimeExceptions {Y : ℝ} (hY : 1 ≤ Y) {N : ℕ} (hN : 0 < N)
    {S avoid : Finset ℕ} (hS : S ⊆ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊) (hcard : Y ^ (9 / 10 : ℝ) ≤ (#S : ℝ))
    (havoid : (#avoid : ℝ) < Y ^ (9 / 10 : ℝ) / 2) (hsize : 20 * (N : ℝ) ^ 3 < Y ^ (3 / 20 : ℝ)) :
    ∃ g₀ ∈ S \ avoid, ∃ g₁ ∈ S \ avoid,
      g₀ ≠ g₁ ∧ Disjoint (typePrimeExceptions N g₀) (typePrimeExceptions N g₁) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hn
  have hn3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hn
  have hlarge : (20 : ℝ) ≤ Y ^ (3 / 4 : ℝ) := calc
    _ ≤ 20 * (N : ℝ) ^ 3 := by linarith
    _ ≤ Y ^ (3 / 20 : ℝ) := hsize.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hbound : (3 * (N : ℝ) + 1) * (1 + 2 * (N : ℝ) ^ 2 * (Y ^ (3 / 4 : ℝ) + 1)) <
      Y ^ (9 / 10 : ℝ) / 2 := by
    have h₁ : 3 * (N : ℝ) + 1 ≤ 4 * N := by linarith
    have h₂ : 1 + 2 * (N : ℝ) ^ 2 * (Y ^ (3 / 4 : ℝ) + 1) ≤
        (5 / 2) * (N : ℝ) ^ 2 * Y ^ (3 / 4 : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (sub_nonneg.mpr hn2)]
    calc
      _ ≤ (4 * N) * ((5 / 2) * (N : ℝ) ^ 2 * Y ^ (3 / 4 : ℝ)) := by gcongr
      _ = (20 * (N : ℝ) ^ 3) * (Y ^ (3 / 4 : ℝ) / 2) := by ring
      _ < Y ^ (3 / 20 : ℝ) * (Y ^ (3 / 4 : ℝ) / 2) := by gcongr
      _ = _ := by rw [← mul_div_assoc, ← Real.rpow_add (by positivity)]; norm_num
  have hpool : Y ^ (9 / 10 : ℝ) / 2 < (#(S \ avoid) : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr (card_le_card_sdiff_add_card (s := S) (t := avoid))
    push_cast at h
    linarith
  have hpos : 0 < (#(S \ avoid) : ℝ) := (by positivity : 0 < Y ^ (9 / 10 : ℝ) / 2).trans hpool
  obtain ⟨g₀, hg₀⟩ := card_pos.mp (show 0 < #(S \ avoid) by exact_mod_cast hpos)
  let bad := (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun g ↦
    ¬ Disjoint (typePrimeExceptions N g₀) (typePrimeExceptions N g)
  have hbad := (card_filter_not_disjoint_typePrimeExceptions_le hY N g₀).trans_lt hbound
  have hbadPool : #bad < #(S \ avoid) := Nat.cast_lt.mp (hbad.trans hpool)
  obtain ⟨g₁, hg₁, hnot⟩ := exists_mem_notMem_of_card_lt_card hbadPool
  have hd : Disjoint (typePrimeExceptions N g₀) (typePrimeExceptions N g₁) :=
    not_not.mp fun hn ↦ hnot (mem_filter.mpr ⟨hS (mem_sdiff.mp hg₁).1, hn⟩)
  refine ⟨g₀, hg₀, g₁, hg₁, ?_, hd⟩
  rintro rfl
  have hm : g₀ ∈ typePrimeExceptions N g₀ := by simp
  exact disjoint_left.mp hd hm hm

end TauCeti
