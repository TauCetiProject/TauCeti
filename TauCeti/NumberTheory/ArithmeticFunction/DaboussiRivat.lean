/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.ArithmeticFunction.EulerProduct

/-!
# The Daboussi–Rivat tail bound for smooth squarefree numbers

Let `f` be a real multiplicative arithmetic function with `0 ≤ f p` for the primes `p ≤ z`.
The squarefree numbers in `Nat.smoothNumbers (z + 1)` are exactly the divisors of
`primorial z`, so the sum of `f n` over them is `∏_{p ≤ z} (1 + f p)`
(`ArithmeticFunction.IsMultiplicative.sum_divisors_primorial`). Rankin's trick with the
weight `(n / y) ^ a` and the convexity of `Real.exp` bound the part of this sum over `n > y`.
Write `S = ∑_{p ≤ z} f p log p / (1 + f p)` and `K t = log t - 1 + t⁻¹`.

## Main results

* `Nat.mem_divisors_primorial`: the divisors of `primorial z` are the squarefree numbers whose
  prime factors are at most `z`.
* `ArithmeticFunction.IsMultiplicative.sum_divisors_primorial_gt_le_div_rpow`: Rankin's bound.
* `ArithmeticFunction.IsMultiplicative.sum_divisors_primorial_gt_le`: for `S ≤ log y`,
  `∑_{n > y} f n ≤ (∏_{p ≤ z} (1 + f p)) * exp (-(log y / log z) * K (log y / S))`.
* `ArithmeticFunction.IsMultiplicative.prod_mul_one_sub_exp_le_sum_divisors_primorial_le`:
  the matching lower bound for the sum over `n ≤ y`.
* `..._of_seven_mul_le`: both bounds with `K 7` in place of `K (log y / S)` when `7 S ≤ log y`,
  using `Real.monotoneOn_log_sub_one_add_inv`.

## References

* H. Daboussi, J. Rivat, *Explicit upper bounds for exponential sums over primes*,
  Math. Comp. 70 (2001), 431–447, Lemma 4.
-/

public section

open Finset

namespace Nat

/-- The divisors of `primorial z` are the squarefree `(z + 1)`-smooth numbers. -/
theorem mem_divisors_primorial {z n : ℕ} :
    n ∈ (primorial z).divisors ↔ Squarefree n ∧ n ∈ smoothNumbers (z + 1) := by
  have hP : primorial z ≠ 0 := (primorial_pos z).ne'
  constructor
  · intro h
    have hd := dvd_of_mem_divisors h
    refine ⟨Squarefree.squarefree_of_dvd hd (squarefree_primorial z), ?_⟩
    rw [mem_smoothNumbers]
    refine ⟨(pos_of_mem_divisors h).ne', fun p hp ↦ ?_⟩
    have hp' : p ∈ (primorial z).primeFactors :=
      mem_primeFactors.2 ⟨prime_of_mem_primeFactorsList hp,
        (dvd_of_mem_primeFactorsList hp).trans hd, hP⟩
    rw [primeFactors_primorial, mem_primesLE] at hp'
    exact Nat.lt_succ_of_le hp'.1
  · rintro ⟨hsq, hsm⟩
    refine mem_divisors.2 ⟨?_, hP⟩
    have hsub : n.primeFactors ⊆ primesLE z := fun p hp ↦ by
      rw [mem_smoothNumbers] at hsm
      exact mem_primesLE.2 ⟨Nat.lt_succ_iff.1
        (hsm.2 p (mem_primeFactors_iff_mem_primeFactorsList.1 hp)),
        prime_of_mem_primeFactors hp⟩
    have h := prod_dvd_prod_of_subset _ _ (fun p ↦ p) hsub
    rwa [prod_primeFactors_of_squarefree hsq, ← primorial_eq_prod_primesLE] at h

end Nat

namespace TauCeti

/-- The convexity step of Rankin's trick: for `f p ≥ 0` at the primes `p ≤ z` and every
real `a`,
`∏_{p ≤ z} (1 + f p p ^ a) ≤ (∏_{p ≤ z} (1 + f p)) exp ((S / log z) (exp (a log z) - 1))`,
where `S = ∑_{p ≤ z} f p log p / (1 + f p)`. -/
theorem prod_primesLE_one_add_mul_rpow_le (f : ℕ → ℝ) {z : ℕ}
    (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) (a : ℝ) :
    ∏ p ∈ Nat.primesLE z, (1 + f p * (p : ℝ) ^ a) ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        Real.exp ((∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p)) /
          Real.log z * (Real.exp (a * Real.log z) - 1)) := by
  have key : ∀ p ∈ Nat.primesLE z, 1 + f p * (p : ℝ) ^ a ≤ (1 + f p) *
      Real.exp (f p / (1 + f p) * (Real.log p / Real.log z) * (Real.exp (a * Real.log z) - 1)) := by
    intro p hp
    obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.1 hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hpz' : (p : ℝ) ≤ z := by exact_mod_cast hpz
    have hlp : 0 < Real.log p := Real.log_pos (by linarith)
    have hlz : Real.log p ≤ Real.log z := Real.log_le_log (by linarith) hpz'
    have hL : 0 < Real.log z := hlp.trans_le hlz
    have hrp : (p : ℝ) ^ a = Real.exp (Real.log p / Real.log z * (a * Real.log z)) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1
      field_simp
    rw [hrp]
    exact Real.one_add_mul_exp_mul_le (hf0 p hp) (div_nonneg hlp.le hL.le)
      ((div_le_one hL).2 hlz) _
  have hsum : ∑ p ∈ Nat.primesLE z,
      f p / (1 + f p) * (Real.log p / Real.log z) * (Real.exp (a * Real.log z) - 1) =
      (∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p)) / Real.log z *
        (Real.exp (a * Real.log z) - 1) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun p _ ↦ by ring
  calc ∏ p ∈ Nat.primesLE z, (1 + f p * (p : ℝ) ^ a)
      ≤ ∏ p ∈ Nat.primesLE z, ((1 + f p) * Real.exp (f p / (1 + f p) *
          (Real.log p / Real.log z) * (Real.exp (a * Real.log z) - 1))) :=
        by gcongr with p hp <;> first
          | exact key p hp
          | exact fun q hq ↦ add_nonneg zero_le_one
              (mul_nonneg (hf0 q hq) (Real.rpow_nonneg (Nat.cast_nonneg q) a))
    _ = _ := by rw [prod_mul_distrib, ← Real.exp_sum, hsum]

/-- The comparison `K (Ly / S) ≥ K 7` for `7 S ≤ Ly`, inside `exp (-c * _)`. -/
private lemma exp_neg_mul_le_of_seven_mul_le {S Ly c : ℝ} (hS : 0 < S) (hSy : 7 * S ≤ Ly)
    (hc : 0 ≤ c) : Real.exp (-c * (Real.log (Ly / S) - 1 + (Ly / S)⁻¹)) ≤
      Real.exp (-c * (Real.log 7 - 1 + 7⁻¹)) := by
  have h7 : (7 : ℝ) ≤ Ly / S := (le_div_iff₀ hS).2 hSy
  have hK : Real.log 7 - 1 + 7⁻¹ ≤ Real.log (Ly / S) - 1 + (Ly / S)⁻¹ :=
    Real.monotoneOn_log_sub_one_add_inv (by norm_num : (7 : ℝ) ∈ Set.Ici 1)
      (Set.mem_Ici.2 (by linarith)) h7
  rw [Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left hK hc
  linarith

end TauCeti

namespace ArithmeticFunction.IsMultiplicative

private lemma nonneg_of_mem_divisors_primorial {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {n : ℕ}
    (hn : n ∈ (primorial z).divisors) : 0 ≤ f n :=
  hf.nonneg_of_squarefree (Nat.mem_divisors_primorial.1 hn).1 fun p hp ↦ hf0 p (by
    rw [← primeFactors_primorial]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hn) (primorial_pos z).ne' hp)

/-- Rankin's trick: for `a ≥ 0` and `y > 0`,
`∑_{n ∣ primorial z, n > y} f n ≤ y ^ (-a) ∏_{p ≤ z} (1 + f p p ^ a)`. -/
theorem sum_divisors_primorial_gt_le_div_rpow {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {a y : ℝ}
    (ha : 0 ≤ a) (hy : 0 < y) :
    ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p * (p : ℝ) ^ a)) / y ^ a := by
  let g : ArithmeticFunction ℝ := ⟨fun n ↦ f n * (n : ℝ) ^ a, by simp⟩
  have hg : ∀ n, g n = f n * (n : ℝ) ^ a := fun _ ↦ rfl
  have hgm : g.IsMultiplicative := by
    refine ⟨by simp [hg, hf.map_one], fun {m n} hmn ↦ ?_⟩
    simp only [hg]
    rw [hf.map_mul_of_coprime hmn, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have hsum := hgm.sum_divisors_primorial z
  simp only [hg] at hsum
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hy a), sum_mul, ← hsum]
  calc ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n * y ^ a
      ≤ ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n * (n : ℝ) ^ a :=
        sum_le_sum fun n hn ↦ by
          rw [mem_filter] at hn
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hn.2.le ha)
            (hf.nonneg_of_mem_divisors_primorial hf0 hn.1)
    _ ≤ ∑ n ∈ (primorial z).divisors, f n * (n : ℝ) ^ a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ ↦
          mul_nonneg (hf.nonneg_of_mem_divisors_primorial hf0 hn)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma sum_primesLE_mul_log_div_nonneg {f : ArithmeticFunction ℝ} {z : ℕ}
    (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) :
    0 ≤ ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) :=
  sum_nonneg fun p hp ↦ div_nonneg (mul_nonneg (hf0 p hp) (Real.log_natCast_nonneg p))
    (by linarith [hf0 p hp])

/-- If `S = 0`, then `f` vanishes at every prime `p ≤ z`, so the tail sum is `0`. -/
private lemma sum_divisors_primorial_gt_le_of_sum_eq_zero {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ}
    (hy : 0 < y) (hS : ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) = 0)
    (hly : 0 ≤ Real.log y) (E : ℝ) :
    ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) * Real.exp E := by
  have hy1 : 1 ≤ y := by
    by_contra h
    linarith [Real.log_neg hy (not_le.1 h)]
  have hzero : ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n = 0 := by
    refine sum_eq_zero fun n hn ↦ ?_
    rw [mem_filter] at hn
    have hn1 : n ≠ 1 := by
      rintro rfl
      have := hy1.trans_lt hn.2
      simp at this
    obtain ⟨p, hpp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hpz : p ∈ Nat.primesLE z := by
      rw [← primeFactors_primorial]
      exact Nat.mem_primeFactors.2
        ⟨hpp, hpn.trans (Nat.dvd_of_mem_divisors hn.1), (primorial_pos z).ne'⟩
    have hterm := (sum_eq_zero_iff_of_nonneg fun q hq ↦ div_nonneg
      (mul_nonneg (hf0 q hq) (Real.log_natCast_nonneg q)) (by linarith [hf0 q hq])).1 hS p hpz
    have h1 : 0 < 1 + f p := by linarith [hf0 p hpz]
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
    have hfp : f p = 0 :=
      (mul_eq_zero.1 ((div_eq_zero_iff.1 hterm).resolve_right h1.ne')).resolve_right hl.ne'
    rw [← Nat.prod_primeFactors_of_squarefree (Nat.mem_divisors_primorial.1 hn.1).1,
      hf.map_prod_of_prime _ fun q hq ↦ Nat.prime_of_mem_primeFactors hq]
    exact prod_eq_zero
      (Nat.mem_primeFactors.2 ⟨hpp, hpn, (Nat.pos_of_mem_divisors hn.1).ne'⟩) hfp
  rw [hzero]
  exact mul_nonneg (prod_nonneg fun p hp ↦ by linarith [hf0 p hp]) (Real.exp_pos _).le

/-- **Daboussi–Rivat tail bound.** With `S = ∑_{p ≤ z} f p log p / (1 + f p)` and
`S ≤ log y`, the sum of `f` over the squarefree `(z + 1)`-smooth `n > y` is at most
`(∏_{p ≤ z} (1 + f p)) exp (-(log y / log z) K (log y / S))`, `K t = log t - 1 + t⁻¹`. -/
theorem sum_divisors_primorial_gt_le {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ} (hy : 0 < y)
    (hSy : ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        Real.exp (-(Real.log y / Real.log z) *
          (Real.log (Real.log y / ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p))
            - 1 + (Real.log y / ∑ p ∈ Nat.primesLE z,
              f p * Real.log p / (1 + f p))⁻¹)) := by
  set S := ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p)
  rcases (sum_primesLE_mul_log_div_nonneg hf0).eq_or_lt with hS | hS
  · exact sum_divisors_primorial_gt_le_of_sum_eq_zero hf hf0 hy hS.symm (by linarith) _
  have hly : 0 < Real.log y := hS.trans_le hSy
  have ht : 1 ≤ Real.log y / S := (one_le_div hS).2 hSy
  have hL : 0 < Real.log z := by
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hS.ne'
    obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.1 hp
    exact Real.log_pos (by exact_mod_cast hpp.one_lt.trans_le hpz)
  have ha : 0 ≤ Real.log (Real.log y / S) / Real.log z := div_nonneg (Real.log_nonneg ht) hL.le
  have h1 := hf.sum_divisors_primorial_gt_le_div_rpow hf0 ha hy
  have h2 := TauCeti.prod_primesLE_one_add_mul_rpow_le f hf0
    (Real.log (Real.log y / S) / Real.log z)
  have hea : Real.exp (Real.log (Real.log y / S) / Real.log z * Real.log z) = Real.log y / S := by
    rw [div_mul_cancel₀ _ hL.ne', Real.exp_log (zero_lt_one.trans_le ht)]
  rw [hea] at h2
  have hya : y ^ (Real.log (Real.log y / S) / Real.log z) =
      Real.exp (Real.log (Real.log y / S) / Real.log z * Real.log y) := by
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hS0 : S ≠ 0 := hS.ne'
  have hL0 := hL.ne'
  have hly0 := hly.ne'
  have key : S / Real.log z * (Real.log y / S - 1) -
      Real.log (Real.log y / S) / Real.log z * Real.log y =
      -(Real.log y / Real.log z) * (Real.log (Real.log y / S) - 1 + (Real.log y / S)⁻¹) := by
    field_simp
    ring
  calc _ ≤ _ := h1
    _ ≤ _ := div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hy.le _)
    _ = _ := by rw [hya, mul_div_assoc, ← Real.exp_sub, key]

/-- Lower bound for the sum of `f` over the squarefree `(z + 1)`-smooth `n ≤ y`, the
complement of `sum_divisors_primorial_gt_le`. -/
theorem prod_mul_one_sub_exp_le_sum_divisors_primorial_le {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ}
    (hy : 0 < y)
    (hSy : ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        (1 - Real.exp (-(Real.log y / Real.log z) *
          (Real.log (Real.log y / ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p))
            - 1 + (Real.log y / ∑ p ∈ Nat.primesLE z,
              f p * Real.log p / (1 + f p))⁻¹))) ≤
      ∑ n ∈ (primorial z).divisors with ((n : ℕ) : ℝ) ≤ y, f n := by
  have htail := hf.sum_divisors_primorial_gt_le hf0 hy hSy
  have hsplit :=
    sum_filter_add_sum_filter_not (primorial z).divisors (fun n : ℕ ↦ (n : ℝ) ≤ y) f
  simp only [not_le] at hsplit
  rw [hf.sum_divisors_primorial z] at hsplit
  rw [mul_sub, mul_one]
  linarith

/-- `sum_divisors_primorial_gt_le` with the constant `K 7 = log 7 - 1 + 7⁻¹` when
`7 S ≤ log y`. -/
theorem sum_divisors_primorial_gt_le_of_seven_mul_le {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ}
    (hy : 0 < y)
    (hSy : 7 * ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        Real.exp (-(Real.log y / Real.log z) * (Real.log 7 - 1 + 7⁻¹)) := by
  set S := ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p)
  rcases (sum_primesLE_mul_log_div_nonneg hf0).eq_or_lt with hS | hS
  · exact sum_divisors_primorial_gt_le_of_sum_eq_zero hf hf0 hy hS.symm (by linarith) _
  refine (hf.sum_divisors_primorial_gt_le hf0 hy (by linarith)).trans ?_
  refine mul_le_mul_of_nonneg_left (TauCeti.exp_neg_mul_le_of_seven_mul_le hS hSy ?_)
    (prod_nonneg fun p hp ↦ by linarith [hf0 p hp])
  exact div_nonneg (by linarith) (Real.log_natCast_nonneg z)

/-- `prod_mul_one_sub_exp_le_sum_divisors_primorial_le` with the constant
`K 7 = log 7 - 1 + 7⁻¹` when `7 S ≤ log y`. -/
theorem prod_mul_one_sub_exp_le_sum_divisors_primorial_le_of_seven_mul_le
    {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) {z : ℕ}
    (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ} (hy : 0 < y)
    (hSy : 7 * ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        (1 - Real.exp (-(Real.log y / Real.log z) * (Real.log 7 - 1 + 7⁻¹))) ≤
      ∑ n ∈ (primorial z).divisors with ((n : ℕ) : ℝ) ≤ y, f n := by
  have htail := hf.sum_divisors_primorial_gt_le_of_seven_mul_le hf0 hy hSy
  have hsplit :=
    sum_filter_add_sum_filter_not (primorial z).divisors (fun n : ℕ ↦ (n : ℝ) ≤ y) f
  simp only [not_le] at hsplit
  rw [hf.sum_divisors_primorial z] at hsplit
  rw [mul_sub, mul_one]
  linarith

end ArithmeticFunction.IsMultiplicative
