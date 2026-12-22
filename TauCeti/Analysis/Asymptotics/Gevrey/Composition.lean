/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Composition of Gevrey series

For `s ≥ 0`, the composition `f ∘ g` of two Gevrey series of order `s` is Gevrey of order `s`.
Composition is Mathlib's `PowerSeries.subst`, and the condition on the inner series is
`PowerSeries.HasSubst`: its constant coefficient is nilpotent, for example zero. The coefficients
of `g` may lie in an algebra over the ring of coefficients of `f`.

The order must be nonnegative: `exp x` and `exp x - 1` are Gevrey of order `-1`, but
`exp (exp x - 1) = ∑ Bₙ xⁿ / n!`, with the Bell numbers `Bₙ`, is not.

## Main results

* `TauCeti.IsGevrey.subst`: the composition of two Gevrey series of order `s ≥ 0` is Gevrey of
  order `s`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Proposition 1.2.4, pp. 14–16.
-/

public section

open scoped Nat NNReal
open Finset PowerSeries

namespace TauCeti

section Power

variable {S : Type*} [SeminormedCommRing S] {s : ℝ}

/-- One more factor without constant coefficient: the factorial of the number of factors is
absorbed by the multinomial coefficient. -/
private theorem succ_factorial_rpow_mul_le (hs : 0 ≤ s) {k i n : ℕ} (hki : k ≤ i) (hin : i < n) :
    ((k + 1)! : ℝ) ^ s * (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s ≤ (k ! : ℝ) ^ s * (n ! : ℝ) ^ s := by
  have h : (k + 1)! * i ! * (n - i)! ≤ k ! * n ! := by
    have hc : k + 1 ≤ n.choose i :=
      (Nat.succ_le_succ hki).trans ((Nat.choose_succ_self_right i).symm.trans_le
        (Nat.choose_le_choose i hin))
    calc (k + 1)! * i ! * (n - i)! = k ! * ((k + 1) * i ! * (n - i)!) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ k ! * (n.choose i * i ! * (n - i)!) := by gcongr
      _ = k ! * n ! := by rw [Nat.choose_mul_factorial_mul_factorial hin.le]
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hs

/-- The factorials of `m` and `N` control that of `k ≤ m + N`. -/
private theorem factorial_rpow_le (hs : 0 ≤ s) {m k N : ℕ} (hN : k - m ≤ N) :
    (k ! : ℝ) ^ s ≤ (2 ^ s) ^ k * (m ! : ℝ) ^ s * (N ! : ℝ) ^ s := by
  have h : k ! ≤ 2 ^ k * m ! * N ! := by
    rcases le_total m k with hmk | hkm
    · rw [← Nat.choose_mul_factorial_mul_factorial hmk]
      gcongr
      exact Nat.choose_le_two_pow k m
    · calc k ! ≤ 1 * m ! * 1 := by simpa using Nat.factorial_le hkm
        _ ≤ 2 ^ k * m ! * N ! := by
          gcongr
          exacts [Nat.one_le_two_pow, N.factorial_pos]
  rw [Real.rpow_pow_comm zero_le_two, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hs

variable {h : S⟦X⟧} {K A : ℝ≥0}

/-- One summand of the Cauchy product `h ^ k * h`, given the bound for `h ^ k`. -/
private theorem norm_coeff_mul_coeff_mul_le (hs : 0 ≤ s) (h0 : constantCoeff h = 0)
    (hh : ∀ n, ‖coeff n h‖ ≤ K * A ^ n * (n ! : ℝ) ^ s) {D : ℝ≥0} {k : ℕ}
    (ih : ∀ n, ‖coeff n (h ^ k)‖ * (k ! : ℝ) ^ s ≤ D * (2 * A) ^ n * (n ! : ℝ) ^ s)
    (i n : ℕ) :
    ‖coeff i (h ^ k) * coeff (n - i) h‖ * ((k + 1)! : ℝ) ^ s ≤
      D * K * A ^ n * (n ! : ℝ) ^ s * 2 ^ i := by
  rcases le_or_gt n i with hni | hin
  · rw [Nat.sub_eq_zero_of_le hni, coeff_zero_eq_constantCoeff_apply, h0, mul_zero, norm_zero,
      zero_mul]
    positivity
  rcases lt_or_ge i k with hik | hki
  · rw [coeff_of_lt_order i ((Nat.cast_lt.2 hik).trans_le
      (le_order_pow_of_constantCoeff_eq_zero k h0)), zero_mul, norm_zero, zero_mul]
    positivity
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (k ! : ℝ) ^ s)
  calc ‖coeff i (h ^ k) * coeff (n - i) h‖ * ((k + 1)! : ℝ) ^ s * (k ! : ℝ) ^ s
      ≤ ‖coeff i (h ^ k)‖ * ‖coeff (n - i) h‖ * ((k + 1)! : ℝ) ^ s * (k ! : ℝ) ^ s := by
        gcongr
        exact norm_mul_le _ _
    _ = ‖coeff i (h ^ k)‖ * (k ! : ℝ) ^ s * ‖coeff (n - i) h‖ * ((k + 1)! : ℝ) ^ s := by ring
    _ ≤ D * (2 * A) ^ i * (i ! : ℝ) ^ s * (K * A ^ (n - i) * ((n - i)! : ℝ) ^ s) *
          ((k + 1)! : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (ih i) (hh _) (norm_nonneg _) (by positivity)) (by positivity)
    _ = D * K * (A ^ i * A ^ (n - i)) * 2 ^ i *
          (((k + 1)! : ℝ) ^ s * (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s) := by ring
    _ ≤ D * K * (A ^ i * A ^ (n - i)) * 2 ^ i * ((k ! : ℝ) ^ s * (n ! : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left (succ_factorial_rpow_mul_le hs hki hin) (by positivity)
    _ = D * K * A ^ n * (n ! : ℝ) ^ s * 2 ^ i * (k ! : ℝ) ^ s := by
        rw [← pow_add, Nat.add_sub_cancel' hin.le]; ring

/-- The coefficients of the powers of a Gevrey series `h` without constant coefficient. -/
private theorem norm_coeff_pow_mul_le (hs : 0 ≤ s) (h0 : constantCoeff h = 0)
    (hh : ∀ n, ‖coeff n h‖ ≤ K * A ^ n * (n ! : ℝ) ^ s) (k n : ℕ) :
    ‖coeff n (h ^ k)‖ * (k ! : ℝ) ^ s ≤ ‖(1 : S)‖ * K ^ k * (2 * A) ^ n * (n ! : ℝ) ^ s := by
  induction k generalizing n with
  | zero =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [pow_zero, coeff_one, ite_eq_right hn, norm_zero, zero_mul]
      positivity
  | succ k ih =>
    have hgeom : ∑ i ∈ range n, (2 : ℝ) ^ i ≤ 2 ^ n := by
      rw [geom_sum_eq (by norm_num)]
      linarith
    -- The last summand contains the constant coefficient of `h`.
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j ↦ coeff i (h ^ k) * coeff j h, sum_range_succ, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, h0, mul_zero, add_zero]
    calc ‖∑ i ∈ range n, coeff i (h ^ k) * coeff (n - i) h‖ * ((k + 1)! : ℝ) ^ s
        ≤ ∑ i ∈ range n, ‖coeff i (h ^ k) * coeff (n - i) h‖ * ((k + 1)! : ℝ) ^ s := by
          rw [← sum_mul]
          gcongr
          exact norm_sum_le _ _
      _ ≤ ∑ i ∈ range n, ‖(1 : S)‖ * K ^ k * K * A ^ n * (n ! : ℝ) ^ s * 2 ^ i :=
          sum_le_sum fun i _ ↦ by
            simpa using norm_coeff_mul_coeff_mul_le hs h0 hh (D := ‖(1 : S)‖₊ * K ^ k)
              (by simpa using ih) i n
      _ ≤ ‖(1 : S)‖ * K ^ k * K * A ^ n * (n ! : ℝ) ^ s * 2 ^ n := by
          rw [← mul_sum]
          gcongr
      _ = _ := by rw [mul_pow]; ring

/-- The coefficients of the binomial expansion of `(h + ε) ^ k` for a constant `ε`. -/
private theorem coeff_add_C_pow (ε : S) (k n : ℕ) :
    coeff n ((h + C ε) ^ k) =
      ∑ m ∈ range (k + 1), coeff n (h ^ m) * (ε ^ (k - m) * (k.choose m : S)) := by
  rw [add_pow, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  -- The constant factor `εᵏ⁻ᵐ (k choose m)` is a constant series.
  have hC : C ε ^ (k - m) * (k.choose m : S⟦X⟧) = C (ε ^ (k - m) * (k.choose m : S)) := by
    rw [map_mul, map_pow, map_natCast]
  rw [mul_assoc, hC, coeff_mul_C]

/-- The binomial expansion of `(h + ε) ^ k`, where `ε ^ N = 0`: the coefficients vanish for
`k ≥ n + N`. -/
private theorem coeff_add_C_pow_eq_zero (h0 : constantCoeff h = 0) {ε : S} {N : ℕ}
    (hε : ε ^ N = 0) {k n : ℕ} (hk : n + N ≤ k) : coeff n ((h + C ε) ^ k) = 0 := by
  rw [coeff_add_C_pow]
  refine sum_eq_zero fun m _ ↦ ?_
  rcases le_or_gt m n with hmn | hnm
  · rw [pow_eq_zero_of_le (by lia) hε, zero_mul, mul_zero]
  · rw [coeff_of_lt_order n ((Nat.cast_lt.2 hnm).trans_le
      (le_order_pow_of_constantCoeff_eq_zero m h0)), zero_mul]

/-- One summand of the binomial expansion of `(h + ε) ^ k`, where `h` is a Gevrey series without
constant coefficient and `ε ^ N = 0`. -/
private theorem norm_coeff_pow_mul_pow_mul_choose_mul_le (hs : 0 ≤ s) (h0 : constantCoeff h = 0)
    (hK : 1 ≤ K) (hh : ∀ n, ‖coeff n h‖ ≤ K * A ^ n * (n ! : ℝ) ^ s)
    {ε : S} {N : ℕ} (hε : ε ^ N = 0) (m k n : ℕ) :
    ‖coeff n (h ^ m) * (ε ^ (k - m) * (k.choose m : S))‖ * (k ! : ℝ) ^ s ≤
      ‖(1 : S)‖ * (∑ j ∈ range N, ‖ε ^ j‖) * (N ! : ℝ) ^ s * (2 * 2 ^ s * K) ^ k * (2 * A) ^ n *
        (n ! : ℝ) ^ s := by
  set E := ∑ j ∈ range N, ‖ε ^ j‖
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases lt_or_ge k m with hkm | hmk
  · rw [Nat.choose_eq_zero_of_lt hkm, Nat.cast_zero, mul_zero, mul_zero, norm_zero, zero_mul]
    positivity
  rcases le_or_gt N (k - m) with hN | hN
  · rw [pow_eq_zero_of_le hN hε, zero_mul, mul_zero, norm_zero, zero_mul]
    positivity
  have hchoose : (k.choose m : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k m
  have hεE : ‖ε ^ (k - m)‖ ≤ E :=
    single_le_sum (f := fun j ↦ ‖ε ^ j‖) (fun _ _ ↦ norm_nonneg _) (mem_range.2 hN)
  calc ‖coeff n (h ^ m) * (ε ^ (k - m) * (k.choose m : S))‖ * (k ! : ℝ) ^ s
      ≤ ‖coeff n (h ^ m)‖ * (2 ^ k * E) * ((2 ^ s) ^ k * (m ! : ℝ) ^ s * (N ! : ℝ) ^ s) := by
        have hfac := factorial_rpow_le hs hN.le
        gcongr
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [mul_comm, ← nsmul_eq_mul]
        exact norm_nsmul_le.trans (by gcongr)
    _ = ‖coeff n (h ^ m)‖ * (m ! : ℝ) ^ s * (E * (N ! : ℝ) ^ s * (2 * 2 ^ s) ^ k) := by
        rw [mul_pow]; ring
    _ ≤ ‖(1 : S)‖ * K ^ k * (2 * A) ^ n * (n ! : ℝ) ^ s *
          (E * (N ! : ℝ) ^ s * (2 * 2 ^ s) ^ k) := by
        refine mul_le_mul_of_nonneg_right ((norm_coeff_pow_mul_le hs h0 hh m n).trans ?_)
          (by positivity)
        gcongr
    _ = _ := by rw [mul_pow _ (K : ℝ)]; ring

/-- The coefficients of the powers of `h + ε`, where `h` is a Gevrey series without constant
coefficient and `ε ^ N = 0`. -/
private theorem norm_coeff_add_C_pow_mul_le (hs : 0 ≤ s) (h0 : constantCoeff h = 0)
    (hK : 1 ≤ K) (hh : ∀ n, ‖coeff n h‖ ≤ K * A ^ n * (n ! : ℝ) ^ s)
    {ε : S} {N : ℕ} (hε : ε ^ N = 0) (k n : ℕ) :
    ‖coeff n ((h + C ε) ^ k)‖ * (k ! : ℝ) ^ s ≤
      ‖(1 : S)‖ * (∑ j ∈ range N, ‖ε ^ j‖) * (N ! : ℝ) ^ s * (2 * (2 * 2 ^ s * K)) ^ k *
        (2 * A) ^ n * (n ! : ℝ) ^ s := by
  set E := ∑ j ∈ range N, ‖ε ^ j‖
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [coeff_add_C_pow]
  calc ‖∑ m ∈ range (k + 1), coeff n (h ^ m) * (ε ^ (k - m) * (k.choose m : S))‖ * (k ! : ℝ) ^ s
      ≤ ∑ m ∈ range (k + 1),
          ‖coeff n (h ^ m) * (ε ^ (k - m) * (k.choose m : S))‖ * (k ! : ℝ) ^ s := by
        rw [← sum_mul]
        gcongr
        exact norm_sum_le _ _
    _ ≤ (k + 1 : ℕ) * (‖(1 : S)‖ * E * (N ! : ℝ) ^ s * (2 * 2 ^ s * K) ^ k * (2 * A) ^ n *
          (n ! : ℝ) ^ s) := by
        simpa using sum_le_sum fun m (_ : m ∈ range (k + 1)) ↦
          norm_coeff_pow_mul_pow_mul_choose_mul_le hs h0 hK hh hε m k n
    _ ≤ 2 ^ k * (‖(1 : S)‖ * E * (N ! : ℝ) ^ s * (2 * 2 ^ s * K) ^ k * (2 * A) ^ n *
          (n ! : ℝ) ^ s) := by
        gcongr
        exact_mod_cast k.lt_two_pow_self
    _ = _ := by
        rw [mul_pow 2 (2 * 2 ^ s * (K : ℝ))]
        ring

/-- The coefficients of the powers of a Gevrey series `g` that can be substituted: a bound, and
vanishing for large exponents. -/
private theorem exists_norm_coeff_pow_mul_le (hs : 0 ≤ s) {g : S⟦X⟧}
    (hg : IsGevrey s fun n ↦ coeff n g) (hg0 : HasSubst g) :
    ∃ (D P Q : ℝ) (N : ℕ), 0 ≤ D ∧ 1 ≤ P ∧ 0 ≤ Q ∧
      (∀ k n, ‖coeff n (g ^ k)‖ * (k ! : ℝ) ^ s ≤ D * P ^ k * Q ^ n * (n ! : ℝ) ^ s) ∧
      ∀ k n, n + N ≤ k → coeff n (g ^ k) = 0 := by
  obtain ⟨N, hN⟩ : IsNilpotent (constantCoeff g) := hg0
  -- Split off the nilpotent constant coefficient.
  obtain ⟨h, hgh⟩ : ∃ h, g = h + C (constantCoeff g) := ⟨_, (sub_add_cancel g _).symm⟩
  have h0 : constantCoeff h = 0 := by simpa using congrArg constantCoeff hgh
  have hh : IsGevrey s fun n ↦ coeff n h := hg.of_norm_le fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]
      exact norm_nonneg _
    · rw [hgh, map_add, coeff_C, ite_eq_right hn, add_zero]
  obtain ⟨K, A, hK, hA, hh⟩ := hh.exists_nonneg_one_le
  lift K to ℝ≥0 using hK
  lift A to ℝ≥0 using zero_le_one.trans hA
  have hh' (n : ℕ) : ‖coeff n h‖ ≤ (K + 1 : ℝ≥0) * A ^ n * (n ! : ℝ) ^ s :=
    (hh n).trans (by gcongr; simp)
  refine ⟨‖(1 : S)‖ * (∑ j ∈ range N, ‖constantCoeff g ^ j‖) * (N ! : ℝ) ^ s,
    2 * (2 * 2 ^ s * (K + 1 : ℝ≥0)), 2 * A, N, ?_, ?_, by positivity, fun k n ↦ ?_,
    fun k n hk ↦ ?_⟩
  · exact mul_nonneg (mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _))
      (by positivity)
  · have hK : (1 : ℝ) ≤ (K + 1 : ℝ≥0) := by simp
    nlinarith [Real.one_le_rpow one_le_two hs]
  · conv_lhs => rw [hgh]
    exact norm_coeff_add_C_pow_mul_le hs h0 (by simp) hh' hN k n
  · rw [hgh]
    exact coeff_add_C_pow_eq_zero h0 hN hk

end Power

/-- **Composition of Gevrey series**: for `s ≥ 0`, if `f` and `g` are Gevrey of order `s` and the
constant coefficient of `g` is zero, or more generally nilpotent, then the composition `f ∘ g` is
Gevrey of order `s`. -/
theorem IsGevrey.subst {R S : Type*} [SeminormedCommRing R] [SeminormedCommRing S] [Algebra R S]
    [IsBoundedSMul R S] {s : ℝ} {f : R⟦X⟧} {g : S⟦X⟧} (hs : 0 ≤ s)
    (hf : IsGevrey s fun n ↦ coeff n f) (hg : IsGevrey s fun n ↦ coeff n g) (hg0 : HasSubst g) :
    IsGevrey s fun n ↦ coeff n (f.subst g) := by
  obtain ⟨K, A, hK, hA, hf⟩ := hf.exists_nonneg_one_le
  obtain ⟨D, P, Q, N, hD, hP, hQ, hpow, hzero⟩ := exists_norm_coeff_pow_mul_le hs hg hg0
  refine isGevrey_iff.2 ⟨K * D * (2 * (A * P)) ^ N, 2 * (A * P) * Q, fun n ↦ ?_⟩
  have hterm (k : ℕ) (hk : k ∈ range (n + N)) : ‖coeff k f • coeff n (g ^ k)‖ ≤
      K * D * (A * P) ^ (n + N) * Q ^ n * (n ! : ℝ) ^ s := by
    calc ‖coeff k f • coeff n (g ^ k)‖ ≤ ‖coeff k f‖ * ‖coeff n (g ^ k)‖ := norm_smul_le _ _
      _ ≤ K * A ^ k * (k ! : ℝ) ^ s * ‖coeff n (g ^ k)‖ := by gcongr; exact hf k
      _ = K * A ^ k * (‖coeff n (g ^ k)‖ * (k ! : ℝ) ^ s) := by ring
      _ ≤ K * A ^ k * (D * P ^ k * Q ^ n * (n ! : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left (hpow k n) (by positivity)
      _ = K * D * (A * P) ^ k * Q ^ n * (n ! : ℝ) ^ s := by rw [mul_pow A]; ring
      _ ≤ _ := by
        gcongr
        exacts [one_le_mul_of_one_le_of_one_le hA hP, (mem_range.1 hk).le]
  have hsupp : (Function.support fun k ↦ coeff k f • coeff n (g ^ k)) ⊆ range (n + N) := by
    refine Function.support_subset_iff'.2 fun k hk ↦ ?_
    rw [hzero k n (not_lt.1 (mt mem_range.2 hk)), smul_zero]
  simp only [coeff_subst' hg0, finsum_eq_sum_of_support_subset _ hsupp]
  calc ‖∑ k ∈ range (n + N), coeff k f • coeff n (g ^ k)‖
      ≤ (n + N : ℕ) * (K * D * (A * P) ^ (n + N) * Q ^ n * (n ! : ℝ) ^ s) :=
        (norm_sum_le_of_le _ hterm).trans_eq (by simp)
    _ ≤ 2 ^ (n + N) * (K * D * (A * P) ^ (n + N) * Q ^ n * (n ! : ℝ) ^ s) := by
        gcongr
        exact_mod_cast (n + N).lt_two_pow_self.le
    _ = _ := by simp only [pow_add, mul_pow]; ring

end TauCeti
