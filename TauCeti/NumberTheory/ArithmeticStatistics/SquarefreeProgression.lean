/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.PSeries
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Data.Int.CardIntervalMod
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.LSeries.Moebius

/-!
# Squarefree integers in arithmetic progressions

For a coprime residue and a nonnegative real cutoff `X`, the count has error at most
`4 * Real.sqrt X`. For positive moduli and `X ≥ 1`, the proof expands the squarefree indicator
using `ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius` and counts each resulting
progression. Mathlib's `EulerProduct.eulerProduct_hasProd_mulIndicator`,
`EulerProduct.eulerProduct_completely_multiplicative_hasProd`, and `hasSum_zeta_two`
give the density by removing Euler factors at primes dividing the modulus.
For `0 ≤ X < 1` the count is zero. At modulus zero, a coprime residue is `1`. The count
is then one exactly when `1 ≤ X`, and the density term vanishes.

## References

* R. M. Nunes, *Squarefree numbers in arithmetic progressions*, Journal of Number
  Theory 153 (2015), §1.
-/

open scoped BigOperators

namespace TauCeti

private noncomputable abbrev coprimeMoebiusTerm (q d : ℕ) : ℝ :=
  if d.Coprime q then (ArithmeticFunction.moebius d : ℝ) * (1 / (d : ℝ) ^ 2) else 0

private theorem abs_tsum_coprimeMoebiusTerm_sub_sum_le (q T : ℕ) (hT : 0 < T) :
    |(∑' d : ℕ, coprimeMoebiusTerm q d) -
      ∑ d ∈ Finset.range (T + 1), coprimeMoebiusTerm q d| ≤ 1 / (T : ℝ) := by
  have hg : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have habs (n : ℕ) : ‖coprimeMoebiusTerm q n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, coprimeMoebiusTerm]
    split_ifs
    · calc
        _ ≤ |1 / (n : ℝ) ^ 2| := ArithmeticFunction.abs_moebius_mul_le n _
        _ = _ := abs_of_nonneg (by positivity)
    · rw [abs_zero]
      positivity
  have hf : Summable (coprimeMoebiusTerm q) := hg.of_norm_bounded habs
  rw [← hf.sum_add_tsum_nat_add (T + 1), add_sub_cancel_left]
  have hgShift := (summable_nat_add_iff (T + 1)).mpr hg
  refine (tsum_of_norm_bounded hgShift.hasSum (fun k ↦ habs (k + (T + 1)))).trans ?_
  simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
    tsum_one_div_natCast_add_add_one_sq_le hT

private noncomputable def residueInterval (q a : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => n ≡ a [MOD q])

private theorem mem_residueInterval {q a n : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    n ∈ residueInterval q a X ↔ 0 < n ∧ (n : ℝ) ≤ X ∧ n % q = a % q := by
  rw [residueInterval]
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.le_floor_iff hX, and_assoc]
  rw [Nat.ModEq]

private theorem abs_weighted_card_sub_le_one {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    {X : ℝ} (hX₀ : 0 ≤ X) (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ) *
        ((residueInterval q a X).filter (fun n => d ^ 2 ∣ n)).card -
      (X / q) * coprimeMoebiusTerm q d| ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [coprimeMoebiusTerm]
  by_cases hcop : d.Coprime q
  · have hu : 0 < d ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hd)
    have hY : 0 ≤ X / ((d ^ 2 : ℕ) : ℝ) := by positivity
    have hCard := Nat.card_Ioc_filter_modEq_filter_dvd (q := q) (a := a) (X := X) hu
    have he : (X / q) * coprimeMoebiusTerm q d =
        (ArithmeticFunction.moebius d : ℝ) * (X / ((d ^ 2 : ℕ) : ℝ) / q) := by
      simp only [coprimeMoebiusTerm, ite_eq_left hcop, Nat.cast_pow]
      ring
    rw [residueInterval, hCard, he, ← mul_sub]
    refine (ArithmeticFunction.abs_moebius_mul_le _ _).trans ?_
    exact Nat.abs_card_range_filter_mul_succ_modEq_sub_div_le_one hq a (hcop.pow_left 2) hY
  · have hEmpty : (residueInterval q a X).filter (fun n ↦ d ^ 2 ∣ n) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn hdn
      have hcong : n ≡ a [MOD q] := (mem_residueInterval hX₀ |>.mp hn).2.2
      have hn' : n.Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, hcong.gcd_eq]
        exact ha
      exact hcop (hn'.of_dvd_left ((dvd_pow_self d two_ne_zero).trans hdn))
    simp [hEmpty, coprimeMoebiusTerm, hcop]

private theorem abs_squarefree_card_sub_div_mul_sum_le {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    {X : ℝ} (hX₀ : 0 ≤ X) :
    |(((residueInterval q a X).filter Squarefree).card : ℝ) -
      (X / q) * ∑ d ∈ Finset.range (⌊Real.sqrt X⌋₊ + 1), coprimeMoebiusTerm q d| ≤
      (⌊Real.sqrt X⌋₊ : ℕ) + 1 := by
  classical
  let T := ⌊Real.sqrt X⌋₊
  let D := Finset.range (T + 1)
  let S := residueInterval q a X
  let A : ℕ → ℝ := fun d => ((S.filter (fun n => d ^ 2 ∣ n)).card : ℝ)
  have hS (n : ℕ) : n ∈ S ↔ 0 < n ∧ (n : ℝ) ≤ X ∧ n % q = a % q := by
    exact mem_residueInterval hX₀
  have hDvd (n : ℕ) (hn : n ∈ S) (d : ℕ) (hd : d ^ 2 ∣ n) : d ≤ T := by
    have hn' := (hS n).mp hn
    have hdn : d ^ 2 ≤ n := Nat.le_of_dvd hn'.1 hd
    have hdR : (d : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hdn
    exact (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr (Real.le_sqrt_of_sq_le (hdR.trans hn'.2.1))
  -- Insert the squarefree indicator and reverse the two finite sums.
  have hExpand : ((S.filter Squarefree).card : ℝ) =
      ∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) * A d := by
    calc
      _ = ∑ n ∈ S, (if Squarefree n then 1 else 0 : ℝ) := Finset.natCast_card_filter _ _
      _ = ∑ n ∈ S, ∑ d ∈ D, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← Finset.sum_filter]
        exact (ArithmeticFunction.sum_range_filter_sq_dvd_moebius_eq_ite (hDvd n hn)).symm
      _ = ∑ d ∈ D, ∑ n ∈ S, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter]
        simp [A, nsmul_eq_mul, mul_comm]
  rw [hExpand, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ D, |(ArithmeticFunction.moebius d : ℝ) * A d - (X / q) * coprimeMoebiusTerm q d| :=
    Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, (1 : ℝ) := Finset.sum_le_sum fun d _ => abs_weighted_card_sub_le_one hq ha hX₀ d
    _ = _ := by simp [D, T, Finset.sum_const, nsmul_eq_mul, Nat.cast_add]

private theorem div_mul_one_div_natFloor_sqrt_le_two_mul_sqrt {q : ℕ} (hq : 0 < q)
    {X : ℝ} (hX : 1 ≤ X) :
    (X / (q : ℝ)) * (1 / (⌊Real.sqrt X⌋₊ : ℝ)) ≤ 2 * Real.sqrt X := by
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hsqrt : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hT : 0 < ⌊Real.sqrt X⌋₊ := (Nat.one_le_floor_iff _).mpr hsqrt
  have hTpos : (0 : ℝ) < ⌊Real.sqrt X⌋₊ := by exact_mod_cast hT
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have hratio : Real.sqrt X / (⌊Real.sqrt X⌋₊ : ℝ) ≤ 2 :=
    (div_le_iff₀ hTpos).mpr (le_two_mul_natFloor hsqrt)
  calc
    _ ≤ X * (1 / (⌊Real.sqrt X⌋₊ : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_self hX₀ hq₁) (by positivity)
    _ = (Real.sqrt X * Real.sqrt X) * (1 / (⌊Real.sqrt X⌋₊ : ℝ)) := by
      rw [Real.mul_self_sqrt hX₀]
    _ = (Real.sqrt X / (⌊Real.sqrt X⌋₊ : ℝ)) * Real.sqrt X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg X)

private theorem abs_squarefree_residue_count_sub_le_of_one_le {q a : ℕ} (hq : 0 < q)
    (ha : a.Coprime q) {X : ℝ} (hX : 1 ≤ X) :
    |(({n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n % q = a % q}.ncard : ℝ) -
      ((6 / Real.pi ^ 2) / q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * X)| ≤
      4 * Real.sqrt X := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  let T := ⌊Real.sqrt X⌋₊
  let D := Finset.range (T + 1)
  let S := residueInterval q a X
  have hSet : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n % q = a % q} =
      (↑(S.filter Squarefree) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, S,
      mem_residueInterval hX₀, and_assoc]
    tauto
  have hsqrt : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hT : 1 ≤ T := (Nat.one_le_floor_iff _).mpr hsqrt
  let M := (X / (q : ℝ)) * (∑ d ∈ D, coprimeMoebiusTerm q d)
  let Z := (X / (q : ℝ)) * (∑' d : ℕ, coprimeMoebiusTerm q d)
  have hTailError : |M - Z| ≤ (X / (q : ℝ)) * (1 / (T : ℝ)) := by
    have hXq : 0 ≤ X / (q : ℝ) := div_nonneg hX₀ hqR.le
    dsimp only [M, Z]
    rw [← mul_sub, abs_mul, abs_of_nonneg hXq, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_tsum_coprimeMoebiusTerm_sub_sum_le q T hT) hXq
  have hMain : Z = ((6 / Real.pi ^ 2) / q *
      ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * X := by
    dsimp only [Z]
    rw [tsum_coprime_moebius_div_sq q hq]
    ring
  rw [hSet, Set.ncard_coe_finset, ← hMain]
  have hTle : (T : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  calc
    _ ≤ |((S.filter Squarefree).card : ℝ) - M| + |M - Z| := abs_sub_le _ _ _
    _ ≤ (T : ℝ) + 1 + 2 * Real.sqrt X :=
      add_le_add (abs_squarefree_card_sub_div_mul_sum_le hq ha hX₀)
        (hTailError.trans (div_mul_one_div_natFloor_sqrt_le_two_mul_sqrt hq hX))
    _ ≤ _ := by linarith only [hTle, hsqrt]

public section

/-- For a nonnegative real cutoff `X`, the count of positive squarefree integers up to `X`
in a coprime residue class modulo `q` differs from the stated density times `X` by at most
`4 * Real.sqrt X`. The density term is zero when `q = 0`. -/
theorem abs_squarefree_residue_count_sub_le {q a : ℕ} (ha : a.Coprime q)
    {X : ℝ} (hX : 0 ≤ X) :
    |(({n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n % q = a % q}.ncard : ℝ) -
      ((6 / Real.pi ^ 2) / q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * X)| ≤
      4 * Real.sqrt X := by
  classical
  rcases le_or_gt 1 X with hlarge | hsmall
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have ha₁ : a = 1 := by simpa using ha
      subst a
      have hset : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n % 0 = 1 % 0} =
          ({1} : Set ℕ) := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.mod_zero]
        exact ⟨fun h ↦ h.2.2.2, fun h ↦ by subst n; simp [hlarge]⟩
      rw [hset, Set.ncard_singleton]
      simp only [Nat.cast_one, Nat.cast_zero, div_zero, zero_mul, sub_zero, abs_one]
      linarith [Real.one_le_sqrt.mpr hlarge]
    · exact abs_squarefree_residue_count_sub_le_of_one_le hq ha hlarge
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n % q = a % q} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro n hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    linarith [hn.2.1]
  rw [hset, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]
    positivity
  have hTail := abs_tsum_coprimeMoebiusTerm_sub_sum_le q 1 one_pos
  have hsum : ∑ d ∈ Finset.range (1 + 1), coprimeMoebiusTerm q d = 1 := by
    simp [Finset.sum_range_succ, coprimeMoebiusTerm]
  rw [hsum, Nat.cast_one, div_one] at hTail
  have hSeries : |∑' d : ℕ, coprimeMoebiusTerm q d| ≤ 2 := by
    rw [abs_le] at hTail ⊢
    constructor <;> linarith
  have hmain :
      ((6 / Real.pi ^ 2) / q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * X =
        (∑' d : ℕ, coprimeMoebiusTerm q d) * (X / q) := by
    rw [tsum_coprime_moebius_div_sq q hq]
    ring
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hxq := div_le_self hX hq₁
  have hxs : X ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [hmain, abs_mul, abs_of_nonneg (by positivity : 0 ≤ X / (q : ℝ))]
  calc
    _ ≤ 2 * (X / q) := mul_le_mul_of_nonneg_right hSeries (by positivity)
    _ ≤ 2 * X := by gcongr
    _ ≤ _ := by linarith [Real.sqrt_nonneg X]

end

end TauCeti
