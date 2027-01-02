/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.WeightMass
public import TauCeti.NumberTheory.SelbergSieve.AbsolutelyContinuous
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.BrunTitchmarsh.Diagonal
import TauCeti.NumberTheory.PrimeCounting

/-!
# Büthe's weighted prime count

Let `f ≥ 0` be absolutely continuous on `I = [x, x + y] ⊂ [0, ∞)`. Büthe's functional

`ρ_I(f) = ‖f‖₁ / (‖f‖_∞ + ‖f'‖₁)`,

with `‖f‖₁ = ∫_I |f|`, `‖f‖_∞ = sup_I |f|` and `‖f'‖₁ = ∫_I |f'|`, measures the effective length
of `I` seen through the weight `f`: it is at most `y`, with equality for nonzero constant
weights.
Büthe's weighted prime count says that if `ρ_I(f) > 1`, then

`∑_{p ∈ I} f(p) < 2 ‖f‖₁ / log ρ_I(f)`.

For `f ≡ 1` this is the bound `2 y / log y` for the number of primes in an interval of length
`y > 1`.

The proof normalises `f` by `‖f‖_∞ + ‖f'‖₁`, so that its mass becomes `Y = ρ_I(f)`, and sifts the
integers of `I` by the primes `p ≤ z`; the primes of `I` up to `z` are counted separately, at
most `π(z)` of them. With the weighted Selberg sieve the prime sum is then at most
`Y / S(z) + H₁(z)² / S(z)² + π(z)` times `‖f‖_∞ + ‖f'‖₁`, where
`S(z) = ∑_{n ≤ z} μ(n)² / φ(n)` and `H₁(z) = ∑_{n ≤ z} μ(n)² σ(n) / φ(n)`, and with the weighted
Eratosthenes sieve it is at most `Y ∏_{p ≤ z} (1 - 1 / p) + 2^{π(z)} + π(z)` times the same
factor. It remains to choose `z` with one of these below `2 Y / log Y`.

* For `Y > 4 · 10¹⁸` the choice `z = √Y / 2` works, by the explicit asymptotic for `S(z)` and
  the bound `H₁(z) ≤ 1.53 z` from `10⁹` on.
* For `1 < Y < 20000` (Eratosthenes) and `20000 ≤ Y ≤ 4 · 10¹⁸` (Selberg), Büthe chooses `z` by a
  computation, which enters here as the hypotheses `TauCeti.ButheSmallRangeVerified` and
  `TauCeti.ButheMediumRangeVerified`.

## Main results

* `TauCeti.butheRho`: Büthe's functional `ρ_I(f)`, with `TauCeti.butheRho_congr`,
  `TauCeti.butheRho_const_mul`, `TauCeti.butheRho_const`, `TauCeti.butheRho_le` and
  `TauCeti.butheRho_pos_iff`.
* `TauCeti.exists_div_add_sq_div_add_primeCounting_lt`: the choice of `z` for `Y > 4 · 10¹⁸`.
* `AbsolutelyContinuousOnInterval.sum_filter_prime_lt_two_mul_integral_div_log_butheRho`:
  Büthe's weighted prime count, under `TauCeti.ButheSmallRangeVerified` and
  `TauCeti.ButheMediumRangeVerified`.
* `TauCeti.card_filter_prime_Icc_lt_two_mul_div_log`: under the same two hypotheses, an interval
  `[x, x + y]` with `x ≥ 0` and `y > 1` contains fewer than `2 y / log y` primes.

## References

* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), 289–299, arXiv:1410.7561, Definition 4.1 and Theorem 4.3.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma Nat Nat.Prime Pointwise

namespace TauCeti

/-! ### Büthe's functional -/

/-- **Büthe's functional** `ρ_I(f) = ‖f‖₁ / (‖f‖_∞ + ‖f'‖₁)` on `I = [x, x + y]`: the integral
of `|f|` over `I`, divided by the supremum of `|f|` on `I` plus the integral of `|f'|` over `I`.
For `f = 0` the quotient is `0 / 0 = 0`, Büthe's convention `ρ_I(0) = 0`. -/
noncomputable def butheRho (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∫ t in x..x + y, |f t|) /
    (sSup ((fun t ↦ |f t|) '' Set.Icc x (x + y)) + ∫ t in x..x + y, |deriv f t|)

/-- The defining formula of `TauCeti.butheRho`. -/
theorem butheRho_def (f : ℝ → ℝ) (x y : ℝ) :
    butheRho f x y = (∫ t in x..x + y, |f t|) /
      (sSup ((fun t ↦ |f t|) '' Set.Icc x (x + y)) + ∫ t in x..x + y, |deriv f t|) := by
  rw [butheRho]

/-- Büthe's functional depends only on the weight on `I = [x, x + y]`: weights that agree there
have the same `ρ_I`, since their derivatives agree on the interior of `I`. -/
theorem butheRho_congr {f g : ℝ → ℝ} {x y : ℝ} (h : Set.EqOn f g (Set.uIcc x (x + y))) :
    butheRho f x y = butheRho g x y := by
  have hderiv : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc x (x + y) → |deriv f t| = |deriv g t| := by
    filter_upwards [MeasureTheory.Measure.ae_ne _ (max x (x + y))] with t hne ht
    have ht' : t ∈ Set.Ioo (min x (x + y)) (max x (x + y)) := ⟨ht.1, ht.2.lt_of_ne hne⟩
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht')
      fun s hs ↦ h (Set.Ioo_subset_Icc_self hs))]
  rw [butheRho_def, butheRho_def,
    intervalIntegral.integral_congr fun t ht ↦ congrArg abs (h ht),
    Set.image_congr fun t ht ↦ congrArg abs (h (Set.Icc_subset_uIcc ht)),
    intervalIntegral.integral_congr_ae hderiv]

/-- Büthe's functional is invariant under scaling: `ρ_I(c f) = ρ_I(f)` for `c ≠ 0`, since all
three norms scale by `|c|`. -/
@[simp]
theorem butheRho_const_mul (f : ℝ → ℝ) (x y : ℝ) {c : ℝ} (hc : c ≠ 0) :
    butheRho (fun t ↦ c * f t) x y = butheRho f x y := by
  have hc' : 0 < |c| := abs_pos.2 hc
  have himage : (fun t ↦ |c * f t|) '' Set.Icc x (x + y) =
      |c| • ((fun t ↦ |f t|) '' Set.Icc x (x + y)) := by
    rw [← Set.image_smul, Set.image_image]
    simp only [abs_mul, smul_eq_mul]
  rw [butheRho_def, butheRho_def, himage, Real.sSup_smul_of_nonneg hc'.le,
    deriv_const_mul_field']
  simp only [abs_mul, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_add]
  exact mul_div_mul_left _ _ hc'.ne'

/-- Büthe's functional of a nonzero constant is the length of the interval: `ρ_I(c) = y`. -/
@[simp]
theorem butheRho_const (x : ℝ) {y c : ℝ} (hy : 0 ≤ y) (hc : c ≠ 0) :
    butheRho (fun _ ↦ c) x y = y := by
  have hne : (Set.Icc x (x + y)).Nonempty := Set.nonempty_Icc.2 (by linarith)
  rw [butheRho_def, hne.image_const, csSup_singleton, deriv_const']
  simp only [abs_zero, intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const,
    add_sub_cancel_left, smul_eq_mul]
  exact mul_div_cancel_right₀ y (abs_ne_zero.2 hc)

/-- Büthe's convention for the zero weight: `ρ_I(0) = 0`. -/
@[simp]
theorem butheRho_zero (x y : ℝ) : butheRho (fun _ ↦ 0) x y = 0 := by
  simp [butheRho_def]

/-- Büthe's functional vanishes on the degenerate interval `[x, x]`. -/
@[simp]
theorem butheRho_zero_right (f : ℝ → ℝ) (x : ℝ) : butheRho f x 0 = 0 := by
  simp [butheRho_def]

/-- Büthe's functional is nonnegative. -/
theorem butheRho_nonneg (f : ℝ → ℝ) (x y : ℝ) : 0 ≤ butheRho f x y := by
  rw [butheRho_def]
  rcases le_total 0 y with hy | hy
  · have hnonneg (g : ℝ → ℝ) : 0 ≤ ∫ t in x..x + y, |g t| :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
    refine div_nonneg (hnonneg f) (add_nonneg (Real.sSup_nonneg ?_) (hnonneg _))
    rintro _ ⟨t, -, rfl⟩
    exact abs_nonneg _
  · -- for `y ≤ 0` the numerator and the denominator are both nonpositive
    rcases hy.eq_or_lt with rfl | hy
    · simp
    have hnonpos (g : ℝ → ℝ) : ∫ t in x..x + y, |g t| ≤ 0 := by
      rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
    rw [Set.Icc_eq_empty (by linarith), Set.image_empty, Real.sSup_empty, zero_add]
    exact div_nonneg_of_nonpos (hnonpos f) (hnonpos _)

/-- On an interval `I = [x, x + y]` of positive length, Büthe's functional of a continuous weight
is positive exactly when the weight is not identically zero on `I`. -/
theorem butheRho_pos_iff {f : ℝ → ℝ} {x y : ℝ} (hy : 0 < y)
    (hf : ContinuousOn f (Set.Icc x (x + y))) :
    0 < butheRho f x y ↔ ∃ t ∈ Set.Icc x (x + y), f t ≠ 0 := by
  have hxy : x < x + y := by linarith
  constructor
  · contrapose!
    intro h
    have hI : ∫ t in x..x + y, |f t| = 0 :=
      intervalIntegral.integral_zero_ae (.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le hxy.le] at ht
        rw [h t (Set.Ioc_subset_Icc_self ht), abs_zero])
    rw [butheRho_def, hI, zero_div]
  · rintro ⟨t, ht, hft⟩
    have hI : 0 < ∫ t in x..x + y, |f t| :=
      intervalIntegral.integral_pos hxy hf.abs (fun _ _ ↦ abs_nonneg _) ⟨t, ht, abs_pos.2 hft⟩
    have hsup : 0 < sSup ((fun t ↦ |f t|) '' Set.Icc x (x + y)) :=
      (abs_pos.2 hft).trans_le
        (le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨t, ht, rfl⟩)
    rw [butheRho_def]
    exact div_pos hI (add_pos_of_pos_of_nonneg hsup
      (intervalIntegral.integral_nonneg hxy.le fun _ _ ↦ abs_nonneg _))

/-- If `|f|` is bounded on `I = [x, x + y]` and `y ≥ 0`, then Büthe's functional is at most the
length of the interval: `ρ_I(f) ≤ y`, because `‖f‖₁ ≤ y ‖f‖_∞`. -/
theorem butheRho_le {f : ℝ → ℝ} {x y : ℝ} (hy : 0 ≤ y)
    (hf : BddAbove ((fun t ↦ |f t|) '' Set.Icc x (x + y))) : butheRho f x y ≤ y := by
  set M := sSup ((fun t ↦ |f t|) '' Set.Icc x (x + y))
  have hM (t : ℝ) (ht : t ∈ Set.Icc x (x + y)) : |f t| ≤ M := le_csSup hf ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (Set.left_mem_Icc.2 (by linarith)))
  have hV : 0 ≤ ∫ t in x..x + y, |deriv f t| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  have hI : ∫ t in x..x + y, |f t| ≤ M * y := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + y) (C := M)
      (f := fun t ↦ |f t|) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs, abs_abs]
        exact hM t (Set.Ioc_subset_Icc_self ht)
    rw [add_sub_cancel_left, abs_of_nonneg hy] at h
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le h)
  rw [butheRho_def]
  rcases (add_nonneg hM0 hV).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hy
  · rw [div_le_iff₀ h]
    nlinarith

/-! ### The computational ranges -/

/-- **Büthe's small range**: for every real `1 < Y < 20000` there is a real `z ≥ 1` with
`Y ∏_{p ≤ z} (1 - 1 / p) + 2^{π(z)} + π(z) < 2 Y / log Y`. This is a finite computation in
Büthe's proof of his weighted prime count; it is not proved here. -/
def ButheSmallRangeVerified : Prop :=
  ∀ Y : ℝ, 1 < Y → Y < 20000 → ∃ z : ℝ, 1 ≤ z ∧
    Y * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ)⁻¹) + 2 ^ π ⌊z⌋₊ +
        π ⌊z⌋₊ < 2 * Y / Real.log Y

/-- Unfolding `TauCeti.ButheSmallRangeVerified`. -/
theorem butheSmallRangeVerified_def :
    ButheSmallRangeVerified ↔ ∀ Y : ℝ, 1 < Y → Y < 20000 → ∃ z : ℝ, 1 ≤ z ∧
      Y * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ)⁻¹) + 2 ^ π ⌊z⌋₊ +
          π ⌊z⌋₊ < 2 * Y / Real.log Y :=
  Iff.rfl

/-- **Büthe's medium range**: for every real `20000 ≤ Y ≤ 4 · 10¹⁸` there is a real `z ≥ 1` with
`Y / S(z) + H₁(z)² / S(z)² + π(z) < 2 Y / log Y`, where `S(z) = ∑_{n ≤ z} μ(n)² / φ(n)` and
`H₁(z) = ∑_{n ≤ z} μ(n)² σ(n) / φ(n)`. This is a finite computation in Büthe's proof of his
weighted prime count; it is not proved here. -/
def ButheMediumRangeVerified : Prop :=
  ∀ Y : ℝ, 20000 ≤ Y → Y ≤ 4 * 10 ^ 18 → ∃ z : ℝ, 1 ≤ z ∧
    Y / ∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n +
        selbergWeightMass z ^ 2 / (∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n) ^ 2 + π ⌊z⌋₊ <
      2 * Y / Real.log Y

/-- Unfolding `TauCeti.ButheMediumRangeVerified`. -/
theorem butheMediumRangeVerified_def :
    ButheMediumRangeVerified ↔ ∀ Y : ℝ, 20000 ≤ Y → Y ≤ 4 * 10 ^ 18 → ∃ z : ℝ, 1 ≤ z ∧
      Y / ∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n +
          selbergWeightMass z ^ 2 / (∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n) ^ 2 + π ⌊z⌋₊ <
        2 * Y / Real.log Y :=
  Iff.rfl

/-! ### The large range -/

/-- From `10⁹` on, `(log z + 1.289)² < 0.0425 z`, since `(log z)² ≤ 4 √z` by
`Real.sq_log_mul_exp_one_le_sixteen_mul_sqrt`, and `z = (√z)² ≥ 10⁹`. -/
private theorem sq_log_add_lt {z : ℝ} (hz : 10 ^ 9 ≤ z) :
    (Real.log z + 1.289) ^ 2 < 0.0425 * z := by
  have h := Real.sq_log_mul_exp_one_le_sixteen_mul_sqrt (by linarith : (1 : ℝ) ≤ z)
  have he : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
  have hL : Real.log z ^ 2 ≤ 4 * √z := by nlinarith [sq_nonneg (Real.log z)]
  have hsz : √z ^ 2 = z := Real.sq_sqrt (by linarith)
  nlinarith [sq_nonneg (Real.log z - 1.289)]

/-- The Selberg bound at `z ≥ 10⁹` with `S(z)` replaced by `log z + 1.289` and `H₁(z)` by `1.53 z`
is below `2 Y / log Y` for `Y = 4 z²`. -/
private theorem four_mul_sq_div_add_sq_div_add_lt {z : ℝ} (hz : 10 ^ 9 ≤ z) :
    4 * z ^ 2 / (Real.log z + 1.289) + (1.53 * z) ^ 2 / (Real.log z + 1.289) ^ 2 + z <
      2 * (4 * z ^ 2) / Real.log (4 * z ^ 2) := by
  have hz0 : 0 < z := by linarith
  have hℓ : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog : Real.log (4 * z ^ 2) = 2 * (Real.log z + Real.log 2) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  set S₀ := Real.log z + 1.289 with hS₀_def
  set u := Real.log z + Real.log 2 with hu_def
  have hS₀ : 0 < S₀ := by rw [hS₀_def]; linarith
  have hu : 0 < u := by rw [hu_def]; linarith
  have hd : 0.59585 ≤ S₀ - u := by rw [hS₀_def, hu_def]; linarith
  have hS₀z : S₀ ^ 2 < 0.0425 * z := sq_log_add_lt hz
  -- clear the denominators `S₀²` and `2 u`
  have hzS₀ : 0 < z * S₀ := mul_pos hz0 hS₀
  have e1 : 4.7668 * z ^ 2 * S₀ ≤ 8 * z ^ 2 * S₀ * (S₀ - u) := by
    nlinarith [mul_pos hz0 hzS₀]
  have e2 : 4.6818 * z ^ 2 * u ≤ 4.6818 * z ^ 2 * S₀ := by
    nlinarith [sq_nonneg z, hd]
  have e3 : 2 * z * S₀ ^ 2 * u ≤ 2 * z * S₀ ^ 2 * S₀ := by
    nlinarith [mul_pos hzS₀ hS₀, hd]
  have e4 : 2 * z * S₀ ^ 2 * S₀ < 0.085 * z ^ 2 * S₀ := by
    nlinarith
  have hsplit : 4 * z ^ 2 / S₀ + (1.53 * z) ^ 2 / S₀ ^ 2 + z =
      (4 * z ^ 2 * S₀ + (1.53 * z) ^ 2 + z * S₀ ^ 2) / S₀ ^ 2 := by
    field_simp
  rw [hsplit, hlog, div_lt_div_iff₀ (pow_pos hS₀ 2) (mul_pos two_pos hu)]
  -- `4.7668 = 4.6818 + 0.085`, so the goal is the sum of `e1`, `e2`, `e3` and `e4`
  linarith

/-- **The sifting level for large `Y`.** For every real `Y > 4 · 10¹⁸` there is a real `z ≥ 1`
with `Y / S(z) + H₁(z)² / S(z)² + π(z) < 2 Y / log Y`, where
`S(z) = ∑_{n ≤ z} μ(n)² / φ(n)` and `H₁(z) = ∑_{n ≤ z} μ(n)² σ(n) / φ(n)`. -/
theorem exists_div_add_sq_div_add_primeCounting_lt {Y : ℝ} (hY : 4 * 10 ^ 18 < Y) :
    ∃ z : ℝ, 1 ≤ z ∧
      Y / ∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n +
          selbergWeightMass z ^ 2 / (∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n) ^ 2 + π ⌊z⌋₊ <
        2 * Y / Real.log Y := by
  have hY0 : 0 < Y := by linarith
  set z := √Y / 2 with hz_def
  have hsqrt : 2 * 10 ^ 9 < √Y := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hz : 10 ^ 9 ≤ z := by rw [hz_def]; linarith
  have hz0 : 0 < z := by linarith
  have hYz : Y = 4 * z ^ 2 := by rw [hz_def, div_pow, Real.sq_sqrt hY0.le]; ring
  refine ⟨z, by linarith, ?_⟩
  have hH0 : 0 ≤ selbergWeightMass z := by
    rw [selbergWeightMass_def]
    exact sum_nonneg fun n _ ↦ by positivity
  -- the inputs: the diagonal sum, the weight mass and the primes up to `z`
  have hS := log_add_le_sum_Icc_moebius_sq_div_totient hz
  have hS₀ : 0 < Real.log z + 1.289 := by linarith [Real.log_pos (by linarith : (1 : ℝ) < z)]
  have hH := selbergWeightMass_le hz
  have hπ : (π ⌊z⌋₊ : ℝ) ≤ z :=
    (Nat.cast_le.2 (Nat.primeCounting_le_self _)).trans (Nat.floor_le hz0.le)
  have h1 : Y / ∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n ≤ 4 * z ^ 2 / (Real.log z + 1.289) := by
    rw [hYz]
    exact div_le_div_of_nonneg_left (by positivity) hS₀ hS
  have h2 : selbergWeightMass z ^ 2 / (∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n) ^ 2 ≤
      (1.53 * z) ^ 2 / (Real.log z + 1.289) ^ 2 :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hH0 hH 2) (by positivity)
      (pow_le_pow_left₀ hS₀.le hS 2)
  have h3 := four_mul_sq_div_add_sq_div_add_lt hz
  rw [← hYz] at h1 h3
  linarith

end TauCeti

/-! ### The weighted prime count -/

namespace AbsolutelyContinuousOnInterval

variable {f : ℝ → ℝ}

/-- Under `ρ_I(f) > 1`, with `M` the supremum of `|f|` on `I = [x, x + y]`, the normalising
factor `M + ‖f'‖₁` of Büthe's functional is positive and `∫_I f = ‖f‖₁ = ρ_I(f) (M + ‖f'‖₁)`. -/
private theorem exists_bound_of_one_lt_butheRho {x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f x (x + y)) (hy : 0 ≤ y)
    (hf0 : ∀ t ∈ Set.Icc x (x + y), 0 ≤ f t) (hρ : 1 < TauCeti.butheRho f x y) :
    ∃ M : ℝ, (∀ t ∈ Set.Icc x (x + y), |f t| ≤ M) ∧ 0 ≤ ∫ t in x..x + y, |deriv f t| ∧
      0 < M + ∫ t in x..x + y, |deriv f t| ∧
      ∫ t in x..x + y, f t = TauCeti.butheRho f x y * (M + ∫ t in x..x + y, |deriv f t|) ∧
      ∫ t in x..x + y, |f t| = TauCeti.butheRho f x y * (M + ∫ t in x..x + y, |deriv f t|) := by
  have hxy : x ≤ x + y := by linarith
  have hbdd : BddAbove ((fun t ↦ |f t|) '' Set.Icc x (x + y)) := by
    have hcont : ContinuousOn f (Set.Icc x (x + y)) := Set.uIcc_of_le hxy ▸ hf.continuousOn
    exact (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  set M := sSup ((fun t ↦ |f t|) '' Set.Icc x (x + y))
  have hM (t : ℝ) (ht : t ∈ Set.Icc x (x + y)) : |f t| ≤ M := le_csSup hbdd ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (Set.left_mem_Icc.2 hxy))
  have hV : 0 ≤ ∫ t in x..x + y, |deriv f t| :=
    intervalIntegral.integral_nonneg hxy fun _ _ ↦ abs_nonneg _
  have hD : 0 < M + ∫ t in x..x + y, |deriv f t| := by
    refine (add_nonneg hM0 hV).lt_of_ne fun h ↦ ?_
    rw [TauCeti.butheRho_def, ← h, div_zero] at hρ
    exact absurd hρ (by norm_num)
  have hmass : ∫ t in x..x + y, |f t| =
      TauCeti.butheRho f x y * (M + ∫ t in x..x + y, |deriv f t|) := by
    rw [TauCeti.butheRho_def, div_mul_cancel₀ _ hD.ne']
  refine ⟨M, hM, hV, hD, ?_, hmass⟩
  rw [← hmass]
  exact intervalIntegral.integral_congr fun t ht ↦
    (abs_of_nonneg (hf0 t (Set.uIcc_of_le hxy ▸ ht))).symm

/-- Undoing the normalisation by `M + V`: a prime sum `T` with a sieve bound `(M + V) A + M N`,
where `A` is the main term of the sieve for mass `Y` and `N` counts the small primes, is below
`2 Y (M + V) / log Y` as soon as `A + N < 2 Y / log Y`. -/
private theorem lt_two_mul_div_log_of_le_mul_add {T M V A N Y : ℝ} (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hD : 0 < M + V) (hT : T ≤ (M + V) * A + M * N) (hlt : A + N < 2 * Y / Real.log Y) :
    T < 2 * (Y * (M + V)) / Real.log Y :=
  calc T ≤ (M + V) * A + M * N := hT
    _ ≤ (M + V) * (A + N) := by linarith [mul_nonneg hV hN]
    _ < (M + V) * (2 * Y / Real.log Y) := mul_lt_mul_of_pos_left hlt hD
    _ = 2 * (Y * (M + V)) / Real.log Y := by ring

/-- Büthe's weighted prime count from a sifting level `z` at which the Selberg bound
`Y / S(z) + H₁(z)² / S(z)² + π(z)` is below `2 Y / log Y`, for `Y = ρ_I(f)`. -/
private theorem sum_filter_prime_lt_of_selberg {x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f x (x + y)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf0 : ∀ t ∈ Set.Icc x (x + y), 0 ≤ f t) (hρ : 1 < TauCeti.butheRho f x y) {z : ℝ}
    (hz : 1 ≤ z)
    (hlt : TauCeti.butheRho f x y / ∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n +
        TauCeti.selbergWeightMass z ^ 2 / (∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 / φ n) ^ 2 + π ⌊z⌋₊ <
      2 * TauCeti.butheRho f x y / Real.log (TauCeti.butheRho f x y)) :
    ∑ p ∈ Icc ⌈x⌉₊ ⌊x + y⌋₊ with p.Prime, f p <
      2 * (∫ t in x..x + y, |f t|) / Real.log (TauCeti.butheRho f x y) := by
  obtain ⟨M, hM, hV, hD, hint, hmass⟩ := exists_bound_of_one_lt_butheRho hf hy hf0 hρ
  have h := hf.sum_filter_prime_modEq_le_integral_div_add 1 0 hx (by linarith) hf0 hM hz
  simp only [Nat.modEq_one, and_true, Nat.coprime_one_right_eq_true, filter_true, Nat.cast_one,
    one_mul] at h
  rw [← TauCeti.selbergWeightMass_def, hint] at h
  rw [hmass]
  exact lt_two_mul_div_log_of_le_mul_add hV (Nat.cast_nonneg _) hD
    (h.trans_eq (by ring)) hlt

/-- Büthe's weighted prime count from a sifting level `z` at which the Eratosthenes bound
`Y ∏_{p ≤ z} (1 - 1 / p) + 2^{π(z)} + π(z)` is below `2 Y / log Y`, for `Y = ρ_I(f)`. -/
private theorem sum_filter_prime_lt_of_eratosthenes {x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f x (x + y)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf0 : ∀ t ∈ Set.Icc x (x + y), 0 ≤ f t) (hρ : 1 < TauCeti.butheRho f x y) {z : ℝ}
    (hlt : TauCeti.butheRho f x y * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ)⁻¹) + 2 ^ π ⌊z⌋₊ +
        π ⌊z⌋₊ < 2 * TauCeti.butheRho f x y / Real.log (TauCeti.butheRho f x y)) :
    ∑ p ∈ Icc ⌈x⌉₊ ⌊x + y⌋₊ with p.Prime, f p <
      2 * (∫ t in x..x + y, |f t|) / Real.log (TauCeti.butheRho f x y) := by
  obtain ⟨M, hM, hV, hD, hint, hmass⟩ := exists_bound_of_one_lt_butheRho hf hy hf0 hρ
  have h := hf.sum_filter_prime_modEq_le_integral_div_mul_prod_add 1 0 z hx (by linarith) hf0 hM
  have hfilter : (Nat.primesLE ⌊z⌋₊).filter (¬· ∣ 1) = Nat.primesLE ⌊z⌋₊ :=
    filter_true_of_mem fun p hp ↦ (Nat.prime_of_mem_primesLE hp).not_dvd_one
  simp only [Nat.modEq_one, and_true, Nat.cast_one, div_one] at h
  rw [hfilter, hint] at h
  rw [hmass]
  exact lt_two_mul_div_log_of_le_mul_add hV (Nat.cast_nonneg _) hD
    (h.trans_eq (by ring)) hlt

/-- **Büthe's weighted prime count.** Let `f ≥ 0` be absolutely continuous on
`I = [x, x + y] ⊂ [0, ∞)` with `ρ_I(f) > 1`, where `ρ_I(f) = ‖f‖₁ / (‖f‖_∞ + ‖f'‖₁)` is
`TauCeti.butheRho`. Under Büthe's computations `TauCeti.ButheSmallRangeVerified` and
`TauCeti.ButheMediumRangeVerified`, the sum of `f` over the primes of `I` is less than
`2 ‖f‖₁ / log ρ_I(f)`. -/
theorem sum_filter_prime_lt_two_mul_integral_div_log_butheRho {x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f x (x + y)) (hsmall : TauCeti.ButheSmallRangeVerified)
    (hmed : TauCeti.ButheMediumRangeVerified) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf0 : ∀ t ∈ Set.Icc x (x + y), 0 ≤ f t) (hρ : 1 < TauCeti.butheRho f x y) :
    ∑ p ∈ Icc ⌈x⌉₊ ⌊x + y⌋₊ with p.Prime, f p <
      2 * (∫ t in x..x + y, |f t|) / Real.log (TauCeti.butheRho f x y) := by
  rcases lt_or_ge (TauCeti.butheRho f x y) 20000 with hY1 | hY1
  · -- the Eratosthenes form, for `ρ_I(f) < 20000`
    obtain ⟨z, -, hz⟩ := hsmall _ hρ hY1
    exact sum_filter_prime_lt_of_eratosthenes hf hx hy hf0 hρ hz
  -- the Selberg form, for `ρ_I(f) ≥ 20000`
  rcases le_or_gt (TauCeti.butheRho f x y) (4 * 10 ^ 18) with hY2 | hY2
  · obtain ⟨z, hz1, hz⟩ := hmed _ hY1 hY2
    exact sum_filter_prime_lt_of_selberg hf hx hy hf0 hρ hz1 hz
  · obtain ⟨z, hz1, hz⟩ := TauCeti.exists_div_add_sq_div_add_primeCounting_lt hY2
    exact sum_filter_prime_lt_of_selberg hf hx hy hf0 hρ hz1 hz

end AbsolutelyContinuousOnInterval

namespace TauCeti

/-- **Büthe's prime count in intervals.** Under Büthe's computations
`TauCeti.ButheSmallRangeVerified` and `TauCeti.ButheMediumRangeVerified`, for real `x ≥ 0` and
`y > 1` the interval `[x, x + y]` contains fewer than `2 y / log y` primes. -/
theorem card_filter_prime_Icc_lt_two_mul_div_log (hsmall : ButheSmallRangeVerified)
    (hmed : ButheMediumRangeVerified) {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y) :
    (#{p ∈ Icc ⌈x⌉₊ ⌊x + y⌋₊ | p.Prime} : ℝ) < 2 * y / Real.log y := by
  have hρ := butheRho_const x (by linarith : (0 : ℝ) ≤ y) one_ne_zero
  have h := (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    |>.sum_filter_prime_lt_two_mul_integral_div_log_butheRho hsmall hmed hx (by linarith)
      (fun _ _ ↦ zero_le_one) (hρ.symm ▸ hy)
  simpa [hρ] using h

end TauCeti
