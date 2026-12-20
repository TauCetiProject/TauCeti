/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, PDEAtlas Team
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.Holder

/-!
# The Gagliardo–Nirenberg inequality between `L^∞` and the top derivatives

Let `u` be a compactly supported `C^k` function on a finite-dimensional real normed space with
an additive Haar measure, and fix a family of directions `v i`. Every derivative of order
`j ≤ k` along these directions satisfies

`‖∂^j u‖_{L^{2k/j}} ≤ A ‖u‖_∞ ^ (1 - j / k) M ^ (j / k)`,

where `M` bounds the `L²` norms of the derivatives of order `k` along the same directions, and
the constant `A` depends only on `k`. For the coordinate directions of `ℝⁿ` this is the
homogeneous form of the Gagliardo–Nirenberg inequality with `q = ∞` and `r = 2`; neither the
dimension nor the number of directions enters the constant.

The proof integrates by parts against the signed power `s ↦ s |s| ^ (p - 2)`: for adjacent
directional derivatives `v = ∂u` and `w = ∂v` and `p > 2`,

`∫ |v| ^ p = -(p - 1) ∫ u w |v| ^ (p - 2)`,

and Hölder's inequality turns this into `‖v‖_p² ≤ (p - 1) ‖u‖_q ‖w‖_r` for `1/q + 1/r = 2/p`.
With the exponents `2k/j`, the largest norms `X j` of the derivatives of order `j` satisfy
`X j ² ≤ 2k X (j - 1) X (j + 1)`. Such a finite sequence is controlled by its endpoints, first
additively and then, after the rescaling `X j ↦ t ^ j X j`, multiplicatively.

## Main statements

* `TauCeti.hasDerivAt_mul_abs_rpow`: the derivative of the signed power `x ↦ x |x| ^ a`, `a > 0`.
* `TauCeti.integral_abs_rpow_eq_of_hasLineDerivAt`: the integration by parts identity above.
* `TauCeti.lpNorm_sq_le_of_hasLineDerivAt`: the adjacent-order estimate
  `‖v‖_p² ≤ (p - 1) ‖u‖_q ‖w‖_r`.
* `TauCeti.exists_le_mul_add_of_sq_le_mul` and `TauCeti.exists_le_mul_rpow_mul_rpow_of_sq_le_mul`:
  the additive and multiplicative endpoint bounds for sequences with
  `X j ² ≤ C X (j - 1) X (j + 1)`.
* `TauCeti.exists_lpNorm_iteratedFDeriv_le_mul_rpow_mul_rpow`: the interpolation inequality.

## Provenance

Adapted from `Real.hasDerivAt_mul_abs_rpow`, `integral_abs_rpow_derivative_eq`,
`lpNorm_derivative_sq_le`, `derivativeExponent_holder`, `exists_constant_of_adjacent_sq_le`,
`maxDerivativeLpNorm_sq_le` and `exists_constant_lpNorm_iteratedPartialDeriv_le` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Spaces/Sobolev/Inequalities/GagliardoNirenberg/{SignedPower,Adjacent,Exponents,
FiniteRecursion,Smooth}.lean`, Apache-2.0. Here the derivatives are Mathlib's `iteratedFDeriv`
along an arbitrary family of directions instead of iterated coordinate partial
derivatives on `ℝⁿ`, and the additive bound `A (‖u‖_∞ + M)` is sharpened to the multiplicative
one by rescaling the sequence of norms.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3)
  13 (1959), Lecture II.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Ch. 2, §2.1.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti

/-! ### The signed power -/

/-- The signed power `x ↦ x |x| ^ a` has derivative `(a + 1) |x| ^ a` away from `0`, and also
at `0` when `a ≥ 0`. -/
theorem hasDerivAt_mul_abs_rpow (x : ℝ) {a : ℝ} (h : x ≠ 0 ∨ 0 ≤ a) :
    HasDerivAt (fun x : ℝ ↦ x * |x| ^ a) ((a + 1) * |x| ^ a) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases (h.resolve_left (not_not.mpr rfl)).eq_or_lt with rfl | ha
    · simpa using hasDerivAt_id' (0 : ℝ)
    simp only [abs_zero, Real.zero_rpow ha.ne', mul_zero]
    refine HasDerivAt.of_isLittleO ?_
    simp only [zero_mul, sub_zero, smul_zero]
    have hsmall : (fun x : ℝ ↦ |x| ^ a) =o[nhds 0] fun _ ↦ (1 : ℝ) := by
      refine (Asymptotics.isLittleO_const_iff one_ne_zero).mpr ?_
      simpa only [abs_zero, Real.zero_rpow ha.ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr ha.le).tendsto (0 : ℝ)
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (nhds 0)).mul_isLittleO hsmall
  · convert (hasDerivAt_id x).mul ((hasDerivAt_abs hx).rpow_const (p := a)
      (Or.inl (abs_ne_zero.mpr hx))) using 1
    · rfl
    rw [Real.rpow_sub_one (abs_ne_zero.mpr hx)]
    rcases hx.lt_or_gt with hx | hx
    · simp [abs_of_neg hx, sign_neg hx]
      field_simp
      ring
    · simp [abs_of_pos hx, sign_pos hx]
      field_simp
      ring

/-! ### Lebesgue norms of powers and products -/

private theorem lpNorm_mul_le_mul_lpNorm {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} {q r s : ℝ≥0∞} [ENNReal.HolderTriple q r s] (hf : MemLp f q ν)
    (hg : MemLp g r ν) :
    lpNorm (fun x ↦ f x * g x) s ν ≤ lpNorm f q ν * lpNorm g r ν := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := r) (r := s)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  simpa only [ENNReal.toReal_mul, toReal_eLpNorm, Pi.smul_apply, smul_eq_mul, Pi.mul_def] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h

private theorem lpNorm_abs_rpow {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ}
    {q : ℝ≥0∞} {a : ℝ} (hf : AEStronglyMeasurable f ν) (ha : 0 < a) :
    lpNorm (fun x ↦ |f x| ^ a) q ν = lpNorm f (q * ENNReal.ofReal a) ν ^ a := by
  simpa only [Real.norm_eq_abs, ← ENNReal.toReal_rpow, toReal_eLpNorm] using
    congrArg ENNReal.toReal (eLpNorm_norm_rpow f hf ha (p := q))

private theorem integral_abs_rpow_eq_lpNorm_rpow {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : X → ℝ} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f ν) :
    ∫ x, |f x| ^ p ∂ν = lpNorm f (ENNReal.ofReal p) ν ^ p := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hp.ne',
    Real.rpow_one]

private theorem holderTriple_half {p : ℝ} (hp : 2 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (ENNReal.ofReal (p / (p - 2))) 1 := by
  have : 0 < p - 2 := by linarith
  constructor
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have heq : (p / 2)⁻¹ + (p / (p - 2))⁻¹ = 1 := by
    field_simp
    ring
  simp only [heq, ENNReal.ofReal_one, inv_one]

/-! ### Sequences controlled by adjacent products -/

private theorem le_of_sq_le_mul_add_mul {x a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : x ^ 2 ≤ d * (a + x) * b) : x ≤ (2 * d + 1) * (a + b) := by
  by_contra! hx
  have hax : a ≤ x := by nlinarith [mul_nonneg hd (add_nonneg ha hb)]
  have hxpos : 0 < x := by nlinarith [mul_nonneg hd (add_nonneg ha hb)]
  have hsq : x * x ≤ (2 * d * b) * x := by
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show a + x ≤ 2 * x by linarith) hd) hb]
  nlinarith [le_of_mul_le_mul_right hsq hxpos, mul_nonneg hd ha]

private theorem exists_le_mul_add_of_sq_le_mul_of_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℕ → ℝ, (∀ j ≤ k, 0 ≤ X j) →
      (∀ j, 0 < j → j < k → X j ^ 2 ≤ C * X (j - 1) * X (j + 1)) →
      ∀ j ≤ k, X j ≤ A * (X 0 + X k) := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun X hX _ j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    linarith [hX 0 le_rfl]
  | succ k ih =>
    obtain ⟨A, hA, hrec⟩ := ih
    refine ⟨A * (2 * (C * A) + 2), by nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ A)],
      fun X hX hadj j hj ↦ ?_⟩
    have hd : 0 ≤ C * A := mul_nonneg hC (by linarith)
    have hlow : ∀ i ≤ k, X i ≤ A * (X 0 + X k) :=
      hrec X (fun i hi ↦ hX i (by omega)) fun i hi hik ↦ hadj i hi (by omega)
    have h0 := hX 0 (by omega)
    have hk1 := hX (k + 1) le_rfl
    have hkb : X k ≤ (2 * (C * A) + 1) * (X 0 + X (k + 1)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · nlinarith
      refine le_of_sq_le_mul_add_mul h0 hk1 hd ?_
      calc X k ^ 2 ≤ C * X (k - 1) * X (k + 1) := hadj k hk (by omega)
        _ ≤ C * (A * (X 0 + X k)) * X (k + 1) := by
          gcongr
          exact hlow _ (by omega)
        _ = _ := by ring
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · calc X j ≤ A * (X 0 + X k) := hlow j (by omega)
        _ ≤ A * ((2 * (C * A) + 2) * (X 0 + X (k + 1))) := by gcongr; nlinarith
        _ = _ := by ring
    · obtain rfl : j = k + 1 := by omega
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (add_nonneg h0 hk1)]

/-- A finite nonnegative sequence with `X j ² ≤ C X (j - 1) X (j + 1)` in the interior is bounded
by a constant times the sum of its endpoints. The constant depends only on `C` and `k`. -/
theorem exists_le_mul_add_of_sq_le_mul (C : ℝ) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℕ → ℝ, (∀ j ≤ k, 0 ≤ X j) →
      (∀ j, 0 < j → j < k → X j ^ 2 ≤ C * X (j - 1) * X (j + 1)) →
      ∀ j ≤ k, X j ≤ A * (X 0 + X k) := by
  obtain ⟨A, hA, h⟩ := exists_le_mul_add_of_sq_le_mul_of_nonneg (le_max_right C 0) k
  refine ⟨A, hA, fun X hX hadj ↦ h X hX fun j hj hjk ↦ (hadj j hj hjk).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (hX _ (by omega))) (hX _ (by omega))

private theorem scaled_le {C A t : ℝ} {k : ℕ} {X : ℕ → ℝ} (ht : 0 < t)
    (hX : ∀ j ≤ k, 0 ≤ X j) (hadj : ∀ j, 0 < j → j < k → X j ^ 2 ≤ C * X (j - 1) * X (j + 1))
    (hA : ∀ X : ℕ → ℝ, (∀ j ≤ k, 0 ≤ X j) →
      (∀ j, 0 < j → j < k → X j ^ 2 ≤ C * X (j - 1) * X (j + 1)) →
      ∀ j ≤ k, X j ≤ A * (X 0 + X k)) {j : ℕ} (hj : j ≤ k) :
    t ^ j * X j ≤ A * (X 0 + t ^ k * X k) := by
  have h := hA (fun i ↦ t ^ i * X i) (fun i hi ↦ mul_nonneg (by positivity) (hX i hi))
    (fun i hi hik ↦ ?_) j hj
  · simpa using h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have := hadj (i + 1) hi hik
  simp only [Nat.succ_eq_add_one, add_tsub_cancel_right] at this ⊢
  calc (t ^ (i + 1) * X (i + 1)) ^ 2 = (t ^ (i + 1)) ^ 2 * X (i + 1) ^ 2 := by ring
    _ ≤ (t ^ (i + 1)) ^ 2 * (C * X i * X (i + 1 + 1)) := by gcongr
    _ = _ := by ring

private theorem le_zero_of_forall_pow_mul_le_bot {x A b : ℝ} {j k : ℕ} (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hjk : j < k) (h : ∀ t : ℝ, 0 < t → t ^ j * x ≤ A * (0 + t ^ k * b)) :
    x ≤ 0 := by
  by_contra! hx
  have hden : 0 < A * b + x := by positivity
  set t := x / (A * b + x)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by nlinarith [mul_nonneg hA hb])
  have htx : t * (A * b + x) = x := div_mul_cancel₀ _ hden.ne'
  have hpow : t ^ k ≤ t ^ j * t := by
    rw [← Nat.add_sub_of_le hjk.le, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht0.le ht1 (by omega)) (by positivity)
  have h1 : t ^ j * x ≤ t ^ j * (A * b * t) := by
    calc t ^ j * x ≤ A * (0 + t ^ k * b) := h t ht0
      _ ≤ A * (0 + t ^ j * t * b) := by
        rw [zero_add, zero_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hb) hA
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  nlinarith [mul_nonneg hA hb]

private theorem le_zero_of_forall_pow_mul_le_top {x A a : ℝ} {j k : ℕ} (hA : 0 ≤ A)
    (ha : 0 ≤ a) (hj : 0 < j) (h : ∀ t : ℝ, 0 < t → t ^ j * x ≤ A * (a + t ^ k * 0)) :
    x ≤ 0 := by
  by_contra! hx
  have ht1 : 1 ≤ (A * a + 1) / x + 1 := le_add_of_nonneg_left (by positivity)
  have h1 := h ((A * a + 1) / x + 1) (by linarith)
  have h2 : (A * a + 1) / x + 1 ≤ ((A * a + 1) / x + 1) ^ j := le_self_pow₀ ht1 hj.ne'
  have h3 : ((A * a + 1) / x + 1) * x = A * a + 1 + x := by field_simp
  nlinarith

private theorem le_mul_rpow_mul_rpow_of_forall_pow_mul_le {x A a b : ℝ} {j k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h : ∀ t : ℝ, 0 < t → t ^ j * x ≤ A * (a + t ^ k * b)) :
    x ≤ 2 * A * a ^ (1 - j / k : ℝ) * b ^ (j / k : ℝ) := by
  have hab : 0 < a / b := div_pos ha hb
  have hkR : (k : ℝ) ≠ 0 := by positivity
  have htk : ((a / b) ^ (1 / k : ℝ)) ^ k = a / b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hab.le, one_div_mul_cancel hkR, Real.rpow_one]
  have htj : ((a / b) ^ (1 / k : ℝ)) ^ j = (a / b) ^ (j / k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hab.le, one_div_mul_eq_div]
  have h1 := h _ (Real.rpow_pos_of_pos hab (1 / k : ℝ))
  rw [htk, htj, div_mul_cancel₀ _ hb.ne'] at h1
  have hθ : 0 < (a / b) ^ (j / k : ℝ) := Real.rpow_pos_of_pos hab _
  have heq : 2 * A * a ^ (1 - j / k : ℝ) * b ^ (j / k : ℝ) * (a / b) ^ (j / k : ℝ) =
      2 * A * a := by
    rw [Real.div_rpow ha.le hb.le, Real.rpow_sub ha, Real.rpow_one]
    field_simp
  refine le_of_mul_le_mul_right (a := (a / b) ^ (j / k : ℝ)) ?_ hθ
  rw [heq]
  linarith

/-- A finite nonnegative sequence with `X j ² ≤ C X (j - 1) X (j + 1)` in the interior satisfies
`X j ≤ A X 0 ^ (1 - j / k) X k ^ (j / k)`. The constant depends only on `C` and `k`. -/
theorem exists_le_mul_rpow_mul_rpow_of_sq_le_mul (C : ℝ) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ X : ℕ → ℝ, (∀ j ≤ k, 0 ≤ X j) →
      (∀ j, 0 < j → j < k → X j ^ 2 ≤ C * X (j - 1) * X (j + 1)) →
      ∀ j ≤ k, X j ≤ A * X 0 ^ (1 - j / k : ℝ) * X k ^ (j / k : ℝ) := by
  obtain ⟨A, hA, hrec⟩ := exists_le_mul_add_of_sq_le_mul C k
  refine ⟨2 * A, by positivity, fun X hX hadj j hj ↦ ?_⟩
  have hs (t : ℝ) (ht : 0 < t) := scaled_le ht hX hadj hrec hj
  have h0 := hX 0 (Nat.zero_le _)
  have hk := hX k le_rfl
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [CharP.cast_eq_zero, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    nlinarith
  rcases hj.eq_or_lt with rfl | hjk
  · have hj' : (j : ℝ) ≠ 0 := by positivity
    simp only [div_self hj', sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
    nlinarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hj0.trans hjk
  have hθ0 : (0 : ℝ) < j / k := by positivity
  have hθ1 : (0 : ℝ) < 1 - j / k := by
    rw [sub_pos, div_lt_one hkpos]; exact_mod_cast hjk
  have hA0 : 0 ≤ A := by linarith
  rcases h0.eq_or_lt with ha | ha
  · rw [← ha, Real.zero_rpow hθ1.ne', mul_zero, zero_mul]
    exact le_zero_of_forall_pow_mul_le_bot hA0 hk hjk fun t ht ↦ ha ▸ hs t ht
  rcases hk.eq_or_lt with hb | hb
  · rw [← hb, Real.zero_rpow hθ0.ne', mul_zero]
    exact le_zero_of_forall_pow_mul_le_top hA0 h0 hj0 fun t ht ↦ hb ▸ hs t ht
  exact le_mul_rpow_mul_rpow_of_forall_pow_mul_le ha hb (hj0.trans hjk) hs

/-! ### The exponents `2k/j` -/

section Exponents

variable {k j : ℕ}

/-- The interpolation exponent `2k/j`, infinite at `j = 0`. -/
private noncomputable def gnExponent (k j : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (j / (2 * k)))⁻¹

private theorem gnExponent_eq (hk : 0 < k) (hj : 0 < j) :
    gnExponent k j = ENNReal.ofReal (2 * k / j) := by
  rw [gnExponent, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

private theorem gnExponent_holderTriple (hk : 0 < k) :
    ENNReal.HolderTriple (gnExponent k j) (gnExponent k (j + 2))
      (ENNReal.ofReal ((2 * k / (j + 1 : ℕ)) / 2)) := by
  constructor
  simp only [gnExponent, inv_inv]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

end Exponents

/-! ### Adjacent directional derivatives -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section IteratedFDeriv

variable {u : E → ℝ} {k j : ℕ}

private theorem continuous_iteratedFDeriv_apply (hu : ContDiff ℝ k u) (hj : j ≤ k)
    (m : Fin j → E) : Continuous fun x ↦ iteratedFDeriv ℝ j u x m :=
  (continuous_eval_const m).comp (hu.continuous_iteratedFDeriv (by exact_mod_cast hj))

private theorem hasCompactSupport_iteratedFDeriv_apply (huc : HasCompactSupport u)
    (m : Fin j → E) : HasCompactSupport fun x ↦ iteratedFDeriv ℝ j u x m :=
  (huc.iteratedFDeriv (𝕜 := ℝ) j).comp_left
    (g := fun T : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ ↦ T m) (by simp)

private theorem hasLineDerivAt_iteratedFDeriv_apply (hu : ContDiff ℝ k u) (hj : j < k)
    (m : Fin j → E) (e x : E) :
    HasLineDerivAt ℝ (fun y ↦ iteratedFDeriv ℝ j u y m)
      (iteratedFDeriv ℝ (j + 1) u x (Fin.cons e m)) x e := by
  have hd := (hu.differentiable_iteratedFDeriv (by exact_mod_cast hj)) x
  rw [iteratedFDeriv_succ_apply_left]
  simpa using (hd.hasFDerivAt.continuousMultilinear_apply_const m).hasLineDerivAt e

end IteratedFDeriv

/-- A line derivative of a compactly supported function is compactly supported. -/
private theorem hasCompactSupport_of_hasLineDerivAt {v w : E → ℝ} {e : E}
    (hvc : HasCompactSupport v) (hdv : ∀ x, HasLineDerivAt ℝ v (w x) x e) :
    HasCompactSupport w := by
  refine hvc.mono' fun x hx ↦ ?_
  by_contra h
  have hc : Filter.Tendsto (fun t : ℝ ↦ x + t • e) (nhds 0) (nhds x) := by
    simpa using (by fun_prop : Continuous fun t : ℝ ↦ x + t • e).tendsto 0
  have hev : (fun t : ℝ ↦ v (x + t • e)) =ᶠ[nhds 0] fun _ ↦ 0 :=
    hc.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
  exact hx (HasDerivAt.unique (hdv x)
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Testing a derivative against its signed power relates three adjacent derivatives: if
`v = ∂u` and `w = ∂v` in a direction `e`, with `v` compactly supported, then
`∫ |v| ^ p = -(p - 1) ∫ u w |v| ^ (p - 2)` for every real `p ≥ 2`. -/
theorem integral_abs_rpow_eq_of_hasLineDerivAt {u v w : E → ℝ} {e : E} {p : ℝ} (hp : 2 ≤ p)
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (hvc : HasCompactSupport v)
    (hdu : ∀ x, HasLineDerivAt ℝ u (v x) x e) (hdv : ∀ x, HasLineDerivAt ℝ v (w x) x e) :
    ∫ x, |v x| ^ p ∂μ = -(p - 1) * ∫ x, u x * w x * |v x| ^ (p - 2) ∂μ := by
  have hpow : Continuous fun x ↦ |v x| ^ (p - 2) :=
    hv.abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hG (x : E) : HasLineDerivAt ℝ (fun x ↦ v x * |v x| ^ (p - 2))
      ((p - 1) * |v x| ^ (p - 2) * w x) x e := by
    have h := (hasDerivAt_mul_abs_rpow (v (x + (0 : ℝ) • e))
      (Or.inr (by linarith : 0 ≤ p - 2))).comp 0 (hdv x)
    simpa only [HasLineDerivAt, zero_smul, add_zero, Function.comp_def,
      show p - 2 + 1 = p - 1 by ring] using h
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := μ)
    ((hv.mul (hv.mul hpow)).integrable_of_hasCompactSupport hvc.mul_right)
    ((hu.mul ((continuous_const.mul hpow).mul hw)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_hasLineDerivAt hvc hdv).mul_left.mul_left)
    ((hu.mul (hv.mul hpow)).integrable_of_hasCompactSupport hvc.mul_right.mul_left)
    (fun x _ ↦ hdu x) (fun x _ ↦ hG x)
  have hpower (x : E) : v x * (v x * |v x| ^ (p - 2)) = |v x| ^ p := by
    rcases eq_or_ne (v x) 0 with hx | hx
    · simp [hx, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add (abs_pos.mpr hx)]
      norm_num
  have hright : ∫ x, u x * ((p - 1) * |v x| ^ (p - 2) * w x) ∂μ =
      (p - 1) * ∫ x, u x * w x * |v x| ^ (p - 2) ∂μ := by
    rw [← integral_const_mul]
    congr 1 with x
    ring
  change ∫ x, u x * ((p - 1) * |v x| ^ (p - 2) * w x) ∂μ =
    -∫ x, v x * (v x * |v x| ^ (p - 2)) ∂μ at hibp
  simp only [hpower, hright] at hibp
  linarith

/-- The `L^p` integral of `|v|` is at most `(p - 1)` times the `L¹` norm of the product with the
power, for adjacent directional derivatives as in
`TauCeti.integral_abs_rpow_eq_of_hasLineDerivAt`. -/
private theorem lpNorm_rpow_le_of_hasLineDerivAt {u v w : E → ℝ} {e : E} {p : ℝ} (hp : 2 ≤ p)
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (hvc : HasCompactSupport v)
    (hdu : ∀ x, HasLineDerivAt ℝ u (v x) x e) (hdv : ∀ x, HasLineDerivAt ℝ v (w x) x e) :
    lpNorm v (ENNReal.ofReal p) μ ^ p ≤
      (p - 1) * lpNorm (fun x ↦ u x * w x * |v x| ^ (p - 2)) 1 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ u x * w x * |v x| ^ (p - 2)) μ :=
    ((hu.mul hw).mul (hv.abs.rpow_const fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable
  rw [← integral_abs_rpow_eq_lpNorm_rpow (by linarith) hv.aestronglyMeasurable,
    integral_abs_rpow_eq_of_hasLineDerivAt hp hu hv hw hvc hdu hdv,
    lpNorm_one_eq_integral_norm hmeas, neg_mul]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_of_pos (by linarith : 0 < p - 1)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq (by simp))
    (by linarith)

/-- **Adjacent-order interpolation.** If `v = ∂u` and `w = ∂v` in a direction `e`, with `u` and
`v` compactly supported, `p ≥ 2` and `1/q + 1/r = 2/p`, then `‖v‖_p² ≤ (p - 1) ‖u‖_q ‖w‖_r`.
The exponent `q` may be infinite. -/
theorem lpNorm_sq_le_of_hasLineDerivAt {u v w : E → ℝ} {e : E} {p : ℝ} {q r : ℝ≥0∞}
    [ENNReal.HolderTriple q r (ENNReal.ofReal (p / 2))] (hp : 2 ≤ p)
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    (hdu : ∀ x, HasLineDerivAt ℝ u (v x) x e) (hdv : ∀ x, HasLineDerivAt ℝ v (w x) x e) :
    lpNorm v (ENNReal.ofReal p) μ ^ 2 ≤ (p - 1) * lpNorm u q μ * lpNorm w r μ := by
  have huLp : MemLp u q μ := hu.memLp_of_hasCompactSupport huc
  have hwLp : MemLp w r μ :=
    hw.memLp_of_hasCompactSupport (hasCompactSupport_of_hasLineDerivAt hvc hdv)
  rcases hp.eq_or_lt with rfl | hp
  · have hH := lpNorm_mul_le_mul_lpNorm (ν := μ) (s := ENNReal.ofReal (2 / 2)) huLp hwLp
    have h := lpNorm_rpow_le_of_hasLineDerivAt (μ := μ) le_rfl hu hv hw hvc hdu hdv
    norm_num at hH h ⊢
    linarith
  have h2 : 0 < p - 2 := by linarith
  have := holderTriple_half hp
  have huw : MemLp (fun x ↦ u x * w x) (ENNReal.ofReal (p / 2)) μ := huLp.mul hwLp
  have hpow : MemLp (fun x ↦ |v x| ^ (p - 2)) (ENNReal.ofReal (p / (p - 2))) μ :=
    (hv.abs.rpow_const fun _ ↦ Or.inr h2.le).memLp_of_hasCompactSupport
      (hvc.comp_left (g := fun y : ℝ ↦ |y| ^ (p - 2)) (by simp [Real.zero_rpow h2.ne']))
  have hexp : ENNReal.ofReal (p / (p - 2)) * ENNReal.ofReal (p - 2) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_pos (by linarith) h2).le, div_mul_cancel₀ _ h2.ne']
  have hH := lpNorm_mul_le_mul_lpNorm (s := 1) huw hpow
  rw [lpNorm_abs_rpow hv.aestronglyMeasurable h2, hexp] at hH
  set N := lpNorm v (ENNReal.ofReal p) μ
  have hN0 : 0 ≤ N := lpNorm_nonneg
  have hest : N ^ p ≤ ((p - 1) * lpNorm u q μ * lpNorm w r μ) * N ^ (p - 2) := by
    refine (lpNorm_rpow_le_of_hasLineDerivAt hp.le hu hv hw hvc hdu hdv).trans ?_
    calc (p - 1) * lpNorm (fun x ↦ u x * w x * |v x| ^ (p - 2)) 1 μ
        ≤ (p - 1) * ((lpNorm u q μ * lpNorm w r μ) * N ^ (p - 2)) :=
          mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_right
            (lpNorm_mul_le_mul_lpNorm huLp hwLp) (Real.rpow_nonneg hN0 _))) (by linarith)
      _ = _ := by ring
  rcases hN0.eq_or_lt with hN | hN
  · rw [← hN, sq, zero_mul]
    exact mul_nonneg (mul_nonneg (by linarith) lpNorm_nonneg) lpNorm_nonneg
  · rw [show N ^ p = N ^ 2 * N ^ (p - 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN]; norm_num] at hest
    exact le_of_mul_le_mul_right hest (by positivity)

/-! ### Derivatives along finitely many directions -/

section Directions

variable {ι : Type*} {u : E → ℝ} {k j : ℕ}

/-- The largest `L^{2k/j}` norm of a derivative of order `j` along the directions `v`. -/
private noncomputable def maxNorm [Fintype ι] [Nonempty ι] (μ : Measure E) (v : ι → E) (k j : ℕ)
    (u : E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : Fin j → ι ↦
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l)) (gnExponent k j) μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem le_maxNorm [Fintype ι] [Nonempty ι] (v : ι → E) (w : Fin j → ι) :
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l)) (gnExponent k j) μ ≤
      maxNorm μ v k j u :=
  Finset.le_sup' (fun w : Fin j → ι ↦
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l)) (gnExponent k j) μ)
    (Finset.mem_univ w)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem maxNorm_nonneg [Fintype ι] [Nonempty ι] (v : ι → E) : 0 ≤ maxNorm μ v k j u :=
  lpNorm_nonneg.trans (le_maxNorm (μ := μ) (k := k) (u := u) v (Classical.arbitrary _))

private theorem maxNorm_sq_le [Fintype ι] [Nonempty ι] (v : ι → E) (hu : ContDiff ℝ k u)
    (huc : HasCompactSupport u) (hjk : j + 1 < k) :
    maxNorm μ v k (j + 1) u ^ 2 ≤
      2 * k * maxNorm μ v k j u * maxNorm μ v k (j + 2) u := by
  have hk : 0 < k := by omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w : Fin (j + 1) → ι ↦
    lpNorm (fun x ↦ iteratedFDeriv ℝ (j + 1) u x fun l ↦ v (w l)) (gnExponent k (j + 1)) μ
  have hcons {m : ℕ} (i : ι) (w' : Fin m → ι) :
      (Fin.cons (v i) (fun l ↦ v (w' l)) : Fin (m + 1) → E) =
        fun l ↦ v ((Fin.cons i w' : Fin (m + 1) → ι) l) :=
    (Fin.comp_cons v i w').symm
  have hp : 2 < 2 * (k : ℝ) / (j + 1 : ℕ) := by
    rw [lt_div_iff₀ (by positivity)]; push_cast
    nlinarith [show ((j : ℝ) + 1 + 1) ≤ k by exact_mod_cast hjk]
  have := gnExponent_holderTriple (j := j) hk
  have hest := lpNorm_sq_le_of_hasLineDerivAt (μ := μ) (e := v (w 0))
    (q := gnExponent k j) (r := gnExponent k (j + 2)) hp.le
    (continuous_iteratedFDeriv_apply hu (by omega) (fun l ↦ v (Fin.tail w l)))
    (continuous_iteratedFDeriv_apply hu (by omega) (fun l ↦ v (w l)))
    (continuous_iteratedFDeriv_apply hu (by omega)
      (fun l ↦ v ((Fin.cons (w 0) w : Fin (j + 2) → ι) l)))
    (hasCompactSupport_iteratedFDeriv_apply huc _) (hasCompactSupport_iteratedFDeriv_apply huc _)
    (fun x ↦ by
      have h := hasLineDerivAt_iteratedFDeriv_apply hu (by omega)
        (fun l ↦ v (Fin.tail w l)) (v (w 0)) x
      rwa [hcons, Fin.cons_self_tail] at h)
    (fun x ↦ by
      have h := hasLineDerivAt_iteratedFDeriv_apply hu (by omega)
        (fun l ↦ v (w l)) (v (w 0)) x
      rwa [hcons] at h)
  have hcoeff : 2 * (k : ℝ) / (j + 1 : ℕ) - 1 ≤ 2 * k := by
    have := div_le_self (by positivity : 0 ≤ 2 * (k : ℝ)) (by simp : (1 : ℝ) ≤ (j + 1 : ℕ))
    linarith
  rw [maxNorm, hw, gnExponent_eq hk (by omega)]
  refine hest.trans (mul_le_mul (mul_le_mul hcoeff (le_maxNorm (μ := μ) v _) lpNorm_nonneg
    (by positivity)) (le_maxNorm (μ := μ) (j := j + 2) v _) lpNorm_nonneg
    (mul_nonneg (by positivity) (maxNorm_nonneg v)))

private theorem lpNorm_iteratedFDeriv_le_of_finite [Finite ι] (v : ι → E) {A : ℝ} (hA : 0 ≤ A)
    (hrec : ∀ X : ℕ → ℝ, (∀ j ≤ k, 0 ≤ X j) →
      (∀ j, 0 < j → j < k → X j ^ 2 ≤ 2 * k * X (j - 1) * X (j + 1)) →
      ∀ j ≤ k, X j ≤ A * X 0 ^ (1 - j / k : ℝ) * X k ^ (j / k : ℝ))
    (hu : ContDiff ℝ k u) (huc : HasCompactSupport u) {M : ℝ}
    (hM : ∀ w : Fin k → ι, lpNorm (fun x ↦ iteratedFDeriv ℝ k u x fun l ↦ v (w l)) 2 μ ≤ M)
    (hj : j ≤ k) (w : Fin j → ι) :
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l)) (ENNReal.ofReal (2 * k / j)) μ ≤
      A * lpNorm u ⊤ μ ^ (1 - j / k : ℝ) * M ^ (j / k : ℝ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [Nat.cast_zero, div_zero, zero_div, sub_zero, Real.rpow_zero, Real.rpow_one,
      mul_one, ENNReal.ofReal_zero, lpNorm_exponent_zero]
    exact mul_nonneg hA lpNorm_nonneg
  have : Nonempty ι := ⟨w ⟨0, hj0⟩⟩
  have := Fintype.ofFinite ι
  have hk : 0 < k := hj0.trans_le hj
  have hX := hrec (fun i ↦ maxNorm μ v k i u) (fun i _ ↦ maxNorm_nonneg v)
    (fun i hi hik ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simpa using maxNorm_sq_le (μ := μ) v hu huc hik) j hj
  have h0 : maxNorm μ v k 0 u ≤ lpNorm u ⊤ μ :=
    Finset.sup'_le _ _ fun w _ ↦ by simp [gnExponent]
  have hMk : maxNorm μ v k k u ≤ M := Finset.sup'_le _ _ fun w _ ↦ by
    simpa [gnExponent_eq hk hk, show 2 * (k : ℝ) / k = 2 by field_simp] using hM w
  calc _ = lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l)) (gnExponent k j) μ := by
        rw [gnExponent_eq hk hj0]
    _ ≤ maxNorm μ v k j u := le_maxNorm v w
    _ ≤ _ := hX
    _ ≤ _ := by
      have hθ : (0 : ℝ) ≤ j / k := by positivity
      have hθ1 : (0 : ℝ) ≤ 1 - j / k :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (maxNorm_nonneg v) h0 hθ1) hA)
        (Real.rpow_le_rpow (maxNorm_nonneg v) hMk hθ) (Real.rpow_nonneg (maxNorm_nonneg v) _)
        (mul_nonneg hA (Real.rpow_nonneg lpNorm_nonneg _))

/-- **The Gagliardo–Nirenberg inequality between `L^∞` and the derivatives of order `k`.** Let
`u` be a compactly supported `C^k` function and `v` a family of directions, and let `M`
bound the `L²` norms of all derivatives `∂_{v w₁} ⋯ ∂_{v w_k} u` of order `k`. Then every
derivative of order `j ≤ k` along the same directions satisfies
`‖∂_{v w₁} ⋯ ∂_{v w_j} u‖_{2k/j} ≤ A ‖u‖_∞ ^ (1 - j / k) M ^ (j / k)`. The constant `A` depends
only on `k`, not on `u`, `v`, `μ` or the dimension of `E`. -/
theorem exists_lpNorm_iteratedFDeriv_le_mul_rpow_mul_rpow (v : ι → E) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : E → ℝ, ContDiff ℝ k u → HasCompactSupport u → ∀ M : ℝ,
      (∀ w : Fin k → ι, lpNorm (fun x ↦ iteratedFDeriv ℝ k u x fun l ↦ v (w l)) 2 μ ≤ M) →
      ∀ j ≤ k, ∀ w : Fin j → ι,
        lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l)) (ENNReal.ofReal (2 * k / j)) μ ≤
          A * lpNorm u ⊤ μ ^ (1 - j / k : ℝ) * M ^ (j / k : ℝ) := by
  obtain ⟨A, hA, hrec⟩ := exists_le_mul_rpow_mul_rpow_of_sq_le_mul (2 * k) k
  refine ⟨A, hA, fun u hu huc M hM j hj w ↦ ?_⟩
  have : Finite (Set.range w) := Set.finite_range w
  simpa using lpNorm_iteratedFDeriv_le_of_finite (μ := μ) (fun i : Set.range w ↦ v i) hA hrec hu
    huc (fun w' ↦ hM fun l ↦ w' l) hj fun l ↦ ⟨w l, l, rfl⟩

end Directions

end TauCeti
