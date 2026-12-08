/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Growth

/-!
# The formal Borel transform of level `k`

The formal Borel transform of level `k > 0` sends the series `∑ aₙ xⁿ` to the series
`∑ aₙ ξⁿ / Γ(1 + n / k)`. At level one it divides the `n`-th coefficient by `n!`. It lowers the
Gevrey order of a series by `1 / k`, so that a series is Gevrey of order `1 / k` exactly when its
Borel transform of level `k` has a positive radius of convergence.

The comparison of `Γ(1 + n / k)` with `(n!)^(1 / k)` uses the bounds
`(x / e) ^ x ≤ Γ(x + 1) ≤ 2 (2 x / e) ^ x` and `(n / e) ^ n ≤ n! ≤ n ^ n`: the two sequences
agree up to geometric factors.

The statements are for `k ≥ 0`, where the junk value `n / 0 = 0` makes the transform of level `0`
the identity; the levels of the theory are the `k > 0`.

## Main definitions

* `TauCeti.borelTransform k a`: the coefficients `(Γ(1 + n / k))⁻¹ • a n` of the formal Borel
  transform of level `k`.

## Main results

* `Real.Gamma_one_add_natCast_div_le`,
  `Real.pow_mul_factorial_rpow_le_Gamma_one_add_natCast_div`: `Γ(1 + n / k)` lies between
  geometric multiples of `(n!)^(1 / k)`.
* `TauCeti.isGevrey_Gamma_one_add_div`, `TauCeti.isGevrey_inv_Gamma_one_add_div`: the sequence
  `Γ(1 + n / k)` is Gevrey of order `1 / k`, and its inverse of order `-(1 / k)`.
* `TauCeti.IsGevrey.borelTransform`, `TauCeti.isGevrey_borelTransform_iff`: the Borel transform
  of level `k` of `a` is Gevrey of order `s` exactly when `a` is Gevrey of order `s + 1 / k`.
* `TauCeti.isGevrey_zero_iff_radius_ofScalars_pos`: a scalar series is Gevrey of order `0`
  exactly when it has a positive radius of convergence.
* `TauCeti.isGevrey_iff_radius_borelTransform_pos`: a complex series is Gevrey of order `1 / k`
  exactly when its Borel transform of level `k` has a positive radius of convergence.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definition 5.3.3 (i), p. 148,
  and Definition 5.3.6 (i), p. 152.
-/

public section

open scoped Nat

namespace Real

/-- The power `n / k` of `c n / k`, split into a geometric factor and a power of `n ^ n`. -/
private theorem mul_natCast_div_rpow {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (n : ℕ) :
    (c * (n / k)) ^ ((n : ℝ) / k) = ((c / k) ^ (1 / k)) ^ n * ((n : ℝ) ^ n) ^ (1 / k) := by
  have h : c * (n / k) = c / k * n := by ring
  rw [h, mul_rpow (by positivity) (Nat.cast_nonneg n)]
  congr 1
  · rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    ring
  · rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring

/-- For `k ≥ 0`, `Γ(1 + n / k)` is at most a geometric multiple of `(n!)^(1 / k)`. -/
theorem Gamma_one_add_natCast_div_le {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    Gamma (1 + n / k) ≤ 2 * ((2 / k) ^ (1 / k)) ^ n * (n ! : ℝ) ^ (1 / k) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp
  have hexp : exp (-((n : ℝ) / k)) = exp (-n) ^ (1 / k) := by
    rw [← exp_mul]
    congr 1
    ring
  have hfac : (n : ℝ) ^ n * exp (-n) ≤ n ! := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
    exact (div_le_iff₀ (by positivity)).1 (pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
  rw [add_comm]
  refine (Gamma_add_one_le_two_mul_rpow_mul_exp_neg (by positivity)).trans ?_
  rw [mul_natCast_div_rpow zero_le_two hk, hexp, mul_assoc _ _ (exp (-n) ^ (1 / k)),
    ← mul_rpow (by positivity) (exp_pos _).le, mul_assoc]
  gcongr

/-- For `k ≥ 0`, `Γ(1 + n / k)` is at least a geometric multiple of `(n!)^(1 / k)`. -/
theorem pow_mul_factorial_rpow_le_Gamma_one_add_natCast_div {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    ((1 / k) ^ (1 / k) * exp (-(1 / k))) ^ n * (n ! : ℝ) ^ (1 / k) ≤ Gamma (1 + n / k) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp
  have h := mul_natCast_div_rpow zero_le_one hk n
  rw [one_mul] at h
  have hexp : exp (-(1 / k)) ^ n = exp (-((n : ℝ) / k)) := by
    rw [← exp_natCast_mul]
    congr 1
    ring
  have hfac : (n ! : ℝ) ^ (1 / k) ≤ ((n : ℝ) ^ n) ^ (1 / k) :=
    rpow_le_rpow (by positivity) (by exact_mod_cast n.factorial_le_pow) (by positivity)
  rw [add_comm]
  refine le_trans ?_ (rpow_mul_exp_neg_le_Gamma_add_one (by positivity))
  rw [h, mul_pow, hexp, mul_right_comm]
  gcongr

/-- For `x > 0`, the inverse of `Γ(1 - x)` is at most `Γ(x)` in absolute value, by the
reflection formula. -/
theorem abs_inv_Gamma_one_sub_le {x : ℝ} (hx : 0 < x) : |(Gamma (1 - x))⁻¹| ≤ Gamma x := by
  have hΓ := Gamma_pos_of_pos hx
  by_cases h0 : Gamma (1 - x) = 0
  · simpa [h0] using hΓ.le
  have h := Gamma_mul_Gamma_one_sub x
  have hs : sin (π * x) ≠ 0 := fun hs ↦ by
    rw [hs, div_zero] at h
    exact h0 ((mul_eq_zero.1 h).resolve_left hΓ.ne')
  have h' : (Gamma (1 - x))⁻¹ = Gamma x * sin (π * x) / π := by
    rw [eq_div_iff hs] at h
    rw [eq_div_iff pi_pos.ne', inv_mul_eq_iff_eq_mul₀ h0]
    linear_combination -h
  rw [h', abs_div, abs_mul, abs_of_pos hΓ, abs_of_pos pi_pos, div_le_iff₀ pi_pos]
  calc Gamma x * |sin (π * x)| ≤ Gamma x * 1 := by gcongr; exact abs_sin_le_one _
    _ ≤ Gamma x * π := by gcongr; linarith [two_le_pi]

end Real

namespace TauCeti

open Real

section Def

variable {E : Type*}

/-- The formal Borel transform of level `k`, `xⁿ ↦ ξⁿ / Γ(1 + n / k)`, on coefficient
sequences. -/
noncomputable def borelTransform [SMul ℝ E] (k : ℝ) (a : ℕ → E) (n : ℕ) : E :=
  (Real.Gamma (1 + n / k))⁻¹ • a n

theorem borelTransform_apply [SMul ℝ E] (k : ℝ) (a : ℕ → E) (n : ℕ) :
    borelTransform k a n = (Real.Gamma (1 + n / k))⁻¹ • a n := (rfl)

@[simp]
theorem borelTransform_apply_zero [MulAction ℝ E] (k : ℝ) (a : ℕ → E) :
    borelTransform k a 0 = a 0 := by
  simp [borelTransform_apply]

/-- The Borel transform of level one divides the `n`-th coefficient by `n!`. -/
theorem borelTransform_one_apply [SMul ℝ E] (a : ℕ → E) (n : ℕ) :
    borelTransform 1 a n = (n ! : ℝ)⁻¹ • a n := by
  rw [borelTransform_apply, div_one, add_comm, Real.Gamma_nat_eq_factorial]

end Def

/-- For `k ≥ 0`, the sequence `Γ(1 + n / k)` is Gevrey of order `1 / k`. -/
theorem isGevrey_Gamma_one_add_div {k : ℝ} (hk : 0 ≤ k) :
    IsGevrey (1 / k) fun n : ℕ ↦ Real.Gamma (1 + n / k) :=
  isGevrey_iff.2 ⟨2, (2 / k) ^ (1 / k), fun n ↦ by
    rw [Real.norm_of_nonneg (Gamma_pos_of_pos (by positivity)).le]
    exact Gamma_one_add_natCast_div_le hk n⟩

/-- For every real `k`, the sequence `1 / Γ(1 + n / k)` is Gevrey of order `-(1 / k)`. For
negative `k` this is the reflection formula. -/
theorem isGevrey_inv_Gamma_one_add_div (k : ℝ) :
    IsGevrey (-(1 / k)) fun n : ℕ ↦ (Real.Gamma (1 + n / k))⁻¹ := by
  rcases lt_or_ge k 0 with hk | hk
  · obtain ⟨κ, rfl⟩ : ∃ κ, k = -κ := ⟨-k, (neg_neg k).symm⟩
    have hκ : 0 < κ := neg_neg_iff_pos.1 hk
    rw [show -(1 / -κ) = 1 / κ by rw [div_neg, neg_neg]]
    refine isGevrey_iff.2 ⟨1 + 2 * κ, (2 / κ) ^ (1 / κ), fun n ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using by linarith
    have hx : 0 < (n : ℝ) / κ := by positivity
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℝ) ≤ (1 + 2 * κ) * (n / κ) := by
      rw [← mul_div_assoc, le_div_iff₀ hκ]
      nlinarith
    rw [show 1 + (n : ℝ) / -κ = 1 - n / κ by rw [div_neg, sub_eq_add_neg], Real.norm_eq_abs]
    refine (abs_inv_Gamma_one_sub_le hx).trans ?_
    rw [← mul_div_cancel_left₀ (Real.Gamma (n / κ)) hx.ne', ← Gamma_add_one hx.ne', add_comm,
      div_le_iff₀ hx]
    calc Real.Gamma (1 + n / κ) ≤ 2 * (((2 / κ) ^ (1 / κ)) ^ n * (n ! : ℝ) ^ (1 / κ)) := by
          rw [← mul_assoc]
          exact Gamma_one_add_natCast_div_le hκ.le n
      _ ≤ (1 + 2 * κ) * (n / κ) * (((2 / κ) ^ (1 / κ)) ^ n * (n ! : ℝ) ^ (1 / κ)) := by gcongr
      _ = (1 + 2 * κ) * ((2 / κ) ^ (1 / κ)) ^ n * (n ! : ℝ) ^ (1 / κ) * (n / κ) := by ring
  rcases hk.eq_or_lt with rfl | hk
  · exact isGevrey_iff.2 ⟨1, 1, fun n ↦ by simp⟩
  · refine isGevrey_iff.2 ⟨1, ((1 / k) ^ (1 / k) * exp (-(1 / k)))⁻¹, fun n ↦ ?_⟩
    rw [norm_inv, Real.norm_of_nonneg (Gamma_pos_of_pos (by positivity)).le, one_mul, inv_pow,
      rpow_neg (Nat.cast_nonneg _), ← mul_inv]
    exact inv_anti₀ (by positivity) (pow_mul_factorial_rpow_le_Gamma_one_add_natCast_div hk.le n)

section BorelTransform

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k s : ℝ} {a : ℕ → E}

/-- The Borel transform of level `k` of a Gevrey series of order `s + 1 / k` is Gevrey of order
`s`, for every real `k`. -/
theorem IsGevrey.borelTransform (k : ℝ) (h : IsGevrey (s + 1 / k) a) :
    IsGevrey s (TauCeti.borelTransform k a) := by
  have h' : IsGevrey (-(1 / k) + (s + 1 / k)) (TauCeti.borelTransform k a) :=
    (isGevrey_inv_Gamma_one_add_div k).smul h
  rwa [show -(1 / k) + (s + 1 / k) = s by ring] at h'

/-- The Borel transform of level `k ≥ 0` lowers the Gevrey order by `1 / k`: the transform of `a`
is Gevrey of order `s` exactly when `a` is Gevrey of order `s + 1 / k`. -/
theorem isGevrey_borelTransform_iff (hk : 0 ≤ k) :
    IsGevrey s (borelTransform k a) ↔ IsGevrey (s + 1 / k) a := by
  have hΓ (n : ℕ) : Real.Gamma (1 + n / k) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  refine ⟨fun h ↦ ?_, IsGevrey.borelTransform k⟩
  have h' := (isGevrey_Gamma_one_add_div hk).smul h
  simp only [borelTransform_apply, smul_inv_smul₀ (hΓ _)] at h'
  rwa [add_comm] at h'

end BorelTransform

/-- A series with scalar coefficients is Gevrey of order `0` exactly when it has a positive
radius of convergence. -/
theorem isGevrey_zero_iff_radius_ofScalars_pos {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : ℕ → 𝕜) : IsGevrey 0 c ↔ 0 < (FormalMultilinearSeries.ofScalars 𝕜 c).radius := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, A, -, hA, h⟩ := h.exists_nonneg_one_le
    have hA₀ : 0 < A := by linarith
    refine lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (inv_pos.2 hA₀)))
      (FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ (inv_pos.2 hA₀).le, inv_pow,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    simpa using h n
  · obtain ⟨r, hr₀, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
    obtain ⟨C, -, hC⟩ := (FormalMultilinearSeries.ofScalars 𝕜 c).norm_mul_pow_le_of_lt_radius hr
    have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr₀
    refine isGevrey_zero_iff.2 ⟨C, (r : ℝ)⁻¹, fun n ↦ ?_⟩
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa using hC n

/-- **Gevrey order and Borel radius.** For `k ≥ 0`, in particular for a level `k > 0`, a complex
series is Gevrey of order `1 / k` exactly when its Borel transform of level `k` has a positive
radius of convergence. -/
theorem isGevrey_iff_radius_borelTransform_pos {k : ℝ} (hk : 0 ≤ k) (a : ℕ → ℂ) :
    IsGevrey (1 / k) a ↔
      0 < (FormalMultilinearSeries.ofScalars ℂ (borelTransform k a)).radius := by
  rw [← isGevrey_zero_iff_radius_ofScalars_pos, isGevrey_borelTransform_iff hk, zero_add]

end TauCeti
