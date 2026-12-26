/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Growth
public import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection

/-!
# The formal Borel transform of level `k`

The formal Borel transform of level `k > 0` sends the series `∑ aₙ xⁿ` to the series
`∑ aₙ ξⁿ / Γ(1 + n / k)`. At level one it divides the `n`-th coefficient by `n!`. It lowers the
Gevrey order of a series by `1 / k`, so that a series is Gevrey of order `1 / k` exactly when its
Borel transform of level `k` has a positive radius of convergence.

The proofs use that `Γ(1 + n / k)` and `(n!)^(1 / k)` agree up to geometric factors
(`TauCeti.Analysis.SpecialFunctions.Gamma.Growth`).

The statements are for `k ≥ 0`, where the junk value `n / 0 = 0` makes the transform of level `0`
the identity; the levels of the theory are the `k > 0`.

## Main definitions

* `TauCeti.borelTransform k a`: the coefficients `(Γ(1 + n / k))⁻¹ • a n` of the formal Borel
  transform of level `k`.

## Main results

* `TauCeti.isGevrey_Gamma_one_add_div`, `TauCeti.isGevrey_inv_Gamma_one_add_div`: the sequence
  `Γ(1 + n / k)` is Gevrey of order `1 / k`, and its inverse of order `-(1 / k)`.
* `TauCeti.IsGevrey.borelTransform`, `TauCeti.isGevrey_borelTransform_iff`: the Borel transform
  of level `k` of `a` is Gevrey of order `s` exactly when `a` is Gevrey of order `s + 1 / k`.
* `TauCeti.isGevrey_zero_iff_radius_ofScalars_pos`: a scalar series is Gevrey of order `0`
  exactly when it has a positive radius of convergence.
* `TauCeti.isGevrey_iff_radius_borelTransform_pos`: a scalar series is Gevrey of order `1 / k`
  exactly when its Borel transform of level `k` has a positive radius of convergence.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definition 5.3.3 (i), p. 148,
  and Definition 5.3.6 (i), p. 152.
-/

public section

open scoped Nat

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

/-- The Borel transform of the zero series is zero. -/
@[simp]
theorem borelTransform_zero [Zero E] [SMulZeroClass ℝ E] (k : ℝ) :
    borelTransform k (0 : ℕ → E) = 0 := by
  funext n
  simp [borelTransform_apply]

/-- The Borel transform is additive. -/
@[simp]
theorem borelTransform_add [AddZeroClass E] [DistribSMul ℝ E] (k : ℝ) (a b : ℕ → E) :
    borelTransform k (a + b) = borelTransform k a + borelTransform k b := by
  funext n
  simp [borelTransform_apply, smul_add]

/-- The Borel transform commutes with negation. -/
@[simp]
theorem borelTransform_neg [AddGroup E] [DistribSMul ℝ E] (k : ℝ) (a : ℕ → E) :
    borelTransform k (-a) = -borelTransform k a := by
  funext n
  simp [borelTransform_apply]

/-- The Borel transform commutes with subtraction. -/
@[simp]
theorem borelTransform_sub [AddGroup E] [DistribSMul ℝ E] (k : ℝ) (a b : ℕ → E) :
    borelTransform k (a - b) = borelTransform k a - borelTransform k b := by
  funext n
  simp [borelTransform_apply, smul_sub]

/-- The Borel transform commutes with scalar multiplication. -/
@[simp]
theorem borelTransform_smul {R : Type*} [SMul R E] [SMul ℝ E] [SMulCommClass ℝ R E] (k : ℝ)
    (c : R) (a : ℕ → E) : borelTransform k (c • a) = c • borelTransform k a := by
  funext n
  simp [borelTransform_apply, smul_comm]

/-- The Borel transform of level one divides the `n`-th coefficient by `n!`. -/
@[simp]
theorem borelTransform_one_apply [SMul ℝ E] (a : ℕ → E) (n : ℕ) :
    borelTransform 1 a n = (n ! : ℝ)⁻¹ • a n := by
  rw [borelTransform_apply, div_one, add_comm, Real.Gamma_nat_eq_factorial]

end Def

open Complex in
/-- The `n`-th Borel term of the level-`k` Laplace integral: with `u = k (iθ - ζ)`, the term
`Γ(1 + n / k) exp (-u n / k) exp (inθ) bₙ` equals `exp (n ζ) aₙ`, `bₙ = aₙ / Γ(1 + n / k)`. -/
theorem cexp_natCast_mul_smul_eq_smul_borelTransform
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℝ} (hk : 0 < k) (θ : ℝ) (ζ : ℂ) (a : ℕ → E)
    (n : ℕ) :
    cexp (n * ζ) • a n = (Real.Gamma (1 + n / k) * cexp (-(k * (θ * I - ζ) * n / k))) •
      cexp (n * θ * I) • borelTransform k a n := by
  have hΓ : (Real.Gamma (1 + n / k) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  rw [borelTransform_apply, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  calc cexp (n * ζ) = (Real.Gamma (1 + n / k) * (Real.Gamma (1 + n / k) : ℂ)⁻¹) *
        cexp (-(k * (θ * I - ζ) * n / k) + n * θ * I) := by
        rw [mul_inv_cancel₀ hΓ, one_mul]
        congr 1
        field_simp
        ring
    _ = _ := by rw [Complex.exp_add, ofReal_inv]; ring

/-- For `k ≥ 0`, the sequence `Γ(1 + n / k)` is Gevrey of order `1 / k`. -/
theorem isGevrey_Gamma_one_add_div {k : ℝ} (hk : 0 ≤ k) :
    IsGevrey (1 / k) fun n : ℕ ↦ Real.Gamma (1 + n / k) :=
  isGevrey_iff.2 ⟨2, (2 / k) ^ (1 / k), fun n ↦ by
    rw [Real.norm_of_nonneg (Gamma_pos_of_pos (by positivity)).le]
    exact Gamma_one_add_natCast_div_le hk n⟩

/-- For every real `k`, the sequence `1 / Γ(1 + n / k)` is Gevrey of order `-(1 / k)`. -/
theorem isGevrey_inv_Gamma_one_add_div (k : ℝ) :
    IsGevrey (-(1 / k)) fun n : ℕ ↦ (Real.Gamma (1 + n / k))⁻¹ := by
  rcases lt_or_ge k 0 with hk | hk
  · obtain ⟨κ, rfl⟩ : ∃ κ, k = -κ := ⟨-k, (neg_neg k).symm⟩
    have hκ : 0 < κ := neg_neg_iff_pos.1 hk
    rw [div_neg, neg_neg]
    refine isGevrey_iff.2 ⟨1 + 2 * κ, (2 / κ) ^ (1 / κ), fun n ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using by linarith
    have hx : 0 < (n : ℝ) / κ := by positivity
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℝ) ≤ (1 + 2 * κ) * (n / κ) := by
      rw [← mul_div_assoc, le_div_iff₀ hκ]
      nlinarith
    rw [div_neg, ← sub_eq_add_neg, Real.norm_eq_abs]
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
  have horder : -(1 / k) + (s + 1 / k) = s := by ring
  rwa [horder] at h'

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

/-- **Gevrey order and Borel radius.** For `k ≥ 0`, in particular for a level `k > 0`, a series
over a nontrivially normed field that is a real normed space is Gevrey of order `1 / k` exactly
when its Borel transform of level `k` has a positive radius of convergence. -/
theorem isGevrey_iff_radius_borelTransform_pos {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace ℝ 𝕜] {k : ℝ} (hk : 0 ≤ k) (a : ℕ → 𝕜) :
    IsGevrey (1 / k) a ↔
      0 < (FormalMultilinearSeries.ofScalars 𝕜 (borelTransform k a)).radius := by
  rw [← isGevrey_zero_iff_radius_ofScalars_pos, isGevrey_borelTransform_iff hk, zero_add]

end TauCeti
