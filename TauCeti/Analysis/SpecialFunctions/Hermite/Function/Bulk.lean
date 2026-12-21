/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Centre
import TauCeti.Analysis.ODE.PerturbedOscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Hermite functions in the bulk

The Hermite function `ψₖ` (`TauCeti.hermiteFunction`) solves `ψₖ'' = -q ψₖ` with
`q(x) = 2k + 1 - x²`, so it oscillates in the region `x² < 2k + 1`, with local frequency `√q`.
This file proves the two facts about this oscillation on which the bulk asymptotics of the GUE
rest.

* **Local comparison.** Rescaled about any point `c` by `s`, `t ↦ ψₖ(c + t / s)` solves
  `u'' = -(1 + ε) u` with `ε(t) = (2k + 1 - (c + t / s)²) / s² - 1`. The comparison with the
  harmonic oscillator (`TauCeti.abs_sub_cos_sin_le_of_hasDerivAt`) bounds its distance, and that
  of its derivative, from `ψₖ(c) cos t + (ψₖ'(c) / s) sin t` and its derivative, uniformly for
  `|t| ≤ T` (`TauCeti.abs_hermiteFunction_add_div_sub_le`,
  `TauCeti.abs_deriv_hermiteFunction_add_div_sub_le`).
* **The amplitude.** The *Liouville–Green amplitude* `A(x) = √q ψₖ(x)² + ψₖ'(x)² / √q`
  (`TauCeti.hermiteAmplitude`) is an adiabatic invariant. Its derivative is
  `x (ψₖ ψₖ')' / q^(3/2)`, an exact derivative up to the slowly varying factor `x q^(-3/2)`, so
  the corrected quantity `A - x q^(-3/2) ψₖ ψₖ'` has derivative
  `-(q^(-3/2) + 3 x² q^(-5/2)) ψₖ ψₖ'` (an integration by parts in differential form). Since
  `2 |ψₖ ψₖ'| ≤ A`, the amplitude changes over `[-X, X]` by at most the relative amount
  `κ / (1 - κ)`, where `κ = X (4k + 2 + X²) / (2 q(X)^(5/2))`
  (`TauCeti.abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le`). The value at the centre is
  computed from Wallis' product (`TauCeti.tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq`),
  so `A → 2 / π` along every sequence of points `|xₖ| ≤ c √(2k + 1)` with a fixed `c < 1`
  (`TauCeti.tendsto_hermiteAmplitude`), and the same holds at any scale `sₖ` comparable to
  `√q(xₖ)` (`TauCeti.tendsto_mul_hermiteFunction_sq_add_deriv_sq_div`).

Together these are the Plancherel–Rotach asymptotics of the Hermite functions in the bulk, in the
form a kernel limit uses: on windows of length `O(1 / √k)` about `xₖ`, `ψₖ` is close to a
sinusoid of frequency about `√q(xₖ)`, whose squared amplitude, rescaled by `√q(xₖ)`, tends to
`2 / π`.

## Main results

* `TauCeti.abs_hermiteFunction_add_div_sub_le`, `TauCeti.abs_deriv_hermiteFunction_add_div_sub_le`:
  the comparison bounds about a point, with the size of the perturbation bounded by
  `TauCeti.abs_two_mul_add_one_sub_add_div_sq_div_sq_sub_one_le`.
* `TauCeti.hermiteAmplitude`: the Liouville–Green amplitude.
* `TauCeti.abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le`: the amplitude is nearly constant
  across the bulk.
* `TauCeti.tendsto_hermiteAmplitude`, `TauCeti.tendsto_mul_hermiteFunction_sq_add_deriv_sq_div`:
  the amplitude tends to `2 / π` in the bulk.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press (1974), Chapter 6
  (Liouville–Green approximation).
* G. Szegő, *Orthogonal Polynomials*, AMS (1975), §8.22 (Plancherel–Rotach asymptotics).
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.5 and Exercise 3.7.5.
-/

public section

noncomputable section

open Real Filter Topology Set

namespace TauCeti

/-! ### Comparison with trigonometric functions about a point -/

section Comparison

variable {k : ℕ} {c s T t : ℝ}

/-- The coefficient `ε(t) = (2k + 1 - (c + t / s)²) / s² - 1` of the Hermite equation rescaled
about `c` by `s` (`TauCeti.hasDerivAt_deriv_hermiteFunction_add_div`) is at most
`|(2k + 1 - c²) / s² - 1| + (2 |c| T |s| + T²) / s⁴` for `|t| ≤ T`. -/
theorem abs_two_mul_add_one_sub_add_div_sq_div_sq_sub_one_le (ht : t ∈ Icc (-T) T) :
    |(2 * k + 1 - (c + t / s) ^ 2) / s ^ 2 - 1| ≤
      |(2 * k + 1 - c ^ 2) / s ^ 2 - 1| + (2 * |c| * T * |s| + T ^ 2) / s ^ 4 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hT : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
  have hs4 : 0 < s ^ 4 := by positivity
  have h : (2 * k + 1 - (c + t / s) ^ 2) / s ^ 2 - 1 =
      ((2 * k + 1 - c ^ 2) / s ^ 2 - 1) - (2 * c * t * s + t ^ 2) / s ^ 4 := by
    field_simp
    ring
  have hnum : |2 * c * t * s + t ^ 2| ≤ 2 * |c| * T * |s| + T ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_two]
      gcongr
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg t) hT 2
  rw [h]
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  rw [abs_div, abs_of_pos hs4]
  exact div_le_div_of_nonneg_right hnum hs4.le

/-- **Hermite functions near a point.** For `|t| ≤ T`, the Hermite function rescaled about `c`,
`ψₖ(c + t / s)`, differs from `ψₖ(c) cos t + (ψₖ'(c) / s) sin t` by at most
`δ (|ψₖ(c)| + |ψₖ'(c) / s|) exp ((1 + δ) |t|)`, where
`δ = |(2k + 1 - c²) / s² - 1| + (2 |c| T |s| + T²) / s⁴`. -/
theorem abs_hermiteFunction_add_div_sub_le (ht : t ∈ Icc (-T) T) :
    |hermiteFunction k (c + t / s) - (hermiteFunction k c * cos t +
        deriv (hermiteFunction k) c / s * sin t)| ≤
      (|(2 * k + 1 - c ^ 2) / s ^ 2 - 1| + (2 * |c| * T * |s| + T ^ 2) / s ^ 4) *
        (|hermiteFunction k c| + |deriv (hermiteFunction k) c / s|) *
          exp ((1 + (|(2 * k + 1 - c ^ 2) / s ^ 2 - 1| + (2 * |c| * T * |s| + T ^ 2) / s ^ 4)) *
            |t|) := by
  simpa only [zero_div, add_zero] using abs_sub_cos_sin_le_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_hermiteFunction_add_div k c s t)
    (fun t _ ↦ hasDerivAt_deriv_hermiteFunction_add_div k c s t)
    (fun _ ht ↦ abs_two_mul_add_one_sub_add_div_sq_div_sq_sub_one_le ht) ht

/-- **Derivatives of Hermite functions near a point.** For `|t| ≤ T`, the derivative
`ψₖ'(c + t / s) / s` of `t ↦ ψₖ(c + t / s)` differs from
`(ψₖ'(c) / s) cos t - ψₖ(c) sin t` by at most `δ (|ψₖ(c)| + |ψₖ'(c) / s|) exp ((1 + δ) |t|)`,
where `δ = |(2k + 1 - c²) / s² - 1| + (2 |c| T |s| + T²) / s⁴`. -/
theorem abs_deriv_hermiteFunction_add_div_sub_le (ht : t ∈ Icc (-T) T) :
    |deriv (hermiteFunction k) (c + t / s) / s - (deriv (hermiteFunction k) c / s * cos t -
        hermiteFunction k c * sin t)| ≤
      (|(2 * k + 1 - c ^ 2) / s ^ 2 - 1| + (2 * |c| * T * |s| + T ^ 2) / s ^ 4) *
        (|hermiteFunction k c| + |deriv (hermiteFunction k) c / s|) *
          exp ((1 + (|(2 * k + 1 - c ^ 2) / s ^ 2 - 1| + (2 * |c| * T * |s| + T ^ 2) / s ^ 4)) *
            |t|) := by
  simpa only [zero_div, add_zero] using abs_deriv_sub_cos_sin_le_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_hermiteFunction_add_div k c s t)
    (fun t _ ↦ hasDerivAt_deriv_hermiteFunction_add_div k c s t)
    (fun _ ht ↦ abs_two_mul_add_one_sub_add_div_sq_div_sq_sub_one_le ht) ht

end Comparison

/-! ### The Liouville–Green amplitude -/

/-- The **Liouville–Green amplitude** `√q ψₖ(x)² + ψₖ'(x)² / √q` of the Hermite function `ψₖ`
at `x`, where `q = 2k + 1 - x²`. In the oscillatory region `x² < 2k + 1`, where `ψₖ'' = -q ψₖ`,
it is the squared amplitude of the local oscillation of `q^(1/4) ψₖ`; outside it `√q = 0`, and
the value is `0`. -/
def hermiteAmplitude (k : ℕ) (x : ℝ) : ℝ :=
  √(2 * k + 1 - x ^ 2) * hermiteFunction k x ^ 2 +
    deriv (hermiteFunction k) x ^ 2 / √(2 * k + 1 - x ^ 2)

/-- Defining formula for `TauCeti.hermiteAmplitude`. -/
theorem hermiteAmplitude_def (k : ℕ) (x : ℝ) :
    hermiteAmplitude k x = √(2 * k + 1 - x ^ 2) * hermiteFunction k x ^ 2 +
      deriv (hermiteFunction k) x ^ 2 / √(2 * k + 1 - x ^ 2) := (rfl)

/-- The Liouville–Green amplitude is nonnegative. -/
theorem hermiteAmplitude_nonneg (k : ℕ) (x : ℝ) : 0 ≤ hermiteAmplitude k x := by
  rw [hermiteAmplitude_def]
  positivity

section Amplitude

variable {k : ℕ}

/-- The corrected amplitude `A - x q^(-3/2) ψₖ ψₖ'`, whose derivative is small in the bulk. -/
private def correctedAmplitude (k : ℕ) (x : ℝ) : ℝ :=
  hermiteAmplitude k x - x / √(2 * k + 1 - x ^ 2) ^ 3 *
    (hermiteFunction k x * deriv (hermiteFunction k) x)

/-- The derivative of the corrected amplitude: an integration by parts in differential form. -/
private theorem hasDerivAt_correctedAmplitude {x : ℝ} (hx : x ^ 2 < 2 * k + 1) :
    HasDerivAt (correctedAmplitude k)
      (-(1 / √(2 * k + 1 - x ^ 2) ^ 3 + 3 * x ^ 2 / √(2 * k + 1 - x ^ 2) ^ 5) *
        (hermiteFunction k x * deriv (hermiteFunction k) x)) x := by
  have hq : 0 < 2 * (k : ℝ) + 1 - x ^ 2 := by linarith
  have hw : 0 < √(2 * (k : ℝ) + 1 - x ^ 2) := sqrt_pos.2 hq
  have hw2 : √(2 * (k : ℝ) + 1 - x ^ 2) ^ 2 = 2 * k + 1 - x ^ 2 := sq_sqrt hq.le
  have hq' : HasDerivAt (fun y : ℝ ↦ 2 * (k : ℝ) + 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (2 * (k : ℝ) + 1)
  have hW : HasDerivAt (fun y ↦ √(2 * (k : ℝ) + 1 - y ^ 2)) (-x / √(2 * k + 1 - x ^ 2)) x := by
    refine (hq'.sqrt hq.ne').congr_deriv ?_
    field_simp
  have hψ : HasDerivAt (hermiteFunction k) (deriv (hermiteFunction k) x) x :=
    ((contDiff_hermiteFunction k).differentiable (by simp)).differentiableAt.hasDerivAt
  -- the Hermite equation `ψₖ'' = -q ψₖ`, with `q` written as the square of the frequency
  have hψ' : HasDerivAt (deriv (hermiteFunction k))
      (-√(2 * (k : ℝ) + 1 - x ^ 2) ^ 2 * hermiteFunction k x) x :=
    (hasDerivAt_deriv_hermiteFunction k x).congr_deriv (by rw [hw2]; ring)
  have h := ((hW.mul (hψ.pow 2)).add ((hψ'.pow 2).div hW hw.ne')).sub
    (((hasDerivAt_id' x).div (hW.pow 3) (pow_ne_zero 3 hw.ne')).mul (hψ.mul hψ'))
  have hfun : correctedAmplitude k = fun y ↦
      √(2 * (k : ℝ) + 1 - y ^ 2) * hermiteFunction k y ^ 2 +
        deriv (hermiteFunction k) y ^ 2 / √(2 * k + 1 - y ^ 2) -
          y / √(2 * (k : ℝ) + 1 - y ^ 2) ^ 3 *
            (hermiteFunction k y * deriv (hermiteFunction k) y) := by
    funext y
    rw [correctedAmplitude, hermiteAmplitude_def]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

/-- `2 |ψₖ ψₖ'| ≤ A` in the oscillatory region, by the inequality of arithmetic and geometric
means. -/
private theorem two_mul_abs_mul_le_hermiteAmplitude {x : ℝ} (hx : x ^ 2 < 2 * k + 1) :
    2 * |hermiteFunction k x * deriv (hermiteFunction k) x| ≤ hermiteAmplitude k x := by
  have hw : 0 < √(2 * (k : ℝ) + 1 - x ^ 2) := sqrt_pos.2 (by linarith)
  rw [hermiteAmplitude_def, abs_mul, ← mul_le_mul_iff_of_pos_right hw, add_mul,
    div_mul_cancel₀ _ hw.ne']
  generalize √(2 * (k : ℝ) + 1 - x ^ 2) = w
  generalize hermiteFunction k x = p
  generalize deriv (hermiteFunction k) x = d
  have e : w * p ^ 2 * w + d ^ 2 - 2 * (|p| * |d|) * w = (w * |p| - |d|) ^ 2 := by
    rw [sub_sq, mul_pow, sq_abs, sq_abs]
    ring
  linarith [sq_nonneg (w * |p| - |d|)]

/-- The amplitude is continuous on the closed bulk `[-X, X]`, `X² < 2k + 1`. -/
private theorem continuousOn_hermiteAmplitude {X : ℝ} (hX : X ^ 2 < 2 * k + 1) :
    ContinuousOn (hermiteAmplitude k) (Icc (-X) X) := by
  have hs : Continuous fun y : ℝ ↦ √(2 * (k : ℝ) + 1 - y ^ 2) := by fun_prop
  have hψ := (contDiff_hermiteFunction k).continuous
  have hd := (contDiff_hermiteFunction k).continuous_deriv (by simp)
  rw [show hermiteAmplitude k = fun y ↦ √(2 * (k : ℝ) + 1 - y ^ 2) * hermiteFunction k y ^ 2 +
      deriv (hermiteFunction k) y ^ 2 / √(2 * k + 1 - y ^ 2) from
    funext (hermiteAmplitude_def k)]
  refine (hs.mul (hψ.pow 2)).continuousOn.add
    ((hd.pow 2).continuousOn.div hs.continuousOn fun y hy ↦ ?_)
  have : y ^ 2 ≤ X ^ 2 := sq_le_sq' hy.1 hy.2
  exact (sqrt_pos.2 (by linarith)).ne'

/-- **The amplitude is an adiabatic invariant.** Let `X² < 2k + 1`, `W = √(2k + 1 - X²)` and
`κ = X (4k + 2 + X²) / (2 W⁵) < 1`. Then for `|x| ≤ X` the Liouville–Green amplitude
`A = TauCeti.hermiteAmplitude k` satisfies `|A(x) - A(0)| ≤ κ / (1 - κ) · A(0)`. -/
theorem abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le {X x : ℝ} (hX : X ^ 2 < 2 * k + 1)
    (hx : |x| ≤ X) (hκ : X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5) < 1) :
    |hermiteAmplitude k x - hermiteAmplitude k 0| ≤
      X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5) /
        (1 - X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5)) *
          hermiteAmplitude k 0 := by
  set W := √(2 * (k : ℝ) + 1 - X ^ 2)
  set κ := X * (4 * k + 2 + X ^ 2) / (2 * W ^ 5) with hκ_def
  have hX0 : 0 ≤ X := (abs_nonneg x).trans hx
  have hQ : 0 < 2 * (k : ℝ) + 1 - X ^ 2 := by linarith
  have hW : 0 < W := sqrt_pos.2 hQ
  have hW2 : W ^ 2 = 2 * k + 1 - X ^ 2 := sq_sqrt hQ.le
  -- the points of `[-X, X]` lie in the oscillatory region, with frequency at least `W`
  have hsq {y : ℝ} (hy : y ∈ Icc (-X) X) : y ^ 2 ≤ X ^ 2 := sq_le_sq' hy.1 hy.2
  have hmem {y : ℝ} (hy : y ∈ Icc (-X) X) : y ^ 2 < 2 * k + 1 := (hsq hy).trans_lt hX
  have hfreq {y : ℝ} (hy : y ∈ Icc (-X) X) : W ≤ √(2 * (k : ℝ) + 1 - y ^ 2) :=
    sqrt_le_sqrt (by linarith [hsq hy])
  have hx' : x ∈ Icc (-X) X := abs_le.1 hx
  have h0 : (0 : ℝ) ∈ Icc (-X) X := ⟨by linarith, hX0⟩
  -- the maximum `M` of the amplitude on `[-X, X]`
  obtain ⟨z, hz, hzmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ (continuousOn_hermiteAmplitude hX)
  set M := hermiteAmplitude k z
  have hM : ∀ y ∈ Icc (-X) X, hermiteAmplitude k y ≤ M := fun y hy ↦ hzmax hy
  have hprod : ∀ y ∈ Icc (-X) X,
      |hermiteFunction k y * deriv (hermiteFunction k) y| ≤ M / 2 := fun y hy ↦ by
    linarith [two_mul_abs_mul_le_hermiteAmplitude (k := k) (hmem hy), hM y hy]
  -- the derivative of the corrected amplitude is at most `C = (1/W³ + 3X²/W⁵) M / 2`
  have hderiv : ∀ y ∈ Icc (-X) X,
      ‖-(1 / √(2 * k + 1 - y ^ 2) ^ 3 + 3 * y ^ 2 / √(2 * k + 1 - y ^ 2) ^ 5) *
        (hermiteFunction k y * deriv (hermiteFunction k) y)‖ ≤
          (1 / W ^ 3 + 3 * X ^ 2 / W ^ 5) * (M / 2) := fun y hy ↦ by
    have hwy := hfreq hy
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul (add_le_add ?_ ?_) (hprod y hy) (abs_nonneg _) (by positivity)
    · exact one_div_le_one_div_of_le (pow_pos hW 3) (pow_le_pow_left₀ hW.le hwy 3)
    · exact div_le_div₀ (by positivity) (by linarith [hsq hy]) (pow_pos hW 5)
        (pow_le_pow_left₀ hW.le hwy 5)
  have hmvt (y : ℝ) (hy : y ∈ Icc (-X) X) :=
    (convex_Icc (-X) X).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hasDerivAt_correctedAmplitude (hmem hu)).hasDerivWithinAt) hderiv h0 hy
  -- `|A(y) - A(0)| ≤ κ M` on `[-X, X]`
  have hkey : ∀ y ∈ Icc (-X) X, |hermiteAmplitude k y - hermiteAmplitude k 0| ≤ κ * M := by
    intro y hy
    have hJ0 : correctedAmplitude k 0 = hermiteAmplitude k 0 := by
      simp [correctedAmplitude]
    have hcorr : |hermiteAmplitude k y - correctedAmplitude k y| ≤ X / W ^ 3 * (M / 2) := by
      have hwy := hfreq hy
      rw [correctedAmplitude, sub_sub_cancel, abs_mul, abs_div,
        abs_of_pos (pow_pos (hW.trans_le hwy) 3)]
      exact mul_le_mul (div_le_div₀ hX0 (abs_le.2 hy) (pow_pos hW 3)
        (pow_le_pow_left₀ hW.le hwy 3)) (hprod y hy) (abs_nonneg _) (by positivity)
    have hJ := hmvt y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hJ0, sub_zero] at hJ
    have hyX : |y| ≤ X := abs_le.2 hy
    have hC0 : 0 ≤ (1 / W ^ 3 + 3 * X ^ 2 / W ^ 5) * (M / 2) := by
      have := hermiteAmplitude_nonneg k z
      positivity
    calc |hermiteAmplitude k y - hermiteAmplitude k 0|
        ≤ |hermiteAmplitude k y - correctedAmplitude k y| +
            |correctedAmplitude k y - hermiteAmplitude k 0| := abs_sub_le _ _ _
      _ ≤ X / W ^ 3 * (M / 2) + (1 / W ^ 3 + 3 * X ^ 2 / W ^ 5) * (M / 2) * X :=
          add_le_add hcorr (hJ.trans (mul_le_mul_of_nonneg_left hyX hC0))
      _ = κ * M := by
          rw [hκ_def, show (4 * k + 2 + X ^ 2 : ℝ) = 2 * W ^ 2 + 3 * X ^ 2 by rw [hW2]; ring]
          field_simp
          ring
  -- `M ≤ A(0) / (1 - κ)`, hence the claim
  have hMle : (1 - κ) * M ≤ hermiteAmplitude k 0 := by
    have := (le_abs_self _).trans (hkey z hz)
    linarith
  calc |hermiteAmplitude k x - hermiteAmplitude k 0| ≤ κ * M := hkey x hx'
    _ ≤ κ * (hermiteAmplitude k 0 / (1 - κ)) := by
        gcongr
        rw [le_div_iff₀ (by linarith)]
        linarith
    _ = κ / (1 - κ) * hermiteAmplitude k 0 := by ring

/-- If `rₙ → 1` and `aₙ + bₙ → L` with `aₙ, bₙ ≥ 0`, then `rₙ aₙ + rₙ⁻¹ bₙ → L`. -/
private theorem tendsto_mul_add_inv_mul {r a b : ℕ → ℝ} {L : ℝ} (hr : Tendsto r atTop (𝓝 1))
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hab : Tendsto (fun n ↦ a n + b n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ r n * a n + (r n)⁻¹ * b n) atTop (𝓝 L) := by
  have hr' : Tendsto (fun n ↦ (r n)⁻¹) atTop (𝓝 1) := by
    simpa using hr.inv₀ one_ne_zero
  have hε : Tendsto (fun n ↦ (|r n - 1| + |(r n)⁻¹ - 1|) * (a n + b n)) atTop (𝓝 0) := by
    have := ((hr.sub_const 1).abs.add (hr'.sub_const 1).abs).mul hab
    rwa [sub_self, abs_zero, add_zero, zero_mul] at this
  have hdiff : Tendsto (fun n ↦ r n * a n + (r n)⁻¹ * b n - (a n + b n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hε
    rw [Real.norm_eq_abs]
    calc |r n * a n + (r n)⁻¹ * b n - (a n + b n)| =
          |(r n - 1) * a n + ((r n)⁻¹ - 1) * b n| := by
          congr 1
          ring
      _ ≤ |r n - 1| * a n + |(r n)⁻¹ - 1| * b n := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (ha n), abs_of_nonneg (hb n)]
      _ ≤ _ := by nlinarith [abs_nonneg (r n - 1), abs_nonneg ((r n)⁻¹ - 1), ha n, hb n]
  simpa using hdiff.add hab

/-- The amplitude at the centre tends to `2 / π`. -/
private theorem tendsto_hermiteAmplitude_zero :
    Tendsto (fun k ↦ hermiteAmplitude k 0) atTop (𝓝 (2 / π)) := by
  -- with `r = √(2k + 1) / √(2(k + 1))`, `A(0) = r a + r⁻¹ b`, where `a = √(2(k + 1)) ψₖ(0)²`
  -- and `b = √(2(k + 1)) ψ_{k+1}(0)²` have sum tending to `2 / π` by Wallis' product
  have h : Tendsto (fun k : ℕ ↦ 1 - 1 / 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)).const_sub (1 : ℝ)
  have hr : Tendsto (fun k : ℕ ↦ √(2 * (k : ℝ) + 1) / √(2 * ((k : ℝ) + 1))) atTop (𝓝 1) := by
    have := (continuous_sqrt.tendsto 1).comp h
    rw [sqrt_one] at this
    refine this.congr fun k ↦ ?_
    rw [Function.comp_apply, ← sqrt_div' _ (by positivity)]
    congr 1
    field_simp
    ring
  refine (tendsto_mul_add_inv_mul hr
    (a := fun k ↦ √(2 * ((k : ℝ) + 1)) * hermiteFunction k 0 ^ 2)
    (b := fun k ↦ √(2 * ((k : ℝ) + 1)) * hermiteFunction (k + 1) 0 ^ 2)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq.congr fun k ↦ by ring)).congr
    fun k ↦ ?_
  have hd : deriv (hermiteFunction k) 0 = -(√(2 * ((k : ℝ) + 1)) * hermiteFunction (k + 1) 0) := by
    linarith [sqrt_mul_hermiteFunction_succ_apply_zero k, deriv_hermiteFunction_apply_zero k]
  rw [hermiteAmplitude_def, hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  field_simp

/-- A point with `|y| ≤ c √(2k + 1)`, `c < 1`, lies in the oscillatory region of `ψₖ`. -/
private theorem sq_lt_of_abs_le_mul_sqrt {c y : ℝ} (hc : c < 1) (hy : |y| ≤ c * √(2 * k + 1)) :
    y ^ 2 < 2 * k + 1 := by
  have hs : 0 < √(2 * (k : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg y).trans hy) hs
  calc y ^ 2 ≤ (c * √(2 * k + 1)) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    _ = c ^ 2 * (2 * k + 1) := by rw [mul_pow, sq_sqrt (by positivity)]
    _ < 1 * (2 * k + 1) := by gcongr; nlinarith
    _ = 2 * k + 1 := one_mul _

end Amplitude

/-- **The amplitude in the bulk.** If `|xₖ| ≤ c √(2k + 1)` for all large `k`, for a fixed
`c < 1`, then the Liouville–Green amplitude of `ψₖ` at `xₖ` tends to `2 / π`. -/
theorem tendsto_hermiteAmplitude {x : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (hx : ∀ᶠ k in atTop, |x k| ≤ c * √(2 * k + 1)) :
    Tendsto (fun k ↦ hermiteAmplitude k (x k)) atTop (𝓝 (2 / π)) := by
  obtain ⟨k₀, hk₀⟩ := hx.exists
  have hc0 : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hk₀) (sqrt_pos.2 (by positivity))
  set v := √(1 - c ^ 2)
  have hv0 : 0 < v := sqrt_pos.2 (by nlinarith)
  set K := c * (2 + c ^ 2) / (2 * v ^ 5) with hK
  -- at `X = c √(2k + 1)`, the constant of the adiabatic bound is `κₖ = K / (2k + 1)`
  have hκ (k : ℕ) : c * √(2 * k + 1) * (4 * k + 2 + (c * √(2 * k + 1)) ^ 2) /
      (2 * √(2 * k + 1 - (c * √(2 * k + 1)) ^ 2) ^ 5) = K * (1 / (2 * k + 1)) := by
    have hu : 0 < √(2 * (k : ℝ) + 1) := sqrt_pos.2 (by positivity)
    have hu2 : √(2 * (k : ℝ) + 1) ^ 2 = 2 * k + 1 := sq_sqrt (by positivity)
    have hW : √(2 * k + 1 - (c * √(2 * (k : ℝ) + 1)) ^ 2) = v * √(2 * k + 1) := by
      rw [mul_pow, hu2, show 2 * (k : ℝ) + 1 - c ^ 2 * (2 * k + 1) = (1 - c ^ 2) * (2 * k + 1) by
        ring, sqrt_mul (by nlinarith)]
    rw [hW, show (4 * (k : ℝ) + 2) = 2 * √(2 * (k : ℝ) + 1) ^ 2 by rw [hu2]; ring]
    generalize √(2 * (k : ℝ) + 1) = u at hu hu2 ⊢
    rw [← hu2, hK]
    field_simp
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp this
  have hκlim : Tendsto (fun k : ℕ ↦ K * (1 / (2 * (k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using hinv.const_mul K
  have hA0 := tendsto_hermiteAmplitude_zero
  have hbound : Tendsto (fun k : ℕ ↦ K * (1 / (2 * (k : ℝ) + 1)) /
      (1 - K * (1 / (2 * (k : ℝ) + 1))) * hermiteAmplitude k 0) atTop (𝓝 0) := by
    simpa using (hκlim.div (hκlim.const_sub 1) (by norm_num)).mul hA0
  have hdiff : Tendsto (fun k ↦ hermiteAmplitude k (x k) - hermiteAmplitude k 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hx, hκlim.eventually (gt_mem_nhds one_pos)] with k hk hκk
    rw [Real.norm_eq_abs, ← hκ k]
    have hX : |c * √(2 * (k : ℝ) + 1)| ≤ c * √(2 * k + 1) :=
      (abs_of_nonneg (mul_nonneg hc0 (sqrt_nonneg _))).le
    exact abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le (sq_lt_of_abs_le_mul_sqrt hc hX) hk
      (by rw [hκ k]; exact hκk)
  simpa using hdiff.add hA0

/-- **The amplitude in the bulk, at a comparable scale.** If `|xₖ| ≤ c √(2k + 1)` for all large
`k`, for a fixed `c < 1`, and `sₖ / √(2k + 1 - xₖ²) → 1`, then
`sₖ ψₖ(xₖ)² + ψₖ'(xₖ)² / sₖ → 2 / π`. -/
theorem tendsto_mul_hermiteFunction_sq_add_deriv_sq_div {x s : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (hx : ∀ᶠ k in atTop, |x k| ≤ c * √(2 * k + 1))
    (hs : Tendsto (fun k ↦ s k / √(2 * k + 1 - x k ^ 2)) atTop (𝓝 1)) :
    Tendsto (fun k ↦ s k * hermiteFunction k (x k) ^ 2 +
      deriv (hermiteFunction k) (x k) ^ 2 / s k) atTop (𝓝 (2 / π)) := by
  refine (tendsto_mul_add_inv_mul hs
    (a := fun k ↦ √(2 * k + 1 - x k ^ 2) * hermiteFunction k (x k) ^ 2)
    (b := fun k ↦ deriv (hermiteFunction k) (x k) ^ 2 / √(2 * k + 1 - x k ^ 2))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    ((tendsto_hermiteAmplitude hc hx).congr fun k ↦ hermiteAmplitude_def k (x k))).congr' ?_
  filter_upwards [hx] with k hk
  have hw : 0 < √(2 * (k : ℝ) + 1 - x k ^ 2) :=
    sqrt_pos.2 (by linarith [sq_lt_of_abs_le_mul_sqrt hc hk])
  rcases eq_or_ne (s k) 0 with hs0 | hs0
  · simp [hs0]
  · field_simp


end TauCeti
