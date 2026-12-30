/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Centre
import TauCeti.Analysis.ODE.PerturbedOscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecificLimits.MulAddInvMul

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
  `2 |ψₖ ψₖ'| ≤ A`, if `X² < 2k + 1` and `κ = X (4k + 2 + X²) / (2 q(X)^(5/2)) < 1`, then
  `|A(x) - A(0)| ≤ κ / (1 - κ) · A(0)` for every `|x| ≤ X`
  (`TauCeti.abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le`). The value at the centre is
  computed from Wallis' product (`TauCeti.tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq`),
  so `A → 2 / π` along every sequence of points `|xₖ| ≤ c √(2k + 1)` with a fixed `c < 1`
  (`TauCeti.tendsto_hermiteAmplitude`), and the same holds at every scale `sₖ` asymptotically
  equivalent to `√q(xₖ)`, that is with `sₖ / √q(xₖ) → 1`
  (`TauCeti.tendsto_mul_hermiteFunction_sq_add_deriv_sq_div`).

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
* `TauCeti.eventually_forall_hermiteAmplitude_le`,
  `TauCeti.exists_eventually_forall_sqrt_mul_hermiteFunction_sq_add_le`: uniform bounds for the
  amplitude, for `ψₖ` and for `ψₖ'` on `|x| ≤ c √(2k + 1)`, `c < 1`, for all sufficiently large `k`.
* `TauCeti.exists_eventually_forall_abs_sqrt_div_two_mul_le`: at the scale `√(n / 2)` of the Hermite
  ensemble of size `n`, for all sufficiently large `n`, a window `[-b, b]` with `b < 2` lies in
  these bulk intervals for every degree `k ≥ n - d`, with one constant `c < 1`.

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
@[simp]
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
  simpa only [hermiteAmplitude_def, abs_mul, mul_assoc, sq_abs, div_eq_inv_mul] using
    two_mul_le_add_mul_sq (a := |hermiteFunction k x|) (b := |deriv (hermiteFunction k) x|) hw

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

/-- `|A(y) - A(0)| ≤ κ M` on `[-X, X]`, `X² < 2k + 1`, for every bound `M` of the amplitude
`A = TauCeti.hermiteAmplitude k` on `[-X, X]`, where `κ = X (4k + 2 + X²) / (2 W⁵)` and
`W = √(2k + 1 - X²)`: the corrected amplitude has derivative at most `(1/W³ + 3X²/W⁵) M / 2`
on `[-X, X]` and differs from `A` by at most `X M / (2 W³)`. -/
private theorem abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le_mul {X M y : ℝ}
    (hX : X ^ 2 < 2 * k + 1) (hM : ∀ u ∈ Icc (-X) X, hermiteAmplitude k u ≤ M)
    (hy : y ∈ Icc (-X) X) :
    |hermiteAmplitude k y - hermiteAmplitude k 0| ≤
      X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5) * M := by
  set W := √(2 * (k : ℝ) + 1 - X ^ 2)
  have hX0 : 0 ≤ X := by linarith [hy.1, hy.2]
  have hQ : 0 < 2 * (k : ℝ) + 1 - X ^ 2 := by linarith
  have hW : 0 < W := sqrt_pos.2 hQ
  have hW2 : W ^ 2 = 2 * k + 1 - X ^ 2 := sq_sqrt hQ.le
  -- the points of `[-X, X]` lie in the oscillatory region, with frequency at least `W`
  have hsq {u : ℝ} (hu : u ∈ Icc (-X) X) : u ^ 2 ≤ X ^ 2 := sq_le_sq' hu.1 hu.2
  have hmem {u : ℝ} (hu : u ∈ Icc (-X) X) : u ^ 2 < 2 * k + 1 := (hsq hu).trans_lt hX
  have hfreq {u : ℝ} (hu : u ∈ Icc (-X) X) : W ≤ √(2 * (k : ℝ) + 1 - u ^ 2) :=
    sqrt_le_sqrt (by linarith [hsq hu])
  have h0 : (0 : ℝ) ∈ Icc (-X) X := ⟨by linarith, hX0⟩
  have hM0 : 0 ≤ M := (hermiteAmplitude_nonneg k 0).trans (hM 0 h0)
  have hprod : ∀ u ∈ Icc (-X) X,
      |hermiteFunction k u * deriv (hermiteFunction k) u| ≤ M / 2 := fun u hu ↦ by
    linarith [two_mul_abs_mul_le_hermiteAmplitude (k := k) (hmem hu), hM u hu]
  -- the derivative of the corrected amplitude is at most `C = (1/W³ + 3X²/W⁵) M / 2`
  have hderiv : ∀ u ∈ Icc (-X) X,
      ‖-(1 / √(2 * k + 1 - u ^ 2) ^ 3 + 3 * u ^ 2 / √(2 * k + 1 - u ^ 2) ^ 5) *
        (hermiteFunction k u * deriv (hermiteFunction k) u)‖ ≤
          (1 / W ^ 3 + 3 * X ^ 2 / W ^ 5) * (M / 2) := fun u hu ↦ by
    have hwu := hfreq hu
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul (add_le_add ?_ ?_) (hprod u hu) (abs_nonneg _) (by positivity)
    · exact one_div_le_one_div_of_le (pow_pos hW 3) (pow_le_pow_left₀ hW.le hwu 3)
    · exact div_le_div₀ (by positivity) (by linarith [hsq hu]) (pow_pos hW 5)
        (pow_le_pow_left₀ hW.le hwu 5)
  have hJ := (convex_Icc (-X) X).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hasDerivAt_correctedAmplitude (hmem hu)).hasDerivWithinAt) hderiv h0 hy
  have hJ0 : correctedAmplitude k 0 = hermiteAmplitude k 0 := by
    simp [correctedAmplitude]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hJ0, sub_zero] at hJ
  -- the correction is at most `X M / (2 W³)`
  have hcorr : |hermiteAmplitude k y - correctedAmplitude k y| ≤ X / W ^ 3 * (M / 2) := by
    have hwy := hfreq hy
    rw [correctedAmplitude, sub_sub_cancel, abs_mul, abs_div,
      abs_of_pos (pow_pos (hW.trans_le hwy) 3)]
    exact mul_le_mul (div_le_div₀ hX0 (abs_le.2 hy) (pow_pos hW 3)
      (pow_le_pow_left₀ hW.le hwy 3)) (hprod y hy) (abs_nonneg _) (by positivity)
  have hC0 : 0 ≤ (1 / W ^ 3 + 3 * X ^ 2 / W ^ 5) * (M / 2) := by positivity
  calc |hermiteAmplitude k y - hermiteAmplitude k 0|
      ≤ |hermiteAmplitude k y - correctedAmplitude k y| +
          |correctedAmplitude k y - hermiteAmplitude k 0| := abs_sub_le _ _ _
    _ ≤ X / W ^ 3 * (M / 2) + (1 / W ^ 3 + 3 * X ^ 2 / W ^ 5) * (M / 2) * X :=
        add_le_add hcorr (hJ.trans (mul_le_mul_of_nonneg_left (abs_le.2 hy) hC0))
    _ = X * (4 * k + 2 + X ^ 2) / (2 * W ^ 5) * M := by
        rw [show (4 * k + 2 + X ^ 2 : ℝ) = 2 * W ^ 2 + 3 * X ^ 2 by rw [hW2]; ring]
        field_simp
        ring

/-- **The amplitude is an adiabatic invariant.** Let `X² < 2k + 1`, `W = √(2k + 1 - X²)` and
`κ = X (4k + 2 + X²) / (2 W⁵) < 1`. Then for `|x| ≤ X` the Liouville–Green amplitude
`A = TauCeti.hermiteAmplitude k` satisfies `|A(x) - A(0)| ≤ κ / (1 - κ) · A(0)`. -/
theorem abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le {X x : ℝ} (hX : X ^ 2 < 2 * k + 1)
    (hx : |x| ≤ X) (hκ : X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5) < 1) :
    |hermiteAmplitude k x - hermiteAmplitude k 0| ≤
      X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5) /
        (1 - X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5)) *
          hermiteAmplitude k 0 := by
  set κ := X * (4 * k + 2 + X ^ 2) / (2 * √(2 * k + 1 - X ^ 2) ^ 5)
  have hX0 : 0 ≤ X := (abs_nonneg x).trans hx
  -- the maximum `M` of the amplitude on `[-X, X]`
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨by linarith, hX0⟩⟩
    (continuousOn_hermiteAmplitude hX)
  have hkey {y : ℝ} (hy : y ∈ Icc (-X) X) :
      |hermiteAmplitude k y - hermiteAmplitude k 0| ≤ κ * hermiteAmplitude k z :=
    abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le_mul hX (fun _ hu ↦ hzmax hu) hy
  -- `M ≤ A(0) / (1 - κ)`, hence the claim
  have hMle : (1 - κ) * hermiteAmplitude k z ≤ hermiteAmplitude k 0 := by
    have := (le_abs_self _).trans (hkey hz)
    linarith
  calc |hermiteAmplitude k x - hermiteAmplitude k 0| ≤ κ * hermiteAmplitude k z :=
        hkey (abs_le.1 hx)
    _ ≤ κ * (hermiteAmplitude k 0 / (1 - κ)) := by
        gcongr
        rw [le_div_iff₀ (by linarith)]
        linarith
    _ = κ / (1 - κ) * hermiteAmplitude k 0 := by ring

/-- The amplitude at the centre tends to `2 / π`. -/
private theorem tendsto_hermiteAmplitude_zero :
    Tendsto (fun k ↦ hermiteAmplitude k 0) atTop (𝓝 (2 / π)) := by
  -- with `r = √(2k + 1) / √(2(k + 1))`, `A(0) = r a + r⁻¹ b`, where `a = √(2(k + 1)) ψₖ(0)²`
  -- and `b = √(2(k + 1)) ψ_{k+1}(0)²` have sum tending to `2 / π` by Wallis' product
  have hr : Tendsto (fun k : ℕ ↦ √(2 * (k : ℝ) + 1) / √(2 * ((k : ℝ) + 1))) atTop (𝓝 1) := by
    have h := (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 2 2 two_ne_zero).sqrt
    rw [div_self two_ne_zero, sqrt_one] at h
    refine h.congr fun k ↦ ?_
    rw [← sqrt_div (by positivity)]
    congr 1
    ring
  refine (tendsto_mul_add_inv_mul hr
    (a := fun k : ℕ ↦ √(2 * ((k : ℝ) + 1)) * hermiteFunction k 0 ^ 2)
    (b := fun k : ℕ ↦ √(2 * ((k : ℝ) + 1)) * hermiteFunction (k + 1) 0 ^ 2)
    (.of_forall fun _ ↦ by positivity) (.of_forall fun _ ↦ by positivity)
    (tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq.congr fun k ↦ by ring)).congr
    fun k ↦ ?_
  have hd : deriv (hermiteFunction k) 0 = -(√(2 * ((k : ℝ) + 1)) * hermiteFunction (k + 1) 0) := by
    linarith [sqrt_mul_hermiteFunction_succ_apply_zero k, deriv_hermiteFunction_apply_zero k]
  rw [hermiteAmplitude_def, hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  field_simp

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
    exact abs_hermiteAmplitude_sub_hermiteAmplitude_zero_le (Real.sq_lt.2 (abs_lt.1
      (hX.trans_lt (mul_lt_of_lt_one_left (sqrt_pos.2 (by positivity)) hc)))) hk
      (by rw [hκ k]; exact hκk)
  simpa using hdiff.add hA0

/-- **The amplitude in the bulk, at an asymptotically equivalent scale.** If
`|xₖ| ≤ c √(2k + 1)` for all large `k`, for a fixed `c < 1`, and `sₖ / √(2k + 1 - xₖ²) → 1`, then
`sₖ ψₖ(xₖ)² + ψₖ'(xₖ)² / sₖ → 2 / π`. -/
theorem tendsto_mul_hermiteFunction_sq_add_deriv_sq_div {x s : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (hx : ∀ᶠ k in atTop, |x k| ≤ c * √(2 * k + 1))
    (hs : Tendsto (fun k ↦ s k / √(2 * k + 1 - x k ^ 2)) atTop (𝓝 1)) :
    Tendsto (fun k ↦ s k * hermiteFunction k (x k) ^ 2 +
      deriv (hermiteFunction k) (x k) ^ 2 / s k) atTop (𝓝 (2 / π)) := by
  refine (tendsto_mul_add_inv_mul hs
    (a := fun k : ℕ ↦ √(2 * k + 1 - x k ^ 2) * hermiteFunction k (x k) ^ 2)
    (b := fun k : ℕ ↦ deriv (hermiteFunction k) (x k) ^ 2 / √(2 * k + 1 - x k ^ 2))
    (.of_forall fun _ ↦ by positivity) (.of_forall fun _ ↦ by positivity)
    ((tendsto_hermiteAmplitude hc hx).congr fun k ↦ hermiteAmplitude_def k (x k))).congr' ?_
  filter_upwards [hx] with k hk
  have hw : 0 < √(2 * (k : ℝ) + 1 - x k ^ 2) := sqrt_pos.2 (by linarith [Real.sq_lt.2 (abs_lt.1
    (hk.trans_lt (mul_lt_of_lt_one_left (sqrt_pos.2 (by positivity)) hc)))])
  rcases eq_or_ne (s k) 0 with hs0 | hs0
  · simp [hs0]
  · field_simp

/-! ### Uniform bounds in the bulk -/

/-- **A uniform bound for the amplitude in the bulk.** For `c < 1` and `M > 2 / π`, the
Liouville–Green amplitude of `ψₖ` is at most `M` on the whole interval `|x| ≤ c √(2k + 1)`, for
all large `k`. -/
theorem eventually_forall_hermiteAmplitude_le {c M : ℝ} (hc : c < 1) (hM : 2 / π < M) :
    ∀ᶠ k : ℕ in atTop, ∀ x, |x| ≤ c * √(2 * k + 1) → hermiteAmplitude k x ≤ M := by
  classical
  rcases lt_or_ge c 0 with hc0 | hc0
  · refine .of_forall fun k x hx ↦ absurd ((abs_nonneg x).trans hx) (not_le.2 ?_)
    exact mul_neg_of_neg_of_pos hc0 (sqrt_pos.2 (by positivity))
  -- at a point where the bound fails, if there is one, the amplitude still tends to `2 / π`
  let x (k : ℕ) : ℝ := if h : ∃ x, |x| ≤ c * √(2 * k + 1) ∧ M < hermiteAmplitude k x
    then h.choose else 0
  have hx (k : ℕ) : |x k| ≤ c * √(2 * k + 1) := by
    by_cases h : ∃ x, |x| ≤ c * √(2 * k + 1) ∧ M < hermiteAmplitude k x
    · simpa only [x, dite_eq_left h] using h.choose_spec.1
    · simpa only [x, dite_eq_right h, abs_zero] using mul_nonneg hc0 (sqrt_nonneg _)
  filter_upwards [(tendsto_hermiteAmplitude hc (.of_forall hx)).eventually (gt_mem_nhds hM)]
    with k hk y hy
  by_contra! hlt
  have h : ∃ x, |x| ≤ c * √(2 * k + 1) ∧ M < hermiteAmplitude k x := ⟨y, hy, hlt⟩
  simp only [x, dite_eq_left h] at hk
  exact hk.not_gt h.choose_spec.2

/-- **Uniform bounds for Hermite functions in the bulk.** For `c < 1` there is a constant `C`
such that `√(2k + 1) ψₖ(x)² + ψₖ'(x)² / √(2k + 1) ≤ C` for all `|x| ≤ c √(2k + 1)`, for all large
`k`. So `ψₖ = O(k^(-1/4))` and `ψₖ' = O(k^(1/4))` uniformly there. -/
theorem exists_eventually_forall_sqrt_mul_hermiteFunction_sq_add_le {c : ℝ} (hc : c < 1) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ x, |x| ≤ c * √(2 * k + 1) →
      √(2 * k + 1) * hermiteFunction k x ^ 2 +
        deriv (hermiteFunction k) x ^ 2 / √(2 * k + 1) ≤ C := by
  refine ⟨(√(1 - c ^ 2))⁻¹ * (2 / π + 1), ?_⟩
  filter_upwards [eventually_forall_hermiteAmplitude_le hc (lt_add_one (2 / π))] with k hk x hx
  have hs : 0 < √(2 * (k : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) hs
  have hv : 0 < √(1 - c ^ 2) := sqrt_pos.2 (by nlinarith)
  have hx2 : x ^ 2 ≤ c ^ 2 * (2 * k + 1) := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rwa [sq_abs, mul_pow, sq_sqrt (by positivity)] at h
  -- the frequency `√(2k + 1 - x²)` lies between `√(1 - c²) √(2k + 1)` and `√(2k + 1)`
  have hlow : √(1 - c ^ 2) * √(2 * k + 1) ≤ √(2 * k + 1 - x ^ 2) := by
    rw [← sqrt_mul (by nlinarith)]
    exact sqrt_le_sqrt (by linarith)
  have hup : √(2 * k + 1 - x ^ 2) ≤ √(2 * (k : ℝ) + 1) := sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hw : 0 < √(2 * (k : ℝ) + 1 - x ^ 2) := (mul_pos hv hs).trans_le hlow
  have hv1 : 1 ≤ (√(1 - c ^ 2))⁻¹ :=
    (one_le_inv₀ hv).2 (sqrt_le_one.2 (by nlinarith [sq_nonneg c]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk x hx) (inv_nonneg.2 hv.le))
  rw [hermiteAmplitude_def, mul_add, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) ?_
  · rwa [inv_mul_eq_div, le_div_iff₀' hv]
  · exact (div_le_div_of_nonneg_left (sq_nonneg _) hw hup).trans
      (le_mul_of_one_le_left (by positivity) hv1)

/-- **Windows of the Hermite ensembles lie in the bulk.** For `b < 2` and `d`, there is `c < 1` such
that for all large `n` the points `√(n / 2) y`, `|y| ≤ b`, satisfy `|√(n / 2) y| ≤ c √(2k + 1)` for
every degree `k ≥ n - d`. Here `√(n / 2)` is the scale of the Hermite functions of the ensemble of
size `n`, whose spectrum fills `[-2, 2]`. -/
theorem exists_eventually_forall_abs_sqrt_div_two_mul_le {b : ℝ} (hb : b < 2) (d : ℕ) :
    ∃ c < 1, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k + d → ∀ y, |y| ≤ b →
      |√(n / 2) * y| ≤ c * √(2 * k + 1) := by
  refine ⟨(b + 2) / 4, by linarith, ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (d * ((b + 2) / 2) ^ 2 / (((b + 2) / 2) ^ 2 - b ^ 2))
  filter_upwards [eventually_ge_atTop M] with n hn k hk y hy
  have hb0 : 0 ≤ b := (abs_nonneg y).trans hy
  have hpos : 0 < ((b + 2) / 2) ^ 2 - b ^ 2 := by nlinarith
  have hnM : d * ((b + 2) / 2) ^ 2 ≤ n * (((b + 2) / 2) ^ 2 - b ^ 2) :=
    ((div_lt_iff₀ hpos).1 hM).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hpos.le)
  have hk' : (n : ℝ) ≤ k + d := by exact_mod_cast hk
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hy (sqrt_nonneg _)).trans
    ((sq_le_sq₀ (by positivity) (by positivity)).1 ?_)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hk' (sq_nonneg ((b + 2) / 2)), sq_nonneg ((b + 2) / 2)]

end TauCeti
