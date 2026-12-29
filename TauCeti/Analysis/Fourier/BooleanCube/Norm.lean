/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# `L^p` norms on the Boolean cube

For a real exponent `p` and a real function `f` on a finite cube `ι → ZMod 2` with the uniform
probability measure, `cubeNorm p f = (𝔼 x, |f x| ^ p) ^ p⁻¹` is the `L^p` norm of `f`. These
normalized norms are the ones in which the noise operator contracts and in which the
hypercontractive inequality on the cube is stated.

## Main definitions

* `TauCeti.cubeNorm p f`: the `L^p` norm of a real function on the cube.

## Main results

* `TauCeti.cubeNorm_le_cubeNorm`: for `0 < p ≤ q`, `cubeNorm p f ≤ cubeNorm q f`, because the
  measure is a probability measure.
* `TauCeti.cubeNorm_add_le`: Minkowski's inequality `cubeNorm p (f + g) ≤ cubeNorm p f +
  cubeNorm p g` for `1 ≤ p`.
* `TauCeti.cubeNorm_walsh`: Walsh characters have norm `1`.
* `TauCeti.expect_mul_le_cubeNorm_mul_cubeNorm`: Hölder's inequality
  `𝔼 x, f x * g x ≤ cubeNorm p f * cubeNorm q g` for conjugate exponents `p` and `q`.
* `TauCeti.cubeNorm_rpow_le_rpow_mul_rpow`: Lyapunov's inequality, the log-convexity of
  `r ↦ cubeNorm r f ^ r`.
* `TauCeti.norm_toLp_eq_rpow_mul_cubeNorm`: the unnormalized `ℓᵖ` norm of a vector-valued function
  on the cube is a power of the number of points times the cube norm of its pointwise norm.
* `TauCeti.eLpNorm_uniformOn_univ_eq_ofReal_cubeNorm`: the measure-theoretic `Lᵖ` seminorm for the
  uniform probability measure is the cube norm of the pointwise norm.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 1.4.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `L^p` norm `(𝔼 x, |f x| ^ p) ^ p⁻¹` of a real function on the cube, for the uniform
probability measure. It is a norm for `1 ≤ p`. -/
noncomputable def cubeNorm (p : ℝ) (f : (ι → ZMod 2) → ℝ) : ℝ :=
  (𝔼 x, |f x| ^ p) ^ p⁻¹

lemma cubeNorm_def (p : ℝ) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p f = (𝔼 x, |f x| ^ p) ^ p⁻¹ := (rfl)

lemma cubeNorm_nonneg (p : ℝ) (f : (ι → ZMod 2) → ℝ) : 0 ≤ cubeNorm p f :=
  rpow_nonneg (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) _

/-- For a nonnegative exponent, the cube norm is monotone in the mean of `|f| ^ p`. -/
lemma cubeNorm_le_cubeNorm_of_expect_rpow_le {p : ℝ} (hp : 0 ≤ p) {f g : (ι → ZMod 2) → ℝ}
    (h : 𝔼 x, |f x| ^ p ≤ 𝔼 x, |g x| ^ p) : cubeNorm p f ≤ cubeNorm p g := by
  rw [cubeNorm_def, cubeNorm_def]
  exact rpow_le_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) h (inv_nonneg.2 hp)

/-- For a nonnegative exponent, the cube norm is monotone in pointwise absolute values. -/
lemma cubeNorm_mono {p : ℝ} (hp : 0 ≤ p) {f g : (ι → ZMod 2) → ℝ}
    (h : ∀ x, |f x| ≤ |g x|) : cubeNorm p f ≤ cubeNorm p g :=
  cubeNorm_le_cubeNorm_of_expect_rpow_le hp
    (expect_le_expect fun x _ ↦ rpow_le_rpow (abs_nonneg _) (h x) hp)

/-- The `L^2` norm squared is the mean square. -/
lemma cubeNorm_two_sq (f : (ι → ZMod 2) → ℝ) : cubeNorm 2 f ^ 2 = 𝔼 x, f x ^ 2 := by
  have h : 0 ≤ 𝔼 x, f x ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [cubeNorm_def, rpow_two, sq_abs]
  exact_mod_cast rpow_inv_natCast_pow h two_ne_zero

/-- The `p`-th power of the `L^p` norm is the mean of `|f| ^ p`. -/
lemma cubeNorm_rpow (p : ℝ) (f : (ι → ZMod 2) → ℝ) : cubeNorm p f ^ p = 𝔼 x, |f x| ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact rpow_inv_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hp

/-- The `L^r` norm of `|f| ^ p` is the `p`-th power of the `L^(p * r)` norm of `f`. -/
lemma cubeNorm_abs_rpow (p r : ℝ) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm r (fun x ↦ |f x| ^ p) = cubeNorm (p * r) f ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cubeNorm_def]
  have hA : 0 ≤ 𝔼 x, |f x| ^ (p * r) := expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
  simp_rw [cubeNorm_def, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
    ← rpow_mul (abs_nonneg _), ← rpow_mul hA, mul_inv, mul_comm p⁻¹, mul_assoc,
    inv_mul_cancel₀ hp, mul_one]

/-- A Walsh character has norm `1` in every `L^p`. -/
@[simp] lemma cubeNorm_walsh (p : ℝ) (S : Finset ι) : cubeNorm p (walsh S) = 1 := by
  simp [cubeNorm_def]

/-- The norm is absolutely homogeneous. -/
lemma cubeNorm_smul {p : ℝ} (hp : p ≠ 0) (c : ℝ) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p (c • f) = |c| * cubeNorm p f := by
  simp_rw [cubeNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_expect]
  rw [mul_rpow (rpow_nonneg (abs_nonneg _) _)
      (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _),
    rpow_rpow_inv (abs_nonneg _) hp]

/-- **Monotonicity in the exponent.** On the cube with its uniform probability measure, the
`L^p` norm increases with `p`. -/
theorem cubeNorm_le_cubeNorm {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p f ≤ cubeNorm q f := by
  have hq : 0 < q := hp.trans_le hpq
  set N : ℝ := (Fintype.card (ι → ZMod 2) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hA : 0 ≤ 𝔼 x, |f x| ^ p := expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
  -- Jensen's inequality for the convex function `t ↦ t ^ (q / p)` and the uniform weights.
  have hJ : (𝔼 x, |f x| ^ p) ^ (q / p) ≤ 𝔼 x, |f x| ^ q := by
    have h := rpow_arith_mean_le_arith_mean_rpow univ (fun _ ↦ N⁻¹) (fun x ↦ |f x| ^ p)
      (fun _ _ ↦ inv_nonneg.2 hN.le) (by simp [N])
      (fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) ((one_le_div hp).2 hpq)
    simp_rw [← rpow_mul (abs_nonneg _), mul_div_cancel₀ q hp.ne', ← mul_sum] at h
    simpa only [Fintype.expect_eq_sum_div_card, inv_mul_eq_div, N] using h
  calc cubeNorm p f = ((𝔼 x, |f x| ^ p) ^ (q / p)) ^ q⁻¹ := by
        rw [cubeNorm_def, ← rpow_mul hA, div_mul_eq_mul_div, mul_inv_cancel₀ hq.ne', one_div]
    _ ≤ cubeNorm q f := rpow_le_rpow (rpow_nonneg hA _) hJ (inv_nonneg.2 hq.le)

/-- **Minkowski's inequality** on the cube: for `1 ≤ p`, the `L^p` norm satisfies the triangle
inequality. -/
theorem cubeNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : (ι → ZMod 2) → ℝ) :
    cubeNorm p (f + g) ≤ cubeNorm p f + cubeNorm p g := by
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  have h := Lp_add_le univ f g hp
  simp_rw [cubeNorm_def, Pi.add_apply, Fintype.expect_eq_sum_div_card,
    div_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hN.le, ← add_div, ← one_div]
  gcongr

/-- **Hölder's inequality** on the cube: for conjugate exponents `p` and `q`, the mean of the
product of two functions is at most the product of their norms. -/
theorem expect_mul_le_cubeNorm_mul_cubeNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : (ι → ZMod 2) → ℝ) : 𝔼 x, f x * g x ≤ cubeNorm p f * cubeNorm q g := by
  simp_rw [cubeNorm_def, Fintype.expect_eq_sum_div_card]
  set N : ℝ := (Fintype.card (ι → ZMod 2) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hNN : N ^ p⁻¹ * N ^ q⁻¹ = N := by
    rw [← rpow_add hN, hpq.inv_add_inv_eq_one, rpow_one]
  have h := inner_le_Lp_mul_Lq univ f g hpq
  rw [div_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hN.le,
    div_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hN.le, div_mul_div_comm, hNN]
  simpa only [one_div] using div_le_div_of_nonneg_right h hN.le

/-- **Lyapunov's inequality** on the cube: for `0 ≤ p`, `0 ≤ q` and `0 ≤ θ ≤ 1`, the map
`r ↦ cubeNorm r f ^ r` is log-convex, that is, with `r = θ * p + (1 - θ) * q`,
`cubeNorm r f ^ r ≤ cubeNorm p f ^ (θ * p) * cubeNorm q f ^ ((1 - θ) * q)`. -/
theorem cubeNorm_rpow_le_rpow_mul_rpow {p q θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm (θ * p + (1 - θ) * q) f ^ (θ * p + (1 - θ) * q) ≤
      cubeNorm p f ^ (θ * p) * cubeNorm q f ^ ((1 - θ) * q) := by
  set N : ℝ := (Fintype.card (ι → ZMod 2) : ℝ)
  have h := lyapunov_inequality_of_nonneg (s := univ) (w := fun _ ↦ N⁻¹) (f := fun x ↦ |f x|)
    (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) (fun _ _ ↦ abs_nonneg _) hp hq hθ₀ hθ₁
  -- Each weighted sum is a mean, that is, a power of a cube norm.
  have hmean (r : ℝ) : ∑ x, N⁻¹ * |f x| ^ r = cubeNorm r f ^ r := by
    rw [← mul_sum, inv_mul_eq_div, ← Fintype.expect_eq_sum_div_card, cubeNorm_rpow]
  rwa [hmean, hmean, hmean, ← rpow_mul (cubeNorm_nonneg _ _), ← rpow_mul (cubeNorm_nonneg _ _),
    mul_comm p θ, mul_comm q (1 - θ)] at h

/-- The `ℓᵖ` norm of a vector-valued function on the cube, for the counting measure, is
`(2 ^ n) ^ p⁻¹` times the normalized `L^p` norm of its pointwise norm, where `2 ^ n` is the number
of points. -/
theorem norm_toLp_eq_rpow_mul_cubeNorm {E : Type*} [SeminormedAddCommGroup E] {p : ℝ}
    (hp : 0 < p) (f : (ι → ZMod 2) → E) :
    ‖WithLp.toLp (.ofReal p) f‖ =
      (Fintype.card (ι → ZMod 2) : ℝ) ^ p⁻¹ * cubeNorm p (fun x ↦ ‖f x‖) := by
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  rw [PiLp.norm_eq_sum (by rwa [ENNReal.toReal_ofReal hp.le]), ENNReal.toReal_ofReal hp.le,
    cubeNorm_def, Fintype.expect_eq_sum_div_card, one_div,
    ← mul_rpow hN.le (div_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hN.le),
    mul_div_cancel₀ _ hN.ne']
  simp only [abs_norm]

/-- On the cube, a norm inequality for the `ℓʳ` norms is the same inequality for the normalized
`Lʳ` norms. -/
theorem norm_toLp_le_mul_norm_toLp_iff {E : Type*} [SeminormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    {C : ℝ} {f g : (ι → ZMod 2) → E} :
    ‖WithLp.toLp (.ofReal r) f‖ ≤ C * ‖WithLp.toLp (.ofReal r) g‖ ↔
      cubeNorm r (fun x ↦ ‖f x‖) ≤ C * cubeNorm r (fun x ↦ ‖g x‖) := by
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  rw [norm_toLp_eq_rpow_mul_cubeNorm hr, norm_toLp_eq_rpow_mul_cubeNorm hr, mul_left_comm,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hN _)]

open MeasureTheory ProbabilityTheory in
/-- The measure-theoretic `Lᵖ` seminorm of a vector-valued function on the cube, for the uniform
probability measure, is the cube norm of its pointwise norm. -/
theorem eLpNorm_uniformOn_univ_eq_ofReal_cubeNorm {E : Type*} [SeminormedAddGroup E]
    [MeasurableSpace (ι → ZMod 2)] [MeasurableSingletonClass (ι → ZMod 2)] {p : ℝ} (hp : 0 < p)
    (f : (ι → ZMod 2) → E) :
    eLpNorm f (.ofReal p) (uniformOn Set.univ) = ENNReal.ofReal (cubeNorm p fun x ↦ ‖f x‖) := by
  rw [← eLpNorm_norm_of_seminormedAddGroup _ .of_discrete,
    MemLp.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness)
      MemLp.of_discrete, ENNReal.toReal_ofReal hp.le]
  simp only [Probability.integral_uniformOn_univ_eq_expect, cubeNorm_def, Real.norm_eq_abs,
    abs_norm]

end TauCeti
