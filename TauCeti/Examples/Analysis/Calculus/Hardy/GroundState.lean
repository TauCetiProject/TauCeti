/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Calculus.Hardy.GroundState
import TauCeti.MeasureTheory.Integral.Radial.Dirichlet

/-!
# Check: the ground state identity for a function that is not radial

For a real `C¹` function `u` with compact support away from the origin of an inner product space of
dimension `n`, the ground state identity (`TauCeti.groundState_identity`) is

`∫ ‖∇u‖² - ((n - 2) / 2)² ∫ u² / ‖x‖² = ∫ ‖x‖ ^ (2 - n) ‖∇(‖x‖ ^ ((n - 2) / 2) u)‖²`.

In `ℝ³` we evaluate its three integrals independently for `u = (r - 1)⁴ (2 - r)⁴ cos θ` on the shell
`1 ≤ r ≤ 2`, extended by zero, where `θ` is the angle to a unit vector `e`:

* `∫ ‖∇u‖² = 652 π / 2297295` (`TauCeti.Examples.integral_sq_norm_fderiv_shellCosine`);
* `∫ u² / ‖x‖² = 2 π / 328185` (`TauCeti.Examples.integral_shellCosine_sq_div_norm_sq`);
* `∫ ‖x‖⁻¹ ‖∇(‖x‖ ^ (1 / 2) u)‖² = 1297 π / 4594590`
  (`TauCeti.Examples.integral_norm_rpow_mul_sq_norm_fderiv_shellCosine`).

The values satisfy the identity, `652 / 2297295 - (1 / 4) (2 / 328185) = 1297 / 4594590`. The
gradient of `u` has a tangential part, so this also tests the angular terms, which a radial function
does not. In dimension two both weights are `1` and the constant is `0`, so the identity is trivial.
-/

public section

noncomputable section

open MeasureTheory Module Metric Set Real
open scoped RealInnerProductSpace

namespace TauCeti.Examples

/-- In dimension two the two sides of the ground state identity are both `∫ ‖∇u‖²`, for every
function `u`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (hE : finrank ℝ E = 2) (u : E → ℝ) :
    (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) -
          (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ =
        ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ ∧
      ∫ x, ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) *
          ‖fderiv ℝ (fun y ↦ ‖y‖ ^ (((finrank ℝ E : ℝ) - 2) / 2) * u y) x‖ ^ 2 ∂μ =
        ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  simp [hE]

/-! ### The radial profile -/

/-- The function `(r - 1)⁴ (2 - r)⁴` on `[1, 2]`, extended by zero. -/
def shellProfile (r : ℝ) : ℝ := max ((r - 1) * (2 - r)) 0 ^ 4

theorem shellProfile_def (r : ℝ) : shellProfile r = max ((r - 1) * (2 - r)) 0 ^ 4 := (rfl)

theorem shellProfile_of_mem {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    shellProfile r = ((r - 1) * (2 - r)) ^ 4 := by
  rw [shellProfile_def, max_eq_left (mul_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hr.2))]

theorem shellProfile_of_notMem {r : ℝ} (hr : r ∉ Icc (1 : ℝ) 2) : shellProfile r = 0 := by
  have h : (r - 1) * (2 - r) ≤ 0 := by
    rcases not_and_or.1 hr with h | h <;> nlinarith
  rw [shellProfile_def, max_eq_right h, zero_pow four_ne_zero]

theorem hasDerivAt_shellProfile (r : ℝ) :
    HasDerivAt shellProfile (4 * max ((r - 1) * (2 - r)) 0 ^ 3 * (3 - 2 * r)) r := by
  have h : HasDerivAt (fun r : ℝ ↦ (r - 1) * (2 - r)) (3 - 2 * r) r := by
    refine (((hasDerivAt_id r).sub_const 1).mul ((hasDerivAt_id r).const_sub 2)).congr_deriv ?_
    simp only [id_eq]
    ring
  exact_mod_cast h.max_zero_pow (n := 4) (by norm_num)

theorem contDiff_shellProfile : ContDiff ℝ 1 shellProfile :=
  (contDiff_max_zero_pow (m := 1) (n := 4) (by norm_num)).comp (by fun_prop)

/-! ### The test function -/

/-- For a unit vector `e`, the function `(r - 1)⁴ (2 - r)⁴ cos θ` on the shell `1 ≤ r ≤ 2`, extended
by zero, where `r = ‖x‖` and `θ` is the angle between `x` and `e`. -/
def shellCosine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e x : E) : ℝ :=
  shellProfile ‖x‖ * (⟪e, x⟫ / ‖x‖)

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shellCosine_def (e x : E) :
    shellCosine e x = shellProfile ‖x‖ * (⟪e, x⟫ / ‖x‖) := (rfl)

theorem shellCosine_of_notMem (e : E) {x : E} (hx : ‖x‖ ∉ Icc (1 : ℝ) 2) :
    shellCosine e x = 0 := by
  rw [shellCosine_def, shellProfile_of_notMem hx, zero_mul]

theorem tsupport_shellCosine_subset (e : E) :
    tsupport (shellCosine e) ⊆ (‖·‖) ⁻¹' Icc (1 : ℝ) 2 :=
  closure_minimal (fun _ hx ↦ not_not.1 fun h ↦ hx (shellCosine_of_notMem e h))
    (isClosed_Icc.preimage continuous_norm)

theorem zero_notMem_tsupport_shellCosine (e : E) : (0 : E) ∉ tsupport (shellCosine e) :=
  fun h ↦ absurd (mem_preimage.1 (tsupport_shellCosine_subset e h)) (by norm_num [norm_zero])

theorem hasCompactSupport_shellCosine [FiniteDimensional ℝ E] (e : E) :
    HasCompactSupport (shellCosine e) :=
  .intro (isCompact_closedBall 0 2) fun _ hx ↦
    shellCosine_of_notMem e fun h ↦ hx (mem_closedBall_zero_iff.2 h.2)

theorem contDiff_shellCosine (e : E) : ContDiff ℝ 1 (shellCosine e) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 (zero_notMem_tsupport_shellCosine e))
  · exact (contDiff_shellProfile.contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul
      ((contDiffAt_const.inner ℝ contDiffAt_id).div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.2 hx))

end TestFunction

/-! ### The three integrals -/

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Integration in polar coordinates of a radial function on `ℝ³` that vanishes off the shell
`1 ≤ r ≤ 2`, where its product with `r²` is `q (r - 1)`. -/
private theorem integral_comp_norm_shell {h q : ℝ → ℝ}
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, (1 + s) ^ 2 * h (1 + s) = q s) (h0 : ∀ r ∉ Icc (1 : ℝ) 2, h r = 0) :
    ∫ x : ℝ³, h ‖x‖ = 4 * π * ∫ s in (0 : ℝ)..1, q s := by
  have hshift : ∫ s in (0 : ℝ)..1, q s = ∫ r in (1 : ℝ)..2, r ^ 2 * h r := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ (1 + s) ^ 2 * h (1 + s))
        fun s hs ↦ (hq s (by rwa [uIcc_of_le zero_le_one] at hs)).symm,
      intervalIntegral.integral_comp_add_left (fun r ↦ r ^ 2 * h r)]
    norm_num
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun r hr ↦ one_pos.trans_le hr.1
  rw [integral_fun_norm_addHaar volume h, finrank_euclideanSpace_fin, hshift,
    intervalIntegral.integral_of_le one_le_two, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
      fun r hr ↦ by rw [h0 r hr.2, smul_zero],
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  push_cast
  ring

private theorem shellProfile_one_add {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    shellProfile (1 + s) = (s * (1 - s)) ^ 4 := by
  rw [shellProfile_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring

private theorem deriv_shellProfile_one_add {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv shellProfile (1 + s) = 4 * (s * (1 - s)) ^ 3 * (1 - 2 * s) := by
  have h : (1 + s - 1) * (2 - (1 + s)) = s * (1 - s) := by ring
  rw [(hasDerivAt_shellProfile _).deriv, h,
    max_eq_left (mul_nonneg hs.1 (sub_nonneg.2 hs.2))]
  ring

private theorem deriv_shellProfile_of_notMem {r : ℝ} (hr : r ∉ Icc (1 : ℝ) 2) :
    deriv shellProfile r = 0 := by
  have h : (r - 1) * (2 - r) ≤ 0 := by
    rcases not_and_or.1 hr with h | h <;> nlinarith
  simp [(hasDerivAt_shellProfile r).deriv, max_eq_right h]

variable {e : ℝ³}

/-- In `ℝ³`, `∫ u² / ‖x‖² = 2 π / 328185` for `u = (r - 1)⁴ (2 - r)⁴ cos θ`. -/
theorem integral_shellCosine_sq_div_norm_sq (he : ‖e‖ = 1) :
    ∫ x, shellCosine e x ^ 2 / ‖x‖ ^ 2 = 2 * π / 328185 := by
  have hI : ∫ s in (0 : ℝ)..1, (s * (1 - s)) ^ 8 = 1 / 218790 := by
    have h (s : ℝ) : (s * (1 - s)) ^ 8 = s ^ 8 - 8 * s ^ 9 + 28 * s ^ 10 - 56 * s ^ 11 +
        70 * s ^ 12 - 56 * s ^ 13 + 28 * s ^ 14 - 8 * s ^ 15 + s ^ 16 := by ring
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
      intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  calc ∫ x, shellCosine e x ^ 2 / ‖x‖ ^ 2
      = ∫ x, shellProfile ‖x‖ ^ 2 / ‖x‖ ^ 2 * (⟪e, x⟫ / ‖x‖) ^ 2 := by
        simp only [shellCosine_def]
        congr with x
        ring
    _ = 1 / 3 * ∫ x : ℝ³, shellProfile ‖x‖ ^ 2 / ‖x‖ ^ 2 := by
        rw [integral_comp_norm_mul_sq_inner_div_norm volume (fun r ↦ shellProfile r ^ 2 / r ^ 2) e]
        simp [he]
    _ = 2 * π / 328185 := by
        rw [integral_comp_norm_shell (h := fun r ↦ shellProfile r ^ 2 / r ^ 2)
          (q := fun s ↦ (s * (1 - s)) ^ 8) (fun s hs ↦ ?_)
          fun r hr ↦ by simp [shellProfile_of_notMem hr], hI]
        · ring
        · have h1 : 1 + s ≠ 0 := by linarith [hs.1]
          rw [shellProfile_one_add hs]
          field_simp

/-- In `ℝ³`, `∫ ‖∇u‖² = 652 π / 2297295` for `u = (r - 1)⁴ (2 - r)⁴ cos θ`. -/
theorem integral_sq_norm_fderiv_shellCosine (he : ‖e‖ = 1) :
    ∫ x, ‖fderiv ℝ (shellCosine e) x‖ ^ 2 = 652 * π / 2297295 := by
  have hI : ∫ s in (0 : ℝ)..1, (16 * (1 + s) ^ 2 * (s * (1 - s)) ^ 6 * (1 - 2 * s) ^ 2 +
      2 * (s * (1 - s)) ^ 8) = 163 / 765765 := by
    have h (s : ℝ) : 16 * (1 + s) ^ 2 * (s * (1 - s)) ^ 6 * (1 - 2 * s) ^ 2 +
        2 * (s * (1 - s)) ^ 8 = 16 * s ^ 6 - 128 * s ^ 7 + 386 * s ^ 8 - 464 * s ^ 9 -
        104 * s ^ 10 + 848 * s ^ 11 - 692 * s ^ 12 - 176 * s ^ 13 + 584 * s ^ 14 - 336 * s ^ 15 +
        66 * s ^ 16 := by ring
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
      intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have h := integral_comp_norm_mul_sq_norm_fderiv_inner_div_norm volume (fun _ ↦ 1)
    (contDiff_shellProfile.differentiable one_ne_zero).differentiableOn e
  simp only [one_mul, he, finrank_euclideanSpace_fin, ← shellCosine_def] at h
  rw [h, integral_comp_norm_shell
    (h := fun r ↦ deriv shellProfile r ^ 2 + ((3 : ℕ) - 1) * (shellProfile r / r) ^ 2)
    (fun s hs ↦ ?_)
    fun r hr ↦ by simp [shellProfile_of_notMem hr, deriv_shellProfile_of_notMem hr], hI]
  · ring
  · have h1 : 1 + s ≠ 0 := by linarith [hs.1]
    rw [shellProfile_one_add hs, deriv_shellProfile_one_add hs]
    rw [div_pow, mul_add, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 2 h1)]
    push_cast
    ring

/-- In `ℝ³`, `∫ ‖x‖⁻¹ ‖∇(‖x‖ ^ (1 / 2) u)‖² = 1297 π / 4594590` for
`u = (r - 1)⁴ (2 - r)⁴ cos θ`. -/
theorem integral_norm_rpow_mul_sq_norm_fderiv_shellCosine (he : ‖e‖ = 1) :
    ∫ x, ‖x‖ ^ (-1 : ℝ) * ‖fderiv ℝ (fun y ↦ ‖y‖ ^ (1 / 2 : ℝ) * shellCosine e y) x‖ ^ 2 =
      1297 * π / 4594590 := by
  have hI : ∫ s in (0 : ℝ)..1, (((s * (1 - s)) ^ 4 / 2 +
      4 * (1 + s) * (s * (1 - s)) ^ 3 * (1 - 2 * s)) ^ 2 + 2 * (s * (1 - s)) ^ 8) =
        1297 / 6126120 := by
    have h (s : ℝ) : ((s * (1 - s)) ^ 4 / 2 +
        4 * (1 + s) * (s * (1 - s)) ^ 3 * (1 - 2 * s)) ^ 2 + 2 * (s * (1 - s)) ^ 8 =
        16 * s ^ 6 - 124 * s ^ 7 + 1417 / 4 * s ^ 8 - 362 * s ^ 9 - 265 * s ^ 10 + 946 * s ^ 11 -
        1237 / 2 * s ^ 12 - 358 * s ^ 13 + 727 * s ^ 14 - 390 * s ^ 15 + 297 / 4 * s ^ 16 := by
      ring
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
      intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  -- The profile of `‖x‖ ^ (1 / 2) u` and its derivative.
  have hd {r : ℝ} (hr : 0 < r) : HasDerivAt (fun r ↦ r ^ (1 / 2 : ℝ) * shellProfile r)
      (r ^ (1 / 2 : ℝ) * (shellProfile r / (2 * r) + deriv shellProfile r)) r := by
    refine ((hasDerivAt_rpow_const (.inl hr.ne')).mul
      (hasDerivAt_shellProfile r).differentiableAt.hasDerivAt).congr_deriv ?_
    rw [rpow_sub_one hr.ne']
    ring
  have hsq {r : ℝ} (hr : 0 ≤ r) : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← rpow_mul_natCast hr]
    norm_num
  have h := integral_comp_norm_mul_sq_norm_fderiv_inner_div_norm volume (fun r ↦ r ^ (-1 : ℝ))
    (fun r hr ↦ (hd hr).differentiableAt.differentiableWithinAt) e
  simp only [he, finrank_euclideanSpace_fin, mul_assoc, ← shellCosine_def] at h
  rw [h, integral_comp_norm_shell
    (h := fun r ↦ r ^ (-1 : ℝ) * (deriv (fun r ↦ r ^ (1 / 2 : ℝ) * shellProfile r) r ^ 2 +
      ((3 : ℕ) - 1) * (r ^ (1 / 2 : ℝ) * shellProfile r / r) ^ 2))
    (fun s hs ↦ ?_) fun r hr ↦ ?_, hI]
  · ring
  · have h1 : 0 < 1 + s := by linarith [hs.1]
    have h2 (a b : ℝ) : (1 + s) ^ 2 * ((1 + s)⁻¹ * ((1 + s) * (a / (2 * (1 + s)) + b) ^ 2 +
        ((3 : ℕ) - 1) * ((1 + s) * a ^ 2 / (1 + s) ^ 2))) =
          (a / 2 + (1 + s) * b) ^ 2 + 2 * a ^ 2 := by
      push_cast
      field_simp
      ring
    rw [(hd h1).deriv, mul_pow, div_pow, mul_pow, hsq h1.le, rpow_neg_one, h2,
      shellProfile_one_add hs, deriv_shellProfile_one_add hs]
    ring
  · have h1 : (fun r ↦ r ^ (1 / 2 : ℝ) * shellProfile r) =ᶠ[nhds r] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with t ht
      rw [shellProfile_of_notMem ht, mul_zero]
    rw [h1.deriv_eq, shellProfile_of_notMem hr]
    simp

/-- The function `u = (r - 1)⁴ (2 - r)⁴ cos θ` on `ℝ³` satisfies the hypotheses of the ground state
identity, and the values of the three integrals, computed without the identity, confirm it. -/
example (he : ‖e‖ = 1) :
    (ContDiff ℝ 1 (shellCosine e) ∧ HasCompactSupport (shellCosine e) ∧
        (0 : ℝ³) ∉ tsupport (shellCosine e)) ∧
      (∫ x, ‖fderiv ℝ (shellCosine e) x‖ ^ 2) -
          (((finrank ℝ ℝ³ : ℝ) - 2) / 2) ^ 2 * ∫ x, shellCosine e x ^ 2 / ‖x‖ ^ 2 =
        ∫ x, ‖x‖ ^ (2 - (finrank ℝ ℝ³ : ℝ)) *
          ‖fderiv ℝ (fun y ↦ ‖y‖ ^ (((finrank ℝ ℝ³ : ℝ) - 2) / 2) * shellCosine e y) x‖ ^ 2 := by
  refine ⟨⟨contDiff_shellCosine e, hasCompactSupport_shellCosine e,
    zero_notMem_tsupport_shellCosine e⟩, ?_⟩
  have h1 : (finrank ℝ ℝ³ : ℝ) = 3 := by simp
  rw [h1, show (2 : ℝ) - 3 = -1 by norm_num, show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num,
    integral_sq_norm_fderiv_shellCosine he, integral_shellCosine_sq_div_norm_sq he,
    integral_norm_rpow_mul_sq_norm_fderiv_shellCosine he]
  ring

end TauCeti.Examples
