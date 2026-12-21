/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.CauchyKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Holomorphic functions of difference quotients and Calderón's commutators

Let `h : ℝ → ℝ` be `L`-Lipschitz. For a function `F : ℂ → ℂ` holomorphic on an open disc
`ball 0 R` with `L < R`, the difference quotient `(h x - h y) / (x - y)` lies in
`[-L, L] ⊆ ball 0 R` for every `x ≠ y`. By Cauchy's integral formula on the circle `C(0, R)`,
the kernel `F ((h x - h y) / (x - y)) / (x - y)` decomposes as a contour integral of Cauchy
kernels:

`F ((h x - h y) / (x - y)) * (x - y)⁻¹ =
  (2 * π * I)⁻¹ * ∮ ζ in C(0, R), F ζ * cauchyCurveKernel (fun s ↦ ζ * s - h s) x y`.

For every `ζ ∈ sphere 0 R`, the rotated curve `s ↦ (conj ζ / R) * (ζ * s - h s)` is accretive with
constant `δ = R - L > 0` and Lipschitz with constant `M = R + L`, uniformly in `ζ`. Thus any
uniform `L²` bound for Cauchy integrals on accretive Lipschitz curves transfers immediately to
the contour operator `(2 * π * I)⁻¹ • ∮ ζ in C(0, R), F ζ • T ζ`.

For the **`k`-th Calderón commutator kernel**

`calderonCommutatorKernel h k x y = ((h x - h y) / (x - y)) ^ k * (x - y)⁻¹`,

the Cauchy kernel of `z_λ(s) = s + λ * h s` expands as the geometric series
`∑_{k=0}^∞ (-λ) ^ k * calderonCommutatorKernel h k x y` for `‖λ‖ * L < 1`. Applying Cauchy's
estimate (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) on the circle of radius
`(1 - 1 / (k + 1)) / L` to any holomorphic family `T : ℂ → E` into a complete complex normed
space `E` bounded by
`(1 - ‖λ‖ * L)⁻¹ * P ((1 + ‖λ‖ * L) / (1 - ‖λ‖ * L))` yields the
`O((k + 1) P(2(k + 1)) L^k)` Taylor-coefficient bound `TauCeti.norm_taylorCoeff_le_exp_mul`.
Applying this estimate to the commutator operators `C_k` additionally requires the operator-level
expansion `T_λ = ∑ (-λ)^k C_k` and an `L²` bound on `T_λ`, which are not proved in this file
(Calderón, 1977; Coifman–McIntosh–Meyer, 1982).

## Main declarations

* `TauCeti.calderonCommutatorKernel`: the `k`-th Calderón commutator kernel.
* `TauCeti.rotatedCurve_accretive_and_lipschitz`: uniform accretivity `δ = R - L` and Lipschitz
  bound `M = R + L` for `s ↦ (conj ζ / R) * (ζ * s - h s)` on `sphere 0 R`.
* `TauCeti.holomorphicDifferenceQuotientKernel_eq_circleIntegral`: Cauchy integral representation
  of `F ((h x - h y) / (x - y)) / (x - y)`.
* `TauCeti.norm_contourOperator_le`: norm bound for the contour-integrated operator
  `(2 * π * I)⁻¹ • ∮ ζ in C(0, R), F ζ • T ζ`.
* `TauCeti.hasSum_calderonCommutatorKernel`: geometric series expansion of
  `cauchyCurveKernel (fun s ↦ s + λ * h s)` in terms of `calderonCommutatorKernel h k`.
* `TauCeti.perturbedCurve_accretive_and_lipschitz`: accretivity `1 - ‖λ‖ * L` and Lipschitz
  constant `1 + ‖λ‖ * L` of `s ↦ s + λ * h s`.
* `TauCeti.norm_taylorCoeff_le_exp_mul`: Cauchy's estimate giving
  `‖(k!)⁻¹ • iteratedDeriv k T 0‖ ≤ Real.exp 1 * (k + 1) * P (2 * (k + 1)) * L ^ k`.

## References

* A. P. Calderón, *Cauchy integrals on Lipschitz curves and related operators*, Proc. Natl. Acad.
  Sci. USA **74** (1977), no. 4, 1324–1327.
* R. R. Coifman, A. McIntosh, and Y. Meyer, *L'intégrale de Cauchy définit un opérateur borné sur
  `L²` pour les courbes lipschitziennes*, Ann. of Math. (2) **116** (1982), 361–387.
-/

public section

open Metric Set Complex
open scoped NNReal Real ComplexConjugate

namespace TauCeti

/-- The **`k`-th Calderón commutator kernel** associated to `h : ℝ → ℝ`:
`((h x - h y) / (x - y)) ^ k * (x - y)⁻¹`. -/
noncomputable def calderonCommutatorKernel (h : ℝ → ℝ) (k : ℕ) (x y : ℝ) : ℂ :=
  (((h x - h y : ℝ) : ℂ) / ((x : ℂ) - y)) ^ k * ((x : ℂ) - y)⁻¹

theorem calderonCommutatorKernel_def (h : ℝ → ℝ) (k : ℕ) (x y : ℝ) :
    calderonCommutatorKernel h k x y =
      (((h x - h y : ℝ) : ℂ) / ((x : ℂ) - y)) ^ k * ((x : ℂ) - y)⁻¹ :=
  (rfl)

@[simp]
theorem calderonCommutatorKernel_self (h : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    calderonCommutatorKernel h k x x = 0 := by
  simp [calderonCommutatorKernel_def]

/-- For `k = 0`, the Calderón commutator kernel is the Hilbert kernel `(x - y)⁻¹`. -/
@[simp]
theorem calderonCommutatorKernel_zero (h : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorKernel h 0 x y = ((x : ℂ) - y)⁻¹ := by
  simp [calderonCommutatorKernel_def]

/-- For a constant function `h` and `k ≥ 1`, the `k`-th Calderón commutator kernel vanishes. -/
@[simp]
theorem calderonCommutatorKernel_const (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    calderonCommutatorKernel (fun _ ↦ c) k x y = 0 := by
  simp [calderonCommutatorKernel_def, zero_pow (by omega : k ≠ 0)]

/-- For a linear function `h s = L * s`, the `k`-th Calderón commutator kernel is
`L ^ k * (x - y)⁻¹`. -/
theorem calderonCommutatorKernel_linear (L : ℝ) (k : ℕ) (x y : ℝ) :
    calderonCommutatorKernel (fun s ↦ L * s) k x y = (L : ℂ) ^ k * ((x : ℂ) - y)⁻¹ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [calderonCommutatorKernel_self]
  have hne : (x : ℂ) - y ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hxy)
  have hq : (((L * x - L * y : ℝ) : ℂ) / ((x : ℂ) - y)) = (L : ℂ) := by
    rw [← mul_sub, Complex.ofReal_mul, Complex.ofReal_sub, mul_div_cancel_right₀ _ hne]
  rw [calderonCommutatorKernel_def, hq]

/-- For `h : ℝ → ℝ` `L`-Lipschitz, the difference quotient has norm at most `L` (it is `0` on the
diagonal). -/
theorem norm_complexDifferenceQuotient_le {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (x y : ℝ) :
    ‖(((h x - h y : ℝ) : ℂ) / ((x : ℂ) - y))‖ ≤ (L : ℝ) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hd : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  have hlip : |h x - h y| ≤ (L : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hh.dist_le_mul x y
  rw [norm_div, Complex.norm_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact (div_le_iff₀ hd).2 hlip

/-- **Uniform accretivity and Lipschitz bound for the rotated contour curve.** For `L`-Lipschitz
`h`,
`0 < R`, and `ζ ∈ sphere 0 R`, the rotated curve `s ↦ (conj ζ / R) * (ζ * s - h s)` is accretive
with constant `R - L` and Lipschitz with constant `R + L`. -/
theorem rotatedCurve_accretive_and_lipschitz {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    {R : ℝ} (hR : 0 < R) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) R) :
    let u : ℂ := conj ζ / (R : ℂ)
    ‖u‖ = 1 ∧
    (∀ ⦃x y : ℝ⦄, x ≤ y → (R - (L : ℝ)) * (y - x) ≤
      (u * (ζ * (y : ℂ) - (h y : ℂ)) - u * (ζ * (x : ℂ) - (h x : ℂ))).re) ∧
    (∀ x y : ℝ, ‖u * (ζ * (x : ℂ) - (h x : ℂ)) - u * (ζ * (y : ℂ) - (h y : ℂ))‖ ≤
      (R + (L : ℝ)) * dist x y) := by
  have hζ_norm : ‖ζ‖ = R := by simpa only [mem_sphere_zero_iff_norm] using hζ
  intro u
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, RCLike.norm_conj, hζ_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, div_self hR.ne']
  -- Verify accretivity (`δ = R - L`) and Lipschitz (`M = R + L`) bounds for the rotated curve.
  refine ⟨hu_norm, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · have hdiff : u * (ζ * (y : ℂ) - (h y : ℂ)) - u * (ζ * (x : ℂ) - (h x : ℂ)) =
        (R : ℂ) * ((y - x : ℝ) : ℂ) - u * ((h y - h x : ℝ) : ℂ) := by
      have huζ : u * ζ = (R : ℂ) := by
        simp only [u, div_mul_eq_mul_div, Complex.conj_mul', hζ_norm, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
      calc u * (ζ * (y : ℂ) - (h y : ℂ)) - u * (ζ * (x : ℂ) - (h x : ℂ))
          = (u * ζ) * ((y : ℂ) - (x : ℂ)) - u * ((h y : ℂ) - (h x : ℂ)) := by ring
        _ = (R : ℂ) * ((y - x : ℝ) : ℂ) - u * ((h y - h x : ℝ) : ℂ) := by
            rw [huζ]; push_cast; ring
    rw [hdiff, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_le : (u * ((h y - h x : ℝ) : ℂ)).re ≤ (L : ℝ) * (y - x) := by
      calc (u * ((h y - h x : ℝ) : ℂ)).re
          ≤ ‖u * ((h y - h x : ℝ) : ℂ)‖ := Complex.re_le_norm _
        _ = |h y - h x| := by rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (L : ℝ) * |y - x| := by simpa only [Real.dist_eq] using hh.dist_le_mul y x
        _ = (L : ℝ) * (y - x) := by rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith
  · rw [← mul_sub, norm_mul, hu_norm, one_mul]
    have hsub : (ζ * (x : ℂ) - (h x : ℂ)) - (ζ * (y : ℂ) - (h y : ℂ)) =
        ζ * ((x - y : ℝ) : ℂ) - ((h x - h y : ℝ) : ℂ) := by push_cast; ring
    rw [hsub]
    have hlip : |h x - h y| ≤ (L : ℝ) * |x - y| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x y
    calc ‖ζ * ((x - y : ℝ) : ℂ) - ((h x - h y : ℝ) : ℂ)‖
        ≤ ‖ζ * ((x - y : ℝ) : ℂ)‖ + ‖((h x - h y : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = R * |x - y| + |h x - h y| := by
          rw [norm_mul, hζ_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ R * |x - y| + (L : ℝ) * |x - y| := by linarith
      _ = (R + (L : ℝ)) * dist x y := by rw [Real.dist_eq]; ring

/-- **Cauchy integral representation of `F ((h x - h y) / (x - y)) / (x - y)`.** For `h : ℝ → ℝ`
`L`-Lipschitz and `F : ℂ → ℂ` continuous on `closedBall 0 R` and complex differentiable on
`ball 0 R` with `L < R`, for every `x` and `y`,
`F ((h x - h y) / (x - y)) * (x - y)⁻¹ =
(2 * π * I)⁻¹ * ∮ ζ in C(0, R), F ζ * cauchyCurveKernel (fun s ↦ ζ * s - h s) x y`. -/
theorem holomorphicDifferenceQuotientKernel_eq_circleIntegral {h : ℝ → ℝ} {L : ℝ≥0}
    (hh : LipschitzWith L h) {R : ℝ} (hLR : (L : ℝ) < R) {F : ℂ → ℂ}
    (hFc : ContinuousOn F (closedBall 0 R)) (hFd : DifferentiableOn ℂ F (ball 0 R))
    (x y : ℝ) :
    F (((h x - h y : ℝ) : ℂ) / ((x : ℂ) - y)) * ((x : ℂ) - y)⁻¹ =
      (2 * π * I : ℂ)⁻¹ *
        ∮ ζ in C(0, R), F ζ * cauchyCurveKernel (fun s : ℝ ↦ ζ * (s : ℂ) - (h s : ℂ)) x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [cauchyCurveKernel_self, circleIntegral]
  set q : ℂ := ((h x - h y : ℝ) : ℂ) / ((x : ℂ) - y)
  have hq_mem : q ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact (norm_complexDifferenceQuotient_le hh x y).trans_lt hLR
  have hcauchy : ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ - q)⁻¹ • F ζ) = F q :=
    two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty hq_mem hFc fun z hz ↦
        (hFd z hz.1).differentiableAt (isOpen_ball.mem_nhds hz.1)
  have hxy_ne : (x : ℂ) - y ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hxy)
  have hker (ζ : ℂ) :
      ((x : ℂ) - y)⁻¹ * ((ζ - q)⁻¹ * F ζ) =
        F ζ * cauchyCurveKernel (fun s : ℝ ↦ ζ * (s : ℂ) - (h s : ℂ)) x y := by
    rw [cauchyCurveKernel_def]
    have hden : (ζ - q) * ((x : ℂ) - y) =
        (ζ * (x : ℂ) - (h x : ℂ)) - (ζ * (y : ℂ) - (h y : ℂ)) := by
      simp only [q]
      field_simp [hxy_ne]
      push_cast
      ring
    rw [← hden, mul_inv]
    ring
  calc F q * ((x : ℂ) - y)⁻¹
      = (2 * π * I : ℂ)⁻¹ * (((x : ℂ) - y)⁻¹ • ∮ ζ in C(0, R), (ζ - q)⁻¹ • F ζ) := by
        rw [← hcauchy, smul_eq_mul, smul_eq_mul]; ring
    _ = (2 * π * I : ℂ)⁻¹ *
          ∮ ζ in C(0, R), ((x : ℂ) - y)⁻¹ • ((ζ - q)⁻¹ • F ζ) := by
        rw [← circleIntegral.integral_smul]
    _ = (2 * π * I : ℂ)⁻¹ *
          ∮ ζ in C(0, R), F ζ * cauchyCurveKernel (fun s : ℝ ↦ ζ * (s : ℂ) - (h s : ℂ)) x y := by
        congr 1
        refine circleIntegral.integral_congr (by linarith [L.coe_nonneg]) fun ζ _ ↦ ?_
        rw [smul_eq_mul, smul_eq_mul, hker]

/-- **Norm bound for the contour-integrated operator**
`(2 * π * I)⁻¹ • ∮ ζ in C(0, R), F ζ • T ζ`: if `‖F ζ‖ ≤ M_F` and `‖T ζ‖ ≤ B` on
`sphere 0 R` (with `0 ≤ R`), then the contour operator has norm at most
`R * M_F * B`. -/
theorem norm_contourOperator_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R M_F B : ℝ} (hR : 0 ≤ R)
    {F : ℂ → ℂ} {T : ℂ → E}
    (hF : ∀ ζ ∈ sphere (0 : ℂ) R, ‖F ζ‖ ≤ M_F)
    (hT : ∀ ζ ∈ sphere (0 : ℂ) R, ‖T ζ‖ ≤ B) :
    ‖(2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), F ζ • T ζ‖ ≤ R * M_F * B := by
  have hM : 0 ≤ M_F := (norm_nonneg _).trans (hF R (by simp [abs_of_nonneg hR]))
  have hle : ∀ ζ ∈ sphere (0 : ℂ) R, ‖F ζ • T ζ‖ ≤ M_F * B := fun ζ hζ ↦ by
    rw [norm_smul]
    exact mul_le_mul (hF ζ hζ) (hT ζ hζ) (norm_nonneg _) hM
  calc ‖(2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), F ζ • T ζ‖
      ≤ R * (M_F * B) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hle
    _ = R * M_F * B := (mul_assoc _ _ _).symm

/-- **Accretivity and Lipschitz bound for the perturbed curve `z_λ(s) = s + λ * h s`.**
For `h` `L`-Lipschitz, `z_λ` satisfies the accretivity lower bound with constant `1 - ‖λ‖ * L`
and Lipschitz bound with constant `1 + ‖λ‖ * L`. -/
theorem perturbedCurve_accretive_and_lipschitz {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (lam : ℂ) :
    (∀ ⦃x y : ℝ⦄, x ≤ y → (1 - ‖lam‖ * (L : ℝ)) * (y - x) ≤
      (((y : ℂ) + lam * (h y : ℂ)) - ((x : ℂ) + lam * (h x : ℂ))).re) ∧
    (∀ x y : ℝ, ‖((x : ℂ) + lam * (h x : ℂ)) - ((y : ℂ) + lam * (h y : ℂ))‖ ≤
      (1 + ‖lam‖ * (L : ℝ)) * dist x y) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · have hdiff : ((y : ℂ) + lam * (h y : ℂ)) - ((x : ℂ) + lam * (h x : ℂ)) =
        ((y - x : ℝ) : ℂ) + lam * ((h y - h x : ℝ) : ℂ) := by push_cast; ring
    rw [hdiff, Complex.add_re, Complex.ofReal_re]
    have hre : -(‖lam‖ * (L : ℝ) * (y - x)) ≤ (lam * ((h y - h x : ℝ) : ℂ)).re := by
      have h1 : |(lam * ((h y - h x : ℝ) : ℂ)).re| ≤ ‖lam * ((h y - h x : ℝ) : ℂ)‖ :=
        Complex.abs_re_le_norm _
      have h2 : ‖lam * ((h y - h x : ℝ) : ℂ)‖ ≤ ‖lam‖ * (L : ℝ) * (y - x) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlip : |h y - h x| ≤ (L : ℝ) * (y - x) := by
          have := hh.dist_le_mul y x
          rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)] at this
        calc ‖lam‖ * |h y - h x| ≤ ‖lam‖ * ((L : ℝ) * (y - x)) :=
              mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
          _ = ‖lam‖ * (L : ℝ) * (y - x) := (mul_assoc _ _ _).symm
      linarith [(abs_le.1 (h1.trans h2)).1]
    linarith
  · have hdiff : ((x : ℂ) + lam * (h x : ℂ)) - ((y : ℂ) + lam * (h y : ℂ)) =
        ((x - y : ℝ) : ℂ) + lam * ((h x - h y : ℝ) : ℂ) := by push_cast; ring
    rw [hdiff]
    have hlip : |h x - h y| ≤ (L : ℝ) * |x - y| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x y
    calc ‖((x - y : ℝ) : ℂ) + lam * ((h x - h y : ℝ) : ℂ)‖
        ≤ ‖((x - y : ℝ) : ℂ)‖ + ‖lam * ((h x - h y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |x - y| + ‖lam‖ * |h x - h y| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |x - y| + ‖lam‖ * ((L : ℝ) * |x - y|) := by gcongr
      _ = (1 + ‖lam‖ * (L : ℝ)) * dist x y := by rw [Real.dist_eq]; ring

/-- **Power series expansion of the perturbed Cauchy kernel in terms of Calderón's commutators.**
For `h` `L`-Lipschitz and `‖lam‖ * L < 1`,
`∑_{k=0}^∞ (-lam) ^ k * calderonCommutatorKernel h k x y =
cauchyCurveKernel (fun s ↦ s + lam * h s) x y`. -/
theorem hasSum_calderonCommutatorKernel {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    {lam : ℂ} (hlam : ‖lam‖ * (L : ℝ) < 1) (x y : ℝ) :
    HasSum (fun k : ℕ ↦ (-lam) ^ k * calderonCommutatorKernel h k x y)
      (cauchyCurveKernel (fun s : ℝ ↦ (s : ℂ) + lam * (h s : ℂ)) x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [calderonCommutatorKernel_self, cauchyCurveKernel_self, hasSum_zero]
  set q : ℂ := ((h x - h y : ℝ) : ℂ) / ((x : ℂ) - y)
  have hnorm_lt : ‖-lam * q‖ < 1 := by
    rw [norm_mul, norm_neg]
    exact (mul_le_mul_of_nonneg_left (norm_complexDifferenceQuotient_le hh x y)
      (norm_nonneg _)).trans_lt
      hlam
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm_lt
  have hmul := hgeom.mul_right ((x : ℂ) - y)⁻¹
  have hxy_ne : (x : ℂ) - y ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hxy)
  have hsum_eq : (1 - -lam * q)⁻¹ * ((x : ℂ) - y)⁻¹ =
      cauchyCurveKernel (fun s : ℝ ↦ (s : ℂ) + lam * (h s : ℂ)) x y := by
    rw [cauchyCurveKernel_def, ← mul_inv]
    congr 1
    simp only [q]
    field_simp [hxy_ne]
    push_cast
    ring
  rw [hsum_eq] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [calderonCommutatorKernel_def, mul_pow, mul_assoc]

private theorem inv_one_sub_inv_add_one_pow_le_exp {k : ℕ} (hk : 1 ≤ k) :
    (1 - ((k : ℝ) + 1)⁻¹)⁻¹ ^ k ≤ Real.exp 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hρ_eq : (1 - ((k : ℝ) + 1)⁻¹)⁻¹ = 1 + (k : ℝ)⁻¹ := by
    field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]
    ring
  rw [hρ_eq]
  have hexp : 1 + (k : ℝ)⁻¹ ≤ Real.exp ((k : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp ((k : ℝ)⁻¹)]
  calc (1 + (k : ℝ)⁻¹) ^ k ≤ (Real.exp ((k : ℝ)⁻¹)) ^ k :=
        pow_le_pow_left₀ (by positivity) hexp k
    _ = Real.exp ((k : ℝ) * (k : ℝ)⁻¹) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp 1 := by rw [mul_inv_cancel₀ hk_pos.ne']

/-- **Cauchy's estimate for Taylor coefficients under the Coifman–McIntosh–Meyer growth bound.**
Let `T : ℂ → E` be a complex-differentiable map on `ball 0 L⁻¹` (with `0 < L`) into a complete
complex normed space `E`, satisfying
`‖T lam‖ ≤ (1 - ‖lam‖ * L)⁻¹ * P ((1 + ‖lam‖ * L) / (1 - ‖lam‖ * L))`
for all `lam ∈ ball 0 L⁻¹`, where `P : ℝ → ℝ` is monotone and nonnegative.
Then for every `k ≥ 1`, the `k`-th Taylor coefficient satisfies
`‖(k.factorial : ℂ)⁻¹ • iteratedDeriv k T 0‖ ≤ Real.exp 1 * (k + 1) * P (2 * (k + 1)) * L ^ k`.
Applying this estimate to the Calderón commutator operators `C_k` requires the operator-level
identity `T_λ = ∑ (-λ)^k C_k`, which is not proved here. -/
theorem norm_taylorCoeff_le_exp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : ℂ → E} {L : ℝ} (hL : 0 < L)
    (hT : DifferentiableOn ℂ T (ball (0 : ℂ) L⁻¹))
    {P : ℝ → ℝ} (hP_mono : Monotone P) (hP_nonneg : ∀ t, 0 ≤ P t)
    (hbound : ∀ lam ∈ ball (0 : ℂ) L⁻¹,
      ‖T lam‖ ≤ (1 - ‖lam‖ * L)⁻¹ * P ((1 + ‖lam‖ * L) / (1 - ‖lam‖ * L)))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖((k.factorial : ℂ)⁻¹) • iteratedDeriv k T 0‖ ≤
      Real.exp 1 * ((k : ℝ) + 1) * P (2 * ((k : ℝ) + 1)) * L ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  -- Choose the contour radius `R = (1 - 1 / (k + 1)) / L` inside `ball 0 L⁻¹`.
  set ρ : ℝ := 1 - ((k : ℝ) + 1)⁻¹
  have hρ_pos : 0 < ρ := by
    simp only [ρ]
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (k : ℝ) + 1)]
  have hρ_lt : ρ < 1 := by
    simp only [ρ]
    linarith [inv_pos.2 (by linarith : (0 : ℝ) < (k : ℝ) + 1)]
  set R : ℝ := ρ / L
  have hR_pos : 0 < R := div_pos hρ_pos hL
  have hR_lt : R < L⁻¹ := by
    simp only [R, div_eq_mul_inv]
    exact mul_lt_of_lt_one_left (inv_pos.2 hL) hρ_lt
  have hdiff : DiffContOnCl ℂ T (ball (0 : ℂ) R) := by
    refine ⟨hT.mono (ball_subset_ball hR_lt.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR_pos.ne']
    exact (hT.mono (closedBall_subset_ball hR_lt)).continuousOn
  have hsphere : ∀ z ∈ sphere (0 : ℂ) R,
      ‖T z‖ ≤ ((k : ℝ) + 1) * P (2 * ((k : ℝ) + 1)) := by
    intro z hz
    have hznorm : ‖z‖ = R := by simpa only [mem_sphere_zero_iff_norm] using hz
    have hz_ball : z ∈ ball (0 : ℂ) L⁻¹ := by rw [mem_ball_zero_iff, hznorm]; exact hR_lt
    have hRL : R * L = ρ := div_mul_cancel₀ ρ hL.ne'
    have h1sub : 1 - ‖z‖ * L = ((k : ℝ) + 1)⁻¹ := by rw [hznorm, hRL]; simp [ρ]
    have h1add : 1 + ‖z‖ * L ≤ 2 := by rw [hznorm, hRL]; linarith
    calc ‖T z‖ ≤ (1 - ‖z‖ * L)⁻¹ * P ((1 + ‖z‖ * L) / (1 - ‖z‖ * L)) := hbound z hz_ball
      _ = ((k : ℝ) + 1) * P ((1 + ‖z‖ * L) * ((k : ℝ) + 1)) := by
          rw [h1sub, inv_inv, div_inv_eq_mul]
      _ ≤ ((k : ℝ) + 1) * P (2 * ((k : ℝ) + 1)) := by
          gcongr
          exact hP_mono (mul_le_mul_of_nonneg_right h1add (by positivity))
  -- Apply Cauchy's estimate on `sphere 0 R` and bound `ρ⁻¹ ^ k ≤ exp 1`.
  have hcauchy :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hdiff hsphere
  have hρ_inv_pow : ρ⁻¹ ^ k ≤ Real.exp 1 := inv_one_sub_inv_add_one_pow_le_exp hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k T 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * (((k : ℝ) + 1) * P (2 * ((k : ℝ) + 1))) / R ^ k) :=
        mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.2 hfac_pos.le)
    _ = ρ⁻¹ ^ k * (((k : ℝ) + 1) * P (2 * ((k : ℝ) + 1))) * L ^ k := by
        simp only [R, div_pow, inv_pow]
        field_simp [hfac_pos.ne', hρ_pos.ne', hL.ne']
    _ ≤ Real.exp 1 * (((k : ℝ) + 1) * P (2 * ((k : ℝ) + 1))) * L ^ k := by
        have hPnn := hP_nonneg (2 * ((k : ℝ) + 1))
        gcongr
    _ = Real.exp 1 * ((k : ℝ) + 1) * P (2 * ((k : ℝ) + 1)) * L ^ k := by ring

end TauCeti
