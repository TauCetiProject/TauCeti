/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin

/-!
# Laplace transforms as Mellin–Barnes integrals

The Cahen–Mellin integral writes `e^{-zt}` as an integral of `Γ(s) (zt)^{-s}` over a vertical line
`Re s = c`. Multiplying by `φ(t)`, integrating over `t > 0` and exchanging the integrals gives

`∫₀^∞ e^{-zt} φ(t) dt = (2π)⁻¹ ∫ Γ(c + iy) z^{-(c + iy)} 𝓜φ(1 - c - iy) dy`

for `c > 0` and `Re z > 0`, whenever the Mellin transform of `φ` converges absolutely on the line
`Re s = 1 - c`. This is the Parseval formula for Mellin transforms (DLMF 2.5.5) with the kernel
`e^{-t}`. The rate `z` may be complex because `Γ` decays exponentially on vertical lines.

## Main results

* `MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes`: the formula, with the absolute
  convergence of the vertical integral.
* `MellinConvergent.integral_cexp_neg_mul_smul_eq_inv_smul_mellinInv` expresses the transform
  for positive real parameters by Mellin inversion (DLMF 2.5.40).

## References

* NIST *Digital Library of Mathematical Functions*, [§2.5(i)](https://dlmf.nist.gov/2.5.i).
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §3.1.
-/

public section

open Complex MeasureTheory Set
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Laplace transform as a Mellin–Barnes integral.** Let `c > 0` and `Re z > 0`, and let the
Mellin transform of `φ` converge absolutely on the line `Re s = 1 - c`. Then
`y ↦ Γ(c + iy) z^{-(c + iy)} 𝓜φ(1 - c - iy)` is integrable, and
`∫₀^∞ e^{-zt} φ(t) dt = (2π)⁻¹ ∫ Γ(c + iy) z^{-(c + iy)} 𝓜φ(1 - c - iy) dy`. -/
theorem MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes {φ : ℝ → E} {c : ℝ}
    (hφ : MellinConvergent φ (1 - c)) (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun y : ℝ ↦ (Gamma (c + y * I) * z ^ (-((c : ℂ) + y * I))) •
        mellin φ (1 - (c + y * I))) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • φ t =
        (2 * π : ℂ)⁻¹ • ∫ y : ℝ, (Gamma (c + y * I) * z ^ (-((c : ℂ) + y * I))) •
          mellin φ (1 - (c + y * I)) := by
  by_cases hE : CompleteSpace E; swap
  · simp [mellin, integral_of_not_completeSpace hE]
  have hF := hφ.integrable_smul_cpow_smul (Asymptotics.integral_Gamma_mul_cpow_neg hc hz).1
    (w := fun y : ℝ ↦ 1 - ((c : ℂ) + y * I)) (by fun_prop) (by simp)
  refine ⟨hF.integral_prod_left.congr (.of_forall fun y ↦ by simp [mellin, integral_smul]), ?_⟩
  have hswap := integral_integral_swap (f := fun y t : ℝ ↦
    (Gamma (c + y * I) * z ^ (-((c : ℂ) + y * I))) •
      (t : ℂ) ^ (1 - ((c : ℂ) + y * I) - 1) • φ t) hF
  simp only [integral_smul] at hswap
  simp only [mellin]
  rw [hswap, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  -- the inner integral in `y` is the Cahen–Mellin integral at `z t`
  have hzt : 0 < (z * t).re := by simpa using mul_pos hz ht
  have hinner := (Asymptotics.integral_Gamma_mul_cpow_neg hc hzt).2
  simp only [smul_smul]
  rw [integral_smul_const, smul_smul]
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ (by simp [Real.pi_ne_zero]), ← hinner]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [mul_ofReal_cpow _ ht.le, mul_assoc, sub_sub_cancel_left]

/-- The Laplace transform as a Mellin inversion integral on a line `Re z = p < 1` on which the
Mellin transform converges absolutely (DLMF 2.5.40). -/
theorem MellinConvergent.integral_cexp_neg_mul_smul_eq_inv_smul_mellinInv
    {φ : ℝ → E} {p ζ : ℝ}
    (hφ : MellinConvergent φ p) (hp : p < 1) (hζ : 0 < ζ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) • φ t =
      (ζ : ℂ)⁻¹ • mellinInv p (fun z ↦ Gamma (1 - z) • mellin φ z) ζ⁻¹ := by
  have h := (MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes (φ := φ) (c := 1 - p)
    (by simpa using hφ) (by linarith) (z := ζ) (by simpa using hζ)).2
  have hinv := TauCeti.integral_cpow_add_mul_eq_mellinInv
    (fun z ↦ Gamma (1 - z) • mellin φ z) p (-1) hζ.le
  rw [ofReal_neg, ofReal_one, cpow_neg_one, ← Complex.coe_smul, ofReal_inv, ofReal_mul,
    ofReal_ofNat] at hinv
  rw [h, ← hinv,
    ← integral_neg_eq_self (fun y : ℝ ↦ (Gamma ((1 - p : ℝ) + y * I) *
      (ζ : ℂ) ^ (-(((1 - p : ℝ) : ℂ) + y * I))) • mellin φ (1 - (((1 - p : ℝ) : ℂ) + y * I)))
      volume]
  refine congrArg _ (integral_congr_ae (.of_forall fun y ↦ ?_))
  push_cast
  rw [show (1 : ℂ) - p + -y * I = 1 - (p + y * I) by ring, neg_sub, sub_sub_cancel,
    mul_comm, mul_smul, sub_eq_add_neg (p + y * I : ℂ)]
