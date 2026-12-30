/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Integral.Swap
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral

/-!
# Mellin transform of Tricomi's function

For `U(a, b, t) = Complex.kummerU a b t`, `Complex.integrableOn_cpow_mul_kummerU` proves
absolute convergence and `Complex.integral_cpow_mul_kummerU` evaluates the transform
  `∫₀^∞ t^{s-1} U(a, b, t) dt = Γ(s) Γ(a - s) Γ(s - b + 1) / (Γ(a) Γ(a - b + 1))` for
  `max(Re b - 1, 0) < Re s < Re a` (DLMF 13.10.11).

For `Re a > 0`, the Laplace integral of `U` (DLMF 13.4.4) and Fubini's theorem
(`Complex.integral_integral_cpow_mul_exp_neg_mul_mul`) reduce the Mellin transform of `U`
to a Beta integral over the half-line (DLMF 13.10.11).

## References

* NIST Digital Library of Mathematical Functions, §13.10, <https://dlmf.nist.gov/13.10>.
* W. Magnus, F. Oberhettinger, R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §6.1.2, pp. 266–267, and §6.6.1, pp. 278–282.

The statements and the proof strategies are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Confluent/Integrals/Laplace.lean` and
`DLMF/Confluent/TricomiLaplace.lean`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-- The norm of the weight of the Laplace integral of `U(a, c, ·)` at `u > 0`. -/
private theorem norm_kummerU_weight (a c : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖(Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))‖ =
      ‖(Gamma a)⁻¹‖ * (u ^ (a.re - 1) * (1 + u) ^ (c.re - a.re - 1)) := by
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, ← ofReal_one, ← ofReal_add,
    norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

/-- For `Re a > 0` and `t > 0`, the Laplace integral of `U(a, c, t)` (DLMF 13.4.4) puts the
weighted integrand `t^{s-1} e^{-zt} U(a, c, t)` in the form of an integral over `u` for fixed `t`.
Integrating over `t` then gives a double integral. -/
private theorem cpow_mul_exp_neg_mul_mul_kummerU_eq_integral {a : ℂ} (ha : 0 < a.re) (c s z : ℂ)
    {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) * exp (-(z * t)) * kummerU a c t = ∫ u in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * exp (-((z + u) * t)) *
        ((Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))) := by
  rw [kummerU_eq_integral ha (by simpa using ht), ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [show -((z + u) * t) = -(z * t) + -((t : ℂ) * u) by ring, exp_add]
  ring

/-- Absolute convergence and evaluation of the Mellin integral in DLMF 13.10.11. -/
private theorem mellin_kummerU {a b s : ℂ} (hs : 0 < s.re) (hbs : (b - 1).re < s.re)
    (hsa : s.re < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * kummerU a b t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * kummerU a b t =
      Gamma s * Gamma (a - s) * Gamma (s - b + 1) * (Gamma a)⁻¹ * (Gamma (a - b + 1))⁻¹ := by
  have ha : 0 < a.re := hs.trans hsa
  have has : 0 < (a - s).re := by simpa using hsa
  have hsb : 0 < (s - b + 1).re := by simp only [sub_re, add_re, one_re] at hbs ⊢; linarith
  set g : ℝ → ℂ := fun u => (Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (b - a - 1))
    with hg
  have hgi : IntegrableOn (fun u : ℝ => ((0 : ℂ).re + u) ^ (-s.re) * ‖g u‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_one_add_rpow has hsb).const_mul
      ‖(Gamma a)⁻¹‖) (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    rw [zero_re, zero_add, hg, norm_kummerU_weight a b hu, show (a - s).re - 1 = -s.re + (a.re - 1)
      by simp; ring, Real.rpow_add hu, show -((a - s).re + (s - b + 1).re) = b.re - a.re - 1 by
      simp; ring]
    ring
  obtain ⟨hi, hval⟩ := integral_integral_cpow_mul_exp_neg_mul_mul hs le_rfl hgi
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * kummerU a b t = ∫ u in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * exp (-((0 + u) * t)) * g u := fun t ht => by
    simpa using cpow_mul_exp_neg_mul_mul_kummerU_eq_integral ha b s 0 ht
  refine ⟨hi.congr_fun (fun t ht => (hpt t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hval]
  have hpt' : ∀ u ∈ Ioi (0 : ℝ), (0 + (u : ℂ)) ^ (-s) * g u = (Gamma a)⁻¹ *
      ((u : ℂ) ^ (a - s - 1) * ((1 + u : ℝ) : ℂ) ^ (-(a - s + (s - b + 1)))) := by
    intro u (hu : 0 < u)
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
    rw [zero_add, hg, show a - s - 1 = -s + (a - 1) by ring, cpow_add _ _ hu0, ofReal_add,
      ofReal_one, show -(a - s + (s - b + 1)) = b - a - 1 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt', integral_const_mul,
    integral_cpow_mul_add_cpow has hsb one_pos, show a - s + (s - b + 1) = a - b + 1 by ring,
    ofReal_one, one_cpow]
  ring

/-- Absolute convergence of the Mellin transform of Tricomi's function for
`max(Re b - 1, 0) < Re s < Re a` (DLMF 13.10.11). -/
theorem integrableOn_cpow_mul_kummerU {a b s : ℂ} (hs : 0 < s.re) (hbs : (b - 1).re < s.re)
    (hsa : s.re < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * kummerU a b t) (Ioi 0) :=
  (mellin_kummerU hs hbs hsa).1

/-- **The Mellin transform of `U`** (DLMF 13.10.11): for `max(Re b - 1, 0) < Re s < Re a`,
`∫₀^∞ t^{s-1} U(a, b, t) dt = Γ(s) Γ(a - s) Γ(s - b + 1) / (Γ(a) Γ(a - b + 1))`. -/
theorem integral_cpow_mul_kummerU {a b s : ℂ} (hs : 0 < s.re) (hbs : (b - 1).re < s.re)
    (hsa : s.re < a.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * kummerU a b t =
      Gamma s * Gamma (a - s) * Gamma (s - b + 1) * (Gamma a)⁻¹ * (Gamma (a - b + 1))⁻¹ :=
  (mellin_kummerU hs hbs hsa).2

end Complex
