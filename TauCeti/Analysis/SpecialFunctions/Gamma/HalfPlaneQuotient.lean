/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.LaplaceTransform.PowerBound
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Exp.Substitution

/-!
# A bound for Gamma quotients in the right half-plane

For real `a ≥ 0` and `b` with `b - a ≥ 1`, and `z ≠ 0` in the closed right half-plane,
`|Γ(z + a) / Γ(z + b)| ≤ |z| ^ (a - b)`.

The proof starts from Euler's Beta integral in the form
`Γ(z + a) / Γ(z + b) = Γ(b - a)⁻¹ ∫₀^∞ e^{-zu} e^{-au} (1 - e^{-u})^{b - a - 1} du` for `Re z > 0`.
In the right half-plane `|e^{-au}| ≤ 1` and `|1 - e^{-u}| ≤ |u|`, so the kernel is at most
`|u| ^ (b - a - 1)`. Rotation of the path to the ray `ph u = -ph z`
(`TauCeti.norm_integral_cexp_neg_mul_smul_le`) bounds the integral by
`∫₀^∞ e^{-|z| r} r^{b - a - 1} dr = Γ(b - a) |z| ^ (a - b)`. The imaginary axis follows by
continuity.

## Main results

* `Complex.Gamma_div_Gamma_add_eq_integral`: the Beta integral as a Laplace integral.
* `Complex.norm_Gamma_add_div_Gamma_add_le`: the bound for the quotient (DLMF 5.6.8).

## References

* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov), (5.6.8).
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Gamma/Inequalities.lean`: the proof by rotation of the path.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-- **The Beta integral as a Laplace integral**: for `Re w > 0` and `Re c > 0`,
`Γ(w) / Γ(w + c) = Γ(c)⁻¹ ∫₀^∞ e^{-wt} (1 - e^{-t})^{c - 1} dt`. -/
theorem Gamma_div_Gamma_add_eq_integral {w c : ℂ} (hw : 0 < w.re) (hc : 0 < c.re) :
    Gamma w / Gamma (w + c) =
      (Gamma c)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(w * t)) * (1 - cexp (-t)) ^ (c - 1) := by
  have hB : betaIntegral w c =
      ∫ t in Ioi (0 : ℝ), cexp (-(w * t)) * (1 - cexp (-t)) ^ (c - 1) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have h := TauCeti.integral_comp_exp_neg_Ioi
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ (c - 1)) 0
    rw [neg_zero, Real.exp_zero] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hexp : (Real.exp (-t) : ℂ) * (Real.exp (-t) : ℂ) ^ (w - 1) = cexp (-(w * t)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne'), ← ofReal_log
        (Real.exp_pos _).le, Real.log_exp, ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf
    simp only [real_smul]
    rw [← mul_assoc, hexp]
    push_cast
    rfl
  have h₁ : Gamma c ≠ 0 := Gamma_ne_zero_of_re_pos hc
  have h₂ : Gamma (w + c) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using add_pos hw hc)
  rw [← hB, div_eq_iff h₂, eq_comm, mul_assoc, inv_mul_eq_iff_eq_mul₀ h₁, mul_comm _ (Gamma _),
    ← Gamma_mul_Gamma_eq_betaIntegral hw hc, mul_comm]

/-- The bound for the quotient on the open right half-plane. -/
private theorem norm_Gamma_add_div_Gamma_add_le_of_re_pos {a b : ℝ} (ha : 0 ≤ a) (hab : 1 ≤ b - a)
    {z : ℂ} (hz : 0 < z.re) : ‖Gamma (z + a) / Gamma (z + b)‖ ≤ ‖z‖ ^ (a - b) := by
  have hc : 0 < b - a := by linarith
  let q (u : ℂ) : ℂ := cexp (-(a * u)) * (1 - cexp (-u)) ^ ((b - a - 1 : ℝ) : ℂ)
  have hq : DifferentiableOn ℂ q {u | 0 < u.re} := fun u (hu : 0 < u.re) ↦ by
    have hs : 1 - cexp (-u) ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (.inl ?_)
      have h := re_le_norm (cexp (-u))
      rw [norm_exp, neg_re] at h
      rw [sub_re, one_re]
      linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu)]
    have h₁ : DifferentiableAt ℂ (fun u ↦ cexp (-(a * u))) u := by fun_prop
    have h₂ : DifferentiableAt ℂ (fun u ↦ 1 - cexp (-u)) u := by fun_prop
    exact (h₁.mul (h₂.cpow (differentiableAt_const _) hs)).differentiableWithinAt
  have hbound (u : ℂ) (hu : 0 < u.re) : ‖q u‖ ≤ 1 * ‖u‖ ^ (b - a - 1) := by
    rw [norm_mul, norm_cpow_real]
    gcongr
    · rw [norm_exp, Real.exp_le_one_iff, neg_re, re_ofReal_mul]
      exact neg_nonpos.2 (mul_nonneg ha hu.le)
    · exact norm_one_sub_exp_neg_le hu.le
  have h := TauCeti.norm_integral_cexp_neg_mul_smul_le (by linarith) hq hbound hz
  have hker : ∫ t in Ioi (0 : ℝ), cexp (-((z + a) * t)) *
      (1 - cexp (-t)) ^ (((b - a : ℝ) : ℂ) - 1) = ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • q t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [q, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have hzb : z + (b : ℂ) = z + a + ((b - a : ℝ) : ℂ) := by push_cast; ring
  rw [one_mul, sub_add_cancel, neg_sub] at h
  rwa [hzb, Gamma_div_Gamma_add_eq_integral (by simpa using add_pos_of_pos_of_nonneg hz ha)
    (by simpa using hc), hker, norm_mul, norm_inv, Gamma_ofReal, norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos hc).le, inv_mul_le_iff₀ (Real.Gamma_pos_of_pos hc)]

/-- **A bound for Gamma quotients in the right half-plane** (DLMF 5.6.8): for real `a ≥ 0` and `b`
with `b - a ≥ 1`, and `z ≠ 0` with `Re z ≥ 0`, `|Γ(z + a) / Γ(z + b)| ≤ |z| ^ (a - b)`. -/
theorem norm_Gamma_add_div_Gamma_add_le {a b : ℝ} (ha : 0 ≤ a) (hab : 1 ≤ b - a) {z : ℂ}
    (hz : 0 ≤ z.re) (hz₀ : z ≠ 0) : ‖Gamma (z + a) / Gamma (z + b)‖ ≤ ‖z‖ ^ (a - b) := by
  -- `z + ε` tends to `z` from the open half-plane, and both sides are continuous at `z`.
  have hlim : Tendsto (fun ε : ℝ ↦ z + ε) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun ε : ℝ ↦ z + ε := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hΓ {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : z + x ≠ -m := by
    intro h
    have hre : z.re + x = -m := by simpa using congrArg re h
    have him : z.im = 0 := by simpa using congrArg im h
    exact hz₀ (Complex.ext (by simp only [zero_re]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) him)
  have hcont {x : ℝ} (hx : 0 ≤ x) : ContinuousAt (fun w : ℂ ↦ Gamma (w + x)) z :=
    (differentiableAt_Gamma _ (hΓ hx)).continuousAt.comp' (f := fun w : ℂ ↦ w + x) (by fun_prop)
  have hb : 0 ≤ b := by linarith
  have h₁ := (((hcont ha).div (hcont hb) (Gamma_ne_zero (hΓ hb))).norm.tendsto).comp hlim
  have h₂ := (continuousAt_id.norm.rpow_const (p := a - b)
    (.inl (norm_ne_zero_iff.2 hz₀))).tendsto.comp hlim
  refine le_of_tendsto_of_tendsto h₁ h₂ (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  exact norm_Gamma_add_div_Gamma_add_le_of_re_pos ha hab
    (by simpa using add_pos_of_nonneg_of_pos hz hε)

end Complex
