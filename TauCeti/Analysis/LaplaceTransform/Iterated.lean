/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# The Laplace transform of a Laplace transform

The Laplace transform of `t ↦ ∫ e^(-rt) g(r) dμ(r)` is the Stieltjes transform of `g`,

`∫₀^∞ e^(-st) (∫ e^(-rt) g(r) dμ(r)) dt = ∫ (s + r)⁻¹ g(r) dμ(r)`,

for a function `g` with values in a complex normed space and any measure `μ` on the real line,
provided that `Re s + r > 0` for `μ`-almost every `r` and that `(Re s + r)⁻¹ g(r)` is
`μ`-integrable. For Lebesgue measure on `(0, ∞)` and `Re s > 0` this is the iterated Laplace
transform.

## Main results

* `TauCeti.hasLaplace_integral_exp_neg_mul_smul`: the Laplace transform of
  `t ↦ ∫ e^(-rt) g(r) dμ(r)`.

## References

* D. V. Widder, *The Laplace Transform*, Princeton Mathematical Series 6, Princeton University
  Press, 1941, Chapter VIII (the Stieltjes transform).
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The case of an s-finite measure and a complete target of
`TauCeti.hasLaplace_integral_exp_neg_mul_smul`, where Fubini's theorem applies. -/
private theorem hasLaplace_integral_exp_neg_mul_smul_of_sFinite [CompleteSpace E]
    {μ : Measure ℝ} [SFinite μ] {g : ℝ → E} {s : ℂ} (hμ : ∀ᵐ r ∂μ, 0 < s.re + r)
    (hg : Integrable (fun r : ℝ ↦ (s.re + r)⁻¹ • g r) μ) :
    HasLaplace (fun t : ℝ ↦ ∫ r, Real.exp (-(r * t)) • g r ∂μ) s
      (∫ r, (s + r : ℂ)⁻¹ • g r ∂μ) := by
  have hgm : AEStronglyMeasurable g μ := by
    have hm : AEStronglyMeasurable (fun r : ℝ ↦ s.re + r) μ :=
      (measurable_const_add s.re).aestronglyMeasurable
    refine (hm.smul hg.aestronglyMeasurable).congr ?_
    filter_upwards [hμ] with r hr
    exact smul_inv_smul₀ hr.ne' (g r)
  have hker (r t : ℝ) : Complex.exp (-s * t) • Real.exp (-(r * t)) • g r =
      (Complex.exp (-s * t) • Complex.exp (-(r : ℂ) * t)) • g r := by
    rw [smul_assoc, ← Complex.coe_smul (Real.exp _)]
    push_cast
    rw [neg_mul (r : ℂ)]
  have hL {r : ℝ} (hr : 0 < s.re + r) :
      HasLaplace (fun t : ℝ ↦ Complex.exp (-(r : ℂ) * t)) s (s + r)⁻¹ := by
    simpa using hasLaplace_cexp_mul (w := -(r : ℂ)) (s := s) (by simpa using by linarith)
  have hnorm {r : ℝ} (hr : 0 < s.re + r) :
      ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-s * t) • Complex.exp (-(r : ℂ) * t)‖ = (s.re + r)⁻¹ := by
    have h := integral_exp_mul_Ioi (neg_lt_zero.2 hr) 0
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, ← Complex.exp_add, Complex.norm_exp]
    rw [← add_mul, Complex.re_mul_ofReal, Complex.add_re, Complex.neg_re, Complex.neg_re,
      Complex.ofReal_re, neg_add]
  have hint : Integrable (fun p : ℝ × ℝ ↦ (Complex.exp (-s * p.2) •
      Complex.exp (-(p.1 : ℂ) * p.2)) • g p.1) (μ.prod (volume.restrict (Ioi 0))) := by
    have hexp : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-s * p.2) • Complex.exp (-(p.1 : ℂ) * p.2) := by fun_prop
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Complex.exp (-s * p.2) •
        Complex.exp (-(p.1 : ℂ) * p.2)) • g p.1) (μ.prod (volume.restrict (Ioi 0))) :=
      hexp.aestronglyMeasurable.smul hgm.comp_fst
    refine (integrable_prod_iff hm).2 ?_
    refine ⟨?_, hg.norm.congr ?_⟩
    · filter_upwards [hμ] with r hr
      exact (hL hr).integrable.smul_const _
    · filter_upwards [hμ] with r hr
      simp only [norm_smul _ (g r)]
      rw [integral_mul_const, hnorm hr, Real.norm_of_nonneg (inv_pos.2 hr).le]
  have hinner (t : ℝ) : Complex.exp (-s * t) • ∫ r, Real.exp (-(r * t)) • g r ∂μ =
      ∫ r, (Complex.exp (-s * t) • Complex.exp (-(r : ℂ) * t)) • g r ∂μ := by
    simp only [← hker, integral_smul]
  refine HasLaplace.intro (hint.integral_prod_right.congr (.of_forall fun t ↦ (hinner t).symm)) ?_
  simp only [hinner]
  rw [← integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with r hr
  rw [integral_smul_const, (hL hr).integral_eq]

/-- **The Laplace transform of a Laplace transform.** If `Re s + r > 0` for `μ`-almost every `r`
and `r ↦ (Re s + r)⁻¹ g(r)` is `μ`-integrable, then `t ↦ ∫ e^(-rt) g(r) dμ(r)` has at `s` the
absolutely convergent Laplace transform `∫ (s + r)⁻¹ g(r) dμ(r)`. -/
theorem hasLaplace_integral_exp_neg_mul_smul {μ : Measure ℝ} {g : ℝ → E} {s : ℂ}
    (hμ : ∀ᵐ r ∂μ, 0 < s.re + r) (hg : Integrable (fun r : ℝ ↦ (s.re + r)⁻¹ • g r) μ) :
    HasLaplace (fun t : ℝ ↦ ∫ r, Real.exp (-(r * t)) • g r ∂μ) s
      (∫ r, (s + r : ℂ)⁻¹ • g r ∂μ) := by
  by_cases hE : CompleteSpace E
  swap
  · simpa only [integral_of_not_completeSpace hE] using hasLaplace_fun_zero s
  -- `g` vanishes almost everywhere off a set on which `μ` is sigma-finite
  have hS := hg.aefinStronglyMeasurable
  have hzero : ∀ᵐ r ∂μ, r ∉ hS.sigmaFiniteSet → g r = 0 := by
    have h := (ae_restrict_iff' hS.measurableSet.compl).1 hS.ae_eq_zero_compl
    filter_upwards [h, hμ] with r hr hrs hrS
    exact (smul_eq_zero.1 (hr hrS)).resolve_left (inv_ne_zero hrs.ne')
  have hres {R : Type} [SMulZeroClass R E] (k : ℝ → R) :
      ∫ r in hS.sigmaFiniteSet, k r • g r ∂μ = ∫ r, k r • g r ∂μ := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hzero] with r hr hrS
    rw [hr hrS, smul_zero]
  have h := hasLaplace_integral_exp_neg_mul_smul_of_sFinite
    (ae_restrict_of_ae hμ) (hg.restrict (s := hS.sigmaFiniteSet))
  rw [hres fun r : ℝ ↦ (s + r : ℂ)⁻¹] at h
  exact h.congr_ae (.of_forall fun t ↦ hres fun r : ℝ ↦ Real.exp (-(r * t)))

end TauCeti
