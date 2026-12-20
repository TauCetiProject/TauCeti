/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.MellinTransform.WeightedNorm
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Holomorphy of the Mellin transform and the logarithm rule

Let `f ∈ X_(a,b)`, written `∀ σ ∈ Ioo a b, MellinConvergent f σ`. Then for every `r : ℕ` the
function `(log x)^r f` is again in `X_(a,b)`, the Mellin transform `𝓜f` is holomorphic on the
strip `a < Re s < b`, and its derivatives are given by the logarithm rule
`(𝓜f)^{(r)}(s) = 𝓜[(log x)^r f](s)`. The proof differentiates under the integral sign: on a
neighbourhood of `s` inside the strip, `|log x| x^{σ-1}` is dominated by a multiple of
`x^{σ₁-1} + x^{σ₂-1}` for abscissae `a < σ₁ < σ₂ < b`. No completeness of `E` is needed (without
it every Bochner integral is `0`).

Adapted from B. Braams, `lean-SFIT`, `SFIT/Mellin/Analytic.lean`
(<https://github.com/bjbraams/lean-SFIT>). References: C. Bardaro, P. L. Butzer, I. Mantellini
and G. Schmeisser, *Mellin Analysis, Transform Theory, and Applications*, Birkhäuser, 2025,
Lemma 6.4 and Theorem 6.5, pp. 126–127; R. B. Paris and D. Kaminski, *Asymptotics and
Mellin–Barnes Integrals*, Cambridge University Press, 2001, (3.1.10), p. 82.

## Main results

* `TauCeti.mellinConvergent_log_smul`, `TauCeti.mellinConvergent_log_pow_smul`: `(log x) f` and
  `(log x)^r f` are in `X_(a,b)`.
* `TauCeti.hasDerivAt_mellin`: `(𝓜f)' = 𝓜[(log x) f]` on the strip.
* `TauCeti.differentiableOn_mellin`: holomorphy on the strip.
* `TauCeti.iteratedDeriv_mellin_eq`: `(𝓜f)^{(r)} = 𝓜[(log x)^r f]` on the strip.
* `TauCeti.iteratedDeriv_mellin`: the three statements together.
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {a b : ℝ}

/-- The logarithm rule, convergence part for one factor: if `f ∈ X_(a,b)`, then
`(log x) f ∈ X_{Re s}` for every `s` with `a < Re s < b`. -/
theorem mellinConvergent_log_smul (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) {s : ℂ}
    (hs : s.re ∈ Ioo a b) : MellinConvergent (fun x ↦ (Real.log x : ℂ) • f x) s := by
  obtain ⟨δ, hδ, hδs⟩ := (nhds_basis_Icc_pos s.re).mem_iff.1 (Ioo_mem_nhds hs.1 hs.2)
  have h₁ := hf (s.re - δ) (hδs (left_mem_Icc.2 (by linarith)))
  have h₂ := hf (s.re + δ) (hδs (right_mem_Icc.2 (by linarith)))
  refine ((h₁.norm.add h₂.norm).const_mul δ⁻¹).mono' ?_ ?_
  · exact aestronglyMeasurable_cpow_smul
      ((by fun_prop : Measurable fun x : ℝ ↦ (Real.log x : ℂ)).aestronglyMeasurable.smul
        h₁.locallyIntegrableOn.aestronglyMeasurable) _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have e (c : ℝ) : x ^ (s.re + c - 1) = x ^ (s.re - 1) * x ^ c := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, ofReal_re,
    Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
  rw [sub_eq_add_neg s.re δ, e, e]
  calc x ^ (s.re - 1) * (|Real.log x| * ‖f x‖)
      ≤ x ^ (s.re - 1) * (δ⁻¹ * (x ^ (-δ) + x ^ δ) * ‖f x‖) := by
        gcongr
        · exact Real.rpow_nonneg (le_of_lt hx) _
        · exact Real.abs_log_le_inv_mul_rpow_add_rpow (le_of_lt hx) hδ
    _ = _ := by ring

/-- The logarithm rule, convergence part: if `f ∈ X_(a,b)`, then `(log x)^r f ∈ X_{Re s}` for
every `r : ℕ` and every `s` with `a < Re s < b`. -/
theorem mellinConvergent_log_pow_smul (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (r : ℕ)
    {s : ℂ} (hs : s.re ∈ Ioo a b) :
    MellinConvergent (fun x ↦ (Real.log x : ℂ) ^ r • f x) s := by
  induction r generalizing s with
  | zero =>
    simpa only [pow_zero, one_smul] using (hf s.re hs).of_re_eq (ofReal_re _).symm
  | succ r ih =>
    simpa only [smul_smul, ← pow_succ'] using
      mellinConvergent_log_smul (fun σ hσ ↦ ih (by simpa only [ofReal_re] using hσ)) hs

/-- The logarithm rule for the first derivative: if `f ∈ X_(a,b)`, then
`(𝓜f)'(s) = 𝓜[(log x) f](s)` for `a < Re s < b`. -/
theorem hasDerivAt_mellin (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) {s : ℂ}
    (hs : s.re ∈ Ioo a b) :
    HasDerivAt (mellin f) (mellin (fun x ↦ (Real.log x : ℂ) • f x) s) s := by
  obtain ⟨ε, hε, hεs⟩ := (nhds_basis_Icc_pos s.re).mem_iff.1 (Ioo_mem_nhds hs.1 hs.2)
  have hl₁ := mellinConvergent_log_smul hf (s := ((s.re - ε : ℝ) : ℂ))
    (hεs (left_mem_Icc.2 (by linarith)))
  have hl₂ := mellinConvergent_log_smul hf (s := ((s.re + ε : ℝ) : ℂ))
    (hεs (right_mem_Icc.2 (by linarith)))
  have hmeas := (hf s.re hs).locallyIntegrableOn.aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (x : ℝ) ↦ (x : ℂ) ^ (z - 1) • f x)
    (F' := fun (z : ℂ) (x : ℝ) ↦ (x : ℂ) ^ (z - 1) • ((Real.log x : ℂ) • f x))
    (bound := fun x : ℝ ↦ ‖(x : ℂ) ^ (((s.re - ε : ℝ) : ℂ) - 1) • ((Real.log x : ℂ) • f x)‖ +
      ‖(x : ℂ) ^ (((s.re + ε : ℝ) : ℂ) - 1) • ((Real.log x : ℂ) • f x)‖)
    (Metric.ball_mem_nhds s hε) (Eventually.of_forall fun _ ↦
      aestronglyMeasurable_cpow_smul hmeas _) ((hf s.re hs).of_re_eq (ofReal_re _).symm)
    (aestronglyMeasurable_cpow_smul ((by fun_prop : Measurable fun x : ℝ ↦
      (Real.log x : ℂ)).aestronglyMeasurable.smul hmeas) _) ?_ (hl₁.norm.add hl₂.norm) ?_
  · exact key.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have h := (abs_re_le_norm (z - s)).trans (mem_ball_iff_norm.mp hz).le
    rw [sub_re, abs_le] at h
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, ofReal_re]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_add_rpow_of_mem_Icc hx ⟨by linarith, by linarith⟩) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
    -- the derivative of `w ↦ x ^ (w - 1) • f x` is `x ^ (w - 1) • (log x • f x)`
    have h := (((hasDerivAt_id z).sub_const 1).const_cpow (c := (x : ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).smul_const (f x)
    rw [id, mul_one, ← ofReal_log hx.le, ← smul_smul] at h
    exact h

/-- Holomorphy in the strip: if `f ∈ X_(a,b)`, then `𝓜f` is holomorphic on `a < Re s < b`. -/
theorem differentiableOn_mellin (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) :
    DifferentiableOn ℂ (mellin f) {s | s.re ∈ Ioo a b} := fun _ hs ↦
  (hasDerivAt_mellin hf hs).differentiableAt.differentiableWithinAt

/-- The logarithm rule: if `f ∈ X_(a,b)`, then `(𝓜f)^{(r)}(s) = 𝓜[(log x)^r f](s)` for every
`r : ℕ` and `a < Re s < b`. -/
theorem iteratedDeriv_mellin_eq (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (r : ℕ) {s : ℂ}
    (hs : s.re ∈ Ioo a b) :
    iteratedDeriv r (mellin f) s = mellin (fun x ↦ (Real.log x : ℂ) ^ r • f x) s := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    have hev : iteratedDeriv r (mellin f) =ᶠ[𝓝 s]
        mellin (fun x ↦ (Real.log x : ℂ) ^ r • f x) :=
      eventually_of_mem ((isOpen_Ioo.preimage continuous_re).mem_nhds hs) fun z hz ↦ ih hz
    have hg : ∀ σ ∈ Ioo a b, MellinConvergent (fun x ↦ (Real.log x : ℂ) ^ r • f x) σ :=
      fun σ hσ ↦ mellinConvergent_log_pow_smul hf r (by simpa only [ofReal_re] using hσ)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hasDerivAt_mellin hg hs).deriv]
    simp only [smul_smul, ← pow_succ']

/-- **The logarithm rule.** If `f ∈ X_(a,b)`, then `𝓜f` is holomorphic on the strip
`a < Re s < b`, and for every `r : ℕ` and `s` in the strip, `(log x)^r f ∈ X_{Re s}` and
`(𝓜f)^{(r)}(s) = 𝓜[(log x)^r f](s)`. -/
theorem iteratedDeriv_mellin (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) :
    DifferentiableOn ℂ (mellin f) {s | s.re ∈ Ioo a b} ∧
      ∀ (r : ℕ) (s : ℂ), s.re ∈ Ioo a b →
        MellinConvergent (fun x ↦ (Real.log x : ℂ) ^ r • f x) s ∧
          iteratedDeriv r (mellin f) s = mellin (fun x ↦ (Real.log x : ℂ) ^ r • f x) s :=
  ⟨differentiableOn_mellin hf, fun r _ hs ↦
    ⟨mellinConvergent_log_pow_smul hf r hs, iteratedDeriv_mellin_eq hf r hs⟩⟩

end TauCeti
