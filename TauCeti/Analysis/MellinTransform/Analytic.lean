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
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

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
* `TauCeti.differentiableAt_mellin_of_isBigO_rpow`: holomorphy from power bounds at `0+` and at
  `∞` alone, with no integrability assumption; `TauCeti.differentiableAt_mellin_indicator_Ioc`,
  `TauCeti.differentiableAt_mellin_indicator_Ioi`: the same for the truncations to `(0, 1]` and
  `(1, ∞)`, from the power bound at the one remaining end.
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
  · exact ((by fun_prop : Measurable fun x : ℝ ↦ (Real.log x : ℂ)).aestronglyMeasurable.smul
      h₁.locallyIntegrableOn.aestronglyMeasurable).cpow_smul _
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
      hmeas.cpow_smul _) ((hf s.re hs).of_re_eq (ofReal_re _).symm)
    (mellinConvergent_log_smul hf hs).1 ?_ (hl₁.norm.add hl₂.norm) ?_
  · exact key.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    exact norm_mellinIntegrand_le_on_strip ((Real.log x : ℂ) • f x) hx
      (re_mem_Icc_of_norm_sub_le z (mem_ball_iff_norm.mp hz).le)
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
  have h := iteratedDeriv_eqOn_of_derivative_tower (n := r)
    (F := fun k ↦ mellin (fun x ↦ (Real.log x : ℂ) ^ k • f x))
    (isOpen_Ioo.preimage continuous_re) (by
      intro k _ z hz
      have hg : ∀ σ ∈ Ioo a b, MellinConvergent (fun x ↦ (Real.log x : ℂ) ^ k • f x) σ :=
        fun σ hσ ↦ mellinConvergent_log_pow_smul hf k hσ
      simpa only [smul_smul, ← pow_succ'] using hasDerivAt_mellin hg (s := z) hz)
  simpa only [pow_zero, one_smul] using h (show s ∈ re ⁻¹' Ioo a b from hs)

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

/-- If `f(t) = O(t^{-a})` as `t → ∞` and `f(t) = O(t^{-b})` as `t → 0+`, then `𝓜f` is holomorphic on
`b < Re s < a`. If `f` is not locally integrable on `(0, ∞)`, the Mellin integral converges
nowhere and `𝓜f` is `0`. -/
theorem differentiableAt_mellin_of_isBigO_rpow {s : ℂ} (hfa : f =O[atTop] fun t ↦ t ^ (-a))
    (hsa : s.re < a) (hfb : f =O[𝓝[>] 0] fun t ↦ t ^ (-b)) (hsb : b < s.re) :
    DifferentiableAt ℂ (mellin f) s := by
  by_cases hf : LocallyIntegrableOn f (Ioi 0)
  · exact mellin_differentiableAt_of_isBigO_rpow hf hfa hsa hfb hsb
  · rw [show mellin f = 0 from funext fun z ↦ integral_undef fun h ↦
      hf (MellinConvergent.locallyIntegrableOn (s := z) h)]
    exact differentiableAt_const 0

/-- If `f(t) = O(t^{-b})` as `t → 0+`, the Mellin transform of the truncation of `f` to `(0, 1]` is
holomorphic on `b < Re s`. -/
theorem differentiableAt_mellin_indicator_Ioc {s : ℂ} (hf : f =O[𝓝[>] 0] fun t ↦ t ^ (-b))
    (hs : b < s.re) : DifferentiableAt ℂ (mellin ((Ioc 0 1).indicator f)) s := by
  refine differentiableAt_mellin_of_isBigO_rpow (a := s.re + 1)
    ((Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl) (lt_add_one _)
    (hf.congr' ?_ EventuallyEq.rfl) hs
  · filter_upwards [eventually_gt_atTop 1] with t ht
    exact (indicator_of_notMem (fun (h : t ∈ Ioc 0 1) ↦ ht.not_ge h.2) f).symm
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (indicator_of_mem (Ioo_subset_Ioc_self ht) f).symm

/-- If `f(t) = O(t^{-a})` as `t → ∞`, the Mellin transform of the truncation of `f` to `(1, ∞)` is
holomorphic on `Re s < a`. -/
theorem differentiableAt_mellin_indicator_Ioi {s : ℂ} (hf : f =O[atTop] fun t ↦ t ^ (-a))
    (hs : s.re < a) : DifferentiableAt ℂ (mellin ((Ioi 1).indicator f)) s := by
  refine differentiableAt_mellin_of_isBigO_rpow (b := s.re - 1)
    (hf.congr' ?_ EventuallyEq.rfl) hs
    ((Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl) (sub_one_lt _)
  · filter_upwards [eventually_gt_atTop 1] with t ht
    exact (indicator_of_mem ht f).symm
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (indicator_of_notMem (fun (h : 1 < t) ↦ ht.2.not_gt h) f).symm

end TauCeti
