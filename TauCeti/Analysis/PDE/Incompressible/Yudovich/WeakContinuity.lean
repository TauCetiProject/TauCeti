/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Yudovich
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Distribution.DuBoisReymond.Primitive
import TauCeti.Analysis.PDE.Transport.LogLipschitz
import TauCeti.MeasureTheory.Function.WeaklyContinuousRepresentative
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Weakly continuous representatives of Yudovich solutions

A Yudovich solution `ω` on `[a, b)` (`Orientation.IsYudovichSolution`) is determined only at
almost every time. Testing its weak form with `χ(t) ζ(x)` shows the following: at almost every
time, `t ↦ ∫ ω t ζ` agrees with the continuous function
`∫ ω₀ ζ + ∫_a^t ∫ ω s ⟨u s, ∇ζ⟩ ds`, where `u s = ω s ⋆ K`. Smooth compactly supported functions
are dense in `L²`. Hence `ω` agrees at almost every time with a family `ω'` of `L²` functions
that is weakly continuous on `[a, b]` and starts at `ω₀` in the sense of distributions.

Bounds that hold at almost every time pass to every time by duality. So `ω' t` is bounded in
`L¹ ∩ L^∞` for all `t ∈ [a, b]`, and its velocity `ω' t ⋆ K` is continuous in time at every
point. These are the hypotheses of the flow theorem in `BiotSavart/Flow.lean` and of the
Lagrangian uniqueness theorem in `BiotSavart/Lagrangian.lean`.

## Main declarations

* `Orientation.IsYudovichSolution.ae_integral_mul_eq`: the time identity against `ζ`.
* `Orientation.IsYudovichSolution.exists_weaklyContinuous`: the weakly continuous representative.
* `Orientation.IsYudovichSolution.exists_bounds_of_ae_eq`: its bounds at every time.
* `Orientation.continuousOn_convolution_biotSavartKernel_of_weak`: continuity in time of the
  velocity of a vorticity that is bounded in `L¹ ∩ L^∞` and weakly continuous in `L²`.
* `Orientation.IsYudovichSolution.integral_integral_mul_fderiv_add_integral_mul_eq_zero_of_ae_eq`:
  the representative satisfies the weak form.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8.
-/

public noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal Real Topology

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] {o : Orientation ℝ E (Fin 2)}
  {ω₀ : E → ℝ} {ω : ℝ → E → ℝ} {a b : ℝ}

namespace IsYudovichSolution

/-- At almost every time a Yudovich solution is integrable, with bounds uniform in time. -/
lemma exists_bounds (h : o.IsYudovichSolution ω₀ ω a b) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Ioo a b),
      Integrable (ω t) ∧ ∫ y, ‖ω t y‖ ≤ A ∧ ∀ᵐ y, ‖ω t y‖ ≤ M := by
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le
  refine ⟨C, C, C.coe_nonneg, C.coe_nonneg, ?_⟩
  filter_upwards [hC, h.aestronglyMeasurable.prodMk_left] with t ⟨h1, hinf⟩ hm
  have hm' : AEStronglyMeasurable (ω t) volume := hm
  have hi : Integrable (ω t) :=
    memLp_one_iff_integrable.1 (h1.trans_lt ENNReal.coe_lt_top)
  refine ⟨hi, ?_, ?_⟩
  · rw [integral_norm_eq_lintegral_eNorm hm', ← eLpNorm_one_eq_lintegral_eNorm hm']
    exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by simpa using h1)
  · filter_upwards [ae_le_eLpNormEssSup (f := ω t) (μ := volume)] with y hy
    rw [← eLpNorm_exponent_top hm'] at hy
    have h' : ‖ω t y‖₊ ≤ C := eNorm_le_coe.1 (hy.trans hinf)
    exact_mod_cast h'

/-- The velocity of a Yudovich solution is jointly measurable in time and space. -/
lemma aestronglyMeasurable_velocity (h : o.IsYudovichSolution ω₀ ω a b) :
    AEStronglyMeasurable (fun p : ℝ × E ↦ (ω p.1 ⋆[lsmul ℝ ℝ] o.biotSavartKernel) p.2)
      ((volume.restrict (Ioo a b)).prod volume) := by
  set μ := volume.restrict (Ioo a b)
  -- `((t, x), y) ↦ ((t, y), x)` preserves the product measure.
  have hσ : MeasurePreserving (fun q : (ℝ × E) × E ↦ ((q.1.1, q.2), q.1.2))
      ((μ.prod volume).prod volume) ((μ.prod volume).prod volume) :=
    ((measurePreserving_prodAssoc μ volume volume).symm _).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ volume volume))
  have h₁ : AEStronglyMeasurable (fun q : (ℝ × E) × E ↦ ω q.1.1 q.2)
      ((μ.prod volume).prod volume) :=
    (h.aestronglyMeasurable.comp_fst (ν := volume)).comp_measurePreserving hσ
  have h₂ : AEStronglyMeasurable (fun q : (ℝ × E) × E ↦ o.biotSavartKernel (q.1.2 - q.2))
      ((μ.prod volume).prod volume) :=
    (o.measurable_biotSavartKernel.comp (by fun_prop)).aestronglyMeasurable
  simpa [convolution_def] using (h₁.smul h₂).integral_prod_right'


/-! ### The time identity against test functions of space -/

/-- The velocity of a vorticity bounded by `A` in `L¹` and by `M` in `L^∞` is bounded by
`√(2 A M / π)`. -/
lemma norm_velocity_le {w : E → ℝ} {A M : ℝ} (hM0 : 0 ≤ M) (hw : Integrable w)
    (hA : ∫ y, ‖w y‖ ≤ A) (hM : ∀ᵐ y, ‖w y‖ ≤ M) (x : E) :
    ‖(w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖ ≤ √(2 * A * M / π) :=
  (o.norm_convolution_biotSavartKernel_le hw hM x).trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : 2 * ∫ y, ‖w y‖ ≤ 2 * A) hM0) Real.pi_pos.le))

/-- Against `ζ` and `x ↦ ∇ζ(x) u(x)`, a vorticity bounded in `L¹ ∩ L^∞` is integrable, with the
bounds `∫ |w| |ζ| ≤ A Bζ` and `∫ |w| |∇ζ u| ≤ A Dζ V`. -/
lemma integrable_mul_and_norm_integral_le {w : E → ℝ} {A M Bζ Dζ : ℝ} {ζ : E → ℝ}
    (hM0 : 0 ≤ M) (hw : Integrable w) (hA : ∫ y, ‖w y‖ ≤ A) (hM : ∀ᵐ y, ‖w y‖ ≤ M)
    (hζ : ContDiff ℝ 1 ζ) (hBζ : ∀ x, ‖ζ x‖ ≤ Bζ) (hDζ : ∀ x, ‖fderiv ℝ ζ x‖ ≤ Dζ) :
    Integrable (fun x ↦ w x * ζ x) ∧
      Integrable (fun x ↦ w x * fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) ∧
      ‖∫ x, w x * ζ x‖ ≤ A * Bζ ∧
      ‖∫ x, w x * fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)‖ ≤
        A * (Dζ * √(2 * A * M / π)) := by
  set V := √(2 * A * M / π)
  have hBζ0 : 0 ≤ Bζ := (norm_nonneg _).trans (hBζ 0)
  have hDζ0 : 0 ≤ Dζ := (norm_nonneg _).trans (hDζ 0)
  have huc : Continuous (w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) :=
    (o.logLipschitzWith_convolution_biotSavartKernel hw hM).continuous
  have hF : Continuous fun x ↦ fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) :=
    (hζ.continuous_fderiv one_ne_zero).clm_apply huc
  have hFb (x : E) : ‖fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)‖ ≤ Dζ * V :=
    (le_opNorm _ _).trans (mul_le_mul (hDζ x) (norm_velocity_le hM0 hw hA hM x) (norm_nonneg _)
      hDζ0)
  have hi₁ := hw.mul_bdd hζ.continuous.aestronglyMeasurable (ae_of_all _ hBζ)
  have hi₂ := hw.mul_bdd hF.aestronglyMeasurable (ae_of_all _ hFb)
  have hbound {f : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) :
      ‖∫ x, w x * f x‖ ≤ A * C := by
    refine (norm_integral_le_of_norm_le (hw.norm.mul_const C) (ae_of_all _ fun x ↦ ?_)).trans ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)
    · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hA hC
  exact ⟨hi₁, hi₂, hbound hBζ0 hBζ, hbound (mul_nonneg hDζ0 (Real.sqrt_nonneg _)) hFb⟩


/-- The time integrand `t ↦ ∫ ω t ⟨u t, ∇ζ⟩`, `u t = ω t ⋆ K`, is integrable on `(a, b)` for
every compactly supported `C¹` function `ζ`. -/
lemma integrableOn_integral_mul_fderiv (h : o.IsYudovichSolution ω₀ ω a b) {ζ : E → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    IntegrableOn (fun t ↦ ∫ x, ω t x * fderiv ℝ ζ x
      ((ω t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) (Ioo a b) := by
  obtain ⟨A, M, -, hM0, hb⟩ := h.exists_bounds
  obtain ⟨Bζ, hBζ⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨Dζ, hDζ⟩ :=
    (hζ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hζc.fderiv ℝ)
  have hFc : Continuous fun q : E × E ↦ fderiv ℝ ζ q.1 q.2 :=
    ((hζ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  exact .of_bound measure_Ioo_lt_top (AEStronglyMeasurable.integral_prod_right'
    (h.aestronglyMeasurable.mul (hFc.comp_aestronglyMeasurable
      (measurable_snd.aestronglyMeasurable.prodMk h.aestronglyMeasurable_velocity))))
    _ (hb.mono fun t ht ↦
      (integrable_mul_and_norm_integral_le (o := o) hM0 ht.1 ht.2.1 ht.2.2 hζ hBζ hDζ).2.2.2)

/-- **The time identity.** For a Yudovich solution and a smooth compactly supported `ζ`, at almost
every time `t ∈ (a, b)`,
`∫ ω t ζ = ∫ ω₀ ζ + ∫_a^t ∫ ω s ⟨u s, ∇ζ⟩ ds`, `u s = ω s ⋆ K`. -/
theorem ae_integral_mul_eq (h : o.IsYudovichSolution ω₀ ω a b)
    {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∫ x, ω t x * ζ x = (∫ x, ω₀ x * ζ x) +
      ∫ s in a..t, ∫ x, ω s x * fderiv ℝ ζ x ((ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨A, M, -, hM0, hb⟩ := h.exists_bounds
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  obtain ⟨Bζ, hBζ⟩ := hζ1.continuous.bounded_above_of_compact_support hζc
  obtain ⟨Dζ, hDζ⟩ :=
    (hζ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hζc.fderiv ℝ)
  have hI := fun t (ht : Integrable (ω t) ∧ ∫ y, ‖ω t y‖ ≤ A ∧ ∀ᵐ y, ‖ω t y‖ ≤ M) ↦
    integrable_mul_and_norm_integral_le (o := o) hM0 ht.1 ht.2.1 ht.2.2 hζ1 hBζ hDζ
  -- The two time integrands are measurable and bounded, hence integrable on `(a, b)`.
  have hgi : IntegrableOn (fun t ↦ ∫ x, ω t x * ζ x) (Ioo a b) :=
    .of_bound measure_Ioo_lt_top (AEStronglyMeasurable.integral_prod_right'
      (h.aestronglyMeasurable.mul hζ.continuous.aestronglyMeasurable.comp_snd))
      _ (hb.mono fun t ht ↦ (hI t ht).2.2.1)
  refine ae_eq_const_add_primitive hab hgi (h.integrableOn_integral_mul_fderiv hζ1 hζc)
    fun χ hχ hχc hχb ↦ ?_
  have hχ1 : Differentiable ℝ χ := hχ.differentiable (by simp)
  obtain ⟨hψc, hψs⟩ := hasCompactSupport_mul_comp hχc hζc
  have hw := h.integral_integral_mul_fderiv_add_integral_mul_eq_zero
    (ψ := fun p : ℝ × E ↦ χ p.1 * ζ p.2) ((hχ.comp contDiff_fst).mul (hζ.comp contDiff_snd)) hψc
    (hψs.trans (prod_mono hχb (subset_univ _)))
  simp only [fderiv_mul_comp_apply hχ1 (hζ1.differentiable one_ne_zero)] at hw
  have hinner : ∀ᵐ t ∂volume.restrict (Ioo a b), ∫ x, ω t x * (deriv χ t * ζ x + χ t *
      fderiv ℝ ζ x ((ω t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) = deriv χ t * (∫ x, ω t x * ζ x) +
      χ t * ∫ x, ω t x * fderiv ℝ ζ x ((ω t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) := by
    filter_upwards [hb] with t ht
    obtain ⟨hi₁, hi₂, -, -⟩ := hI t ht
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi₁.const_mul _)
      (hi₂.const_mul _)]
    congr 1; ext x; ring
  rw [integral_congr_ae hinner, show (fun x ↦ ω₀ x * (χ a * ζ x)) = fun x ↦ χ a * (ω₀ x * ζ x)
    by ext; ring, integral_const_mul] at hw
  exact hw

end IsYudovichSolution

/-! ### `L²` pairings and the velocity -/

/-- The `L²` pairing with an element equal almost everywhere to `g` is `∫ f g`. -/
lemma inner_eq_integral_mul {f d : Lp ℝ 2 (volume : Measure E)} {g : E → ℝ}
    (hd : (d : E → ℝ) =ᵐ[volume] g) : ⟪f, d⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (hd.mono fun x hx ↦ ?_)
  simp [hx, mul_comm]

/-- A function bounded in `L¹ ∩ L^∞` is in `L²`, with `‖f‖₂ ≤ √(M A)`. -/
lemma memLp_two_of_bounds {f : E → ℝ} {A M : ℝ} (hM0 : 0 ≤ M) (hf : Integrable f)
    (hA : ∫ y, ‖f y‖ ≤ A) (hM : ∀ᵐ y, ‖f y‖ ≤ M) :
    ∃ hm : MemLp f 2, ‖hm.toLp f‖ ≤ √(M * A) := by
  have hle : ∀ᵐ y, ‖f y * f y‖ ≤ M * ‖f y‖ := hM.mono fun y hy ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hsq : Integrable fun y ↦ f y * f y :=
    (hf.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hf.aestronglyMeasurable) hle
  have hm : MemLp f 2 :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (by simpa [sq] using hsq)
  refine ⟨hm, (le_abs_self _).trans (Real.abs_le_sqrt ?_)⟩
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul hm.coeFn_toLp]
  calc ∫ x, hm.toLp f x * f x = ∫ x, f x * f x :=
        integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
    _ ≤ ∫ x, M * ‖f x‖ := integral_mono_ae hsq (hf.norm.const_mul M)
        (hle.mono fun y hy ↦ (Real.le_norm_self _).trans hy)
    _ ≤ M * A := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hA hM0

/-- A bounded function on a set of finite measure, extended by zero, is in `L²`. -/
lemma memLp_two_indicator {g : E → ℝ} {s : Set E} (hs : MeasurableSet s) (hμs : volume s < ∞)
    (hg : AEStronglyMeasurable g) {C : ℝ} (hC : ∀ y ∈ s, ‖g y‖ ≤ C) :
    MemLp (s.indicator g) 2 := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).2
    (MemLp.of_bound hg.restrict C (ae_restrict_of_forall_mem hs hC))

/-- Outside the annulus `r ≤ |x - y| ≤ R`, the Biot–Savart integral of `w` at `x` is at most
`M r + A / (2 π R)`. -/
lemma norm_convolution_sub_setIntegral_le {w : E → ℝ} {A M r R : ℝ} (hM0 : 0 ≤ M)
    (hw : Integrable w) (hA : ∫ y, ‖w y‖ ≤ A) (hM : ∀ᵐ y, ‖w y‖ ≤ M) (x : E) (hr : 0 ≤ r)
    (hR : 0 < R) :
    ‖(w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x -
        ∫ y in closedBall x R \ ball x r, w y • o.biotSavartKernel (x - y)‖ ≤
      M * r + A * (2 * π * R)⁻¹ := by
  set s := closedBall x R \ ball x r
  have hs : MeasurableSet s := measurableSet_closedBall.diff measurableSet_ball
  have hi : Integrable fun y ↦ w y • o.biotSavartKernel (x - y) := by
    simpa [ConvolutionExistsAt] using o.convolutionExistsAt_biotSavartKernel hw hM x
  set G : E → ℝ := fun y ↦ M * (ball x r).indicator (fun y ↦ ‖o.biotSavartKernel (x - y)‖) y +
    ‖w y‖ * (2 * π * R)⁻¹
  have hI : Integrable ((ball x r).indicator fun y ↦ ‖o.biotSavartKernel (x - y)‖) :=
    IntegrableOn.integrable_indicator (o.integrableOn_biotSavartKernel_sub_ball x r).norm
      measurableSet_ball
  have hG : Integrable G := (hI.const_mul M).add (hw.norm.mul_const _)
  have hG0 (y : E) : 0 ≤ G y := add_nonneg
    (mul_nonneg hM0 (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)) (by positivity)
  have hpt : ∀ᵐ y ∂volume.restrict sᶜ, ‖w y • o.biotSavartKernel (x - y)‖ ≤ G y := by
    refine (ae_restrict_iff' hs.compl).2 (hM.mono fun y hy hys ↦ ?_)
    rw [norm_smul]
    by_cases hyb : y ∈ ball x r
    · have := mul_le_mul_of_nonneg_right hy (norm_nonneg (o.biotSavartKernel (x - y)))
      simp only [G, indicator_of_mem hyb]
      nlinarith [norm_nonneg (w y), show 0 < 2 * π * R by positivity,
        inv_nonneg.2 (show 0 ≤ 2 * π * R by positivity)]
    · have hyR : R ≤ ‖x - y‖ := by
        rw [← dist_eq_norm']
        by_contra hlt
        exact hys ⟨mem_closedBall.2 (not_le.1 hlt).le, hyb⟩
      have hK : ‖o.biotSavartKernel (x - y)‖ ≤ (2 * π * R)⁻¹ := by
        rw [o.norm_biotSavartKernel]; gcongr
      simp only [G, indicator_of_notMem hyb, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  rw [convolution_def]
  simp only [lsmul_apply]
  rw [← integral_add_compl hs hi, add_sub_cancel_left]
  calc ‖∫ y in sᶜ, w y • o.biotSavartKernel (x - y)‖ ≤ ∫ y in sᶜ, G y :=
        norm_integral_le_of_norm_le hG.integrableOn hpt
    _ ≤ ∫ y, G y := setIntegral_le_integral hG (ae_of_all _ hG0)
    _ = M * r + (∫ y, ‖w y‖) * (2 * π * R)⁻¹ := by
        rw [integral_add (hI.const_mul M) (hw.norm.mul_const _), integral_const_mul,
          integral_indicator measurableSet_ball, o.integral_norm_biotSavartKernel_sub_ball x hr,
          integral_mul_const]
    _ ≤ M * r + A * (2 * π * R)⁻¹ := by gcongr

/-- **Continuity of the velocity in time.** Let `w t` be bounded in `L¹ ∩ L^∞` for `t ∈ S` and
weakly continuous in `L²` on `S`. Then the velocity `w t ⋆ K` is continuous on `S` at every
point. -/
theorem continuousOn_convolution_biotSavartKernel_of_weak {S : Set ℝ} {w : ℝ → E → ℝ} {A M : ℝ}
    (hM0 : 0 ≤ M) (hw : ∀ t ∈ S, Integrable (w t)) (hA : ∀ t ∈ S, ∫ y, ‖w t y‖ ≤ A)
    (hM : ∀ t ∈ S, ∀ᵐ y, ‖w t y‖ ≤ M)
    (hc : ∀ g : E → ℝ, MemLp g 2 → ContinuousOn (fun t ↦ ∫ y, w t y * g y) S) (x : E) :
    ContinuousOn (fun t ↦ (w t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) S := by
  set F : ℕ → ℝ → E := fun n t ↦ ∫ y in closedBall x ((n : ℝ) + 1) \ ball x ((n : ℝ) + 1)⁻¹,
    w t y • o.biotSavartKernel (x - y)
  refine TendstoUniformlyOn.continuousOn (F := F) (p := atTop) ?_ (Frequently.of_forall fun n ↦ ?_)
  · have hlim : Tendsto (fun n : ℕ ↦ (M + |A|) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M + |A|)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_eq_norm]
    refine (o.norm_convolution_sub_setIntegral_le hM0 (hw t ht) (hA t ht) (hM t ht) x
      (by positivity) (by positivity)).trans_lt (lt_of_le_of_lt ?_ hn)
    have h1 : A * (2 * π * ((n : ℝ) + 1))⁻¹ ≤ |A| * ((n : ℝ) + 1)⁻¹ :=
      calc A * (2 * π * ((n : ℝ) + 1))⁻¹ ≤ |A| * (2 * π * ((n : ℝ) + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
        _ ≤ |A| * ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])))
            (abs_nonneg A)
    linarith
  -- Each truncation is continuous: its coordinates are `L²` pairings.
  set s : Set E := closedBall x ((n : ℝ) + 1) \ ball x ((n : ℝ) + 1)⁻¹
  have hs : MeasurableSet s := measurableSet_closedBall.diff measurableSet_ball
  have hμs : volume s < ∞ := (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  have hK (y : E) (hy : y ∈ s) :
      ‖o.biotSavartKernel (x - y)‖ ≤ (2 * π * ((n : ℝ) + 1)⁻¹)⁻¹ := by
    have hy' : ((n : ℝ) + 1)⁻¹ ≤ ‖x - y‖ := by
      rw [← dist_eq_norm']; exact not_lt.1 hy.2
    rw [o.norm_biotSavartKernel]; gcongr
  have hKm : Measurable fun y ↦ o.biotSavartKernel (x - y) :=
    o.measurable_biotSavartKernel.comp (measurable_const.sub measurable_id)
  have hint (t : ℝ) (ht : t ∈ S) :
      Integrable (fun y ↦ w t y • o.biotSavartKernel (x - y)) (volume.restrict s) :=
    ((hw t ht).integrableOn.norm.mul_const _).mono'
      ((hw t ht).aestronglyMeasurable.restrict.smul hKm.aestronglyMeasurable)
      ((ae_restrict_iff' hs).2 (ae_of_all _ fun y hy ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK y hy) (norm_nonneg _)))
  set b := stdOrthonormalBasis ℝ E
  have hcoord (i : Fin (Module.finrank ℝ E)) : ContinuousOn (fun t ↦ ⟪b i, F n t⟫_ℝ) S := by
    have hg := memLp_two_indicator hs hμs
      (g := fun y ↦ ⟪b i, o.biotSavartKernel (x - y)⟫_ℝ)
      ((continuous_const.inner continuous_id).measurable.comp hKm).aestronglyMeasurable fun y hy ↦
        (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hK y hy)
    refine (hc _ hg).congr fun t ht ↦ ?_
    simp only [F]
    rw [← integral_inner (hint t ht), ← integral_indicator hs]
    congr 1; ext y
    by_cases hy : y ∈ s <;> simp [hy, s, inner_smul_right]
  exact (continuousOn_finsetSum _ fun i _ ↦ (hcoord i).smul continuousOn_const).congr
    fun t _ ↦ (b.sum_repr' (F n t)).symm

namespace IsYudovichSolution

/-! ### A weakly continuous representative -/

/-- A function continuous on `[a, b]` and bounded by `C` at almost every time of `(a, b)` is
bounded by `C` on all of `[a, b]`. -/
lemma forall_le_of_ae_le {f : ℝ → ℝ} {C : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), f t ≤ C) : ∀ t ∈ Icc a b, f t ≤ C := fun t ht ↦ by
  have hS : ∀ᵐ s ∂volume.restrict (Ioo a b), s ∈ {s | f s ≤ C} ∩ Icc a b := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with s hs hs' using
      ⟨hs, Ioo_subset_Icc_self hs'⟩
  exact ContinuousWithinAt.closure_le (Icc_subset_closure_of_ae_restrict_Ioo hab hS ht)
    ((hf t ht).mono inter_subset_right) continuousWithinAt_const fun _ hs ↦ hs.1

/-- Functions continuous on `[a, b]` and equal almost everywhere on `(a, b)` agree on `[a, b]`. -/
lemma eqOn_of_ae_eq {f g : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Icc a b) := fun t ht ↦ by
  have h₁ := forall_le_of_ae_le (C := 0) hab (hf.sub hg) (h.mono fun s hs ↦ by simp [hs]) t ht
  have h₂ := forall_le_of_ae_le (C := 0) hab (hg.sub hf) (h.mono fun s hs ↦ by simp [hs]) t ht
  simp only [Pi.sub_apply, sub_nonpos] at h₁ h₂
  exact le_antisymm h₁ h₂

/-- **A weakly continuous representative.** A Yudovich solution on `[a, b)` agrees at almost every
time with a family `ω'` of `L²` functions that is weakly continuous in `L²` on `[a, b]` and starts
at `ω₀` in the sense of distributions. -/
theorem exists_weaklyContinuous (h : o.IsYudovichSolution ω₀ ω a b) (hab : a < b) :
    ∃ ω' : ℝ → E → ℝ, (∀ t, MemLp (ω' t) 2) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ω' t =ᵐ[volume] ω t) ∧
      (∀ g : E → ℝ, MemLp g 2 → ContinuousOn (fun t ↦ ∫ x, ω' t x * g x) (Icc a b)) ∧
      ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
        ∫ x, ω' a x * ζ x = ∫ x, ω₀ x * ζ x := by
  classical
  obtain ⟨A, M, -, hM0, hb⟩ := h.exists_bounds
  have : SecondCountableTopology E := inferInstance
  have : MeasurableSpace.CountablyGenerated E := inferInstance
  have : IsSeparable (volume : Measure E) := inferInstance
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure E)) := Lp.SecondCountableTopology
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure E)) := inferInstance
  set u : ℝ → Lp ℝ 2 (volume : Measure E) := fun t ↦
    if hm : MemLp (ω t) 2 then hm.toLp (ω t) else 0
  have hu : ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ hm : MemLp (ω t) 2,
      u t = hm.toLp (ω t) ∧ ‖u t‖ ≤ √(M * A) := by
    filter_upwards [hb] with t ⟨hi, hA, hM⟩
    obtain ⟨hm, hn⟩ := memLp_two_of_bounds hM0 hi hA hM
    exact ⟨hm, by simp [u, hm], by simpa [u, hm] using hn⟩
  -- Against a smooth compactly supported `ζ` the pairing is `F ζ t = ∫ ω₀ ζ + ∫_a^t k ζ`.
  set F : (E → ℝ) → ℝ → ℝ := fun ζ t ↦ (∫ x, ω₀ x * ζ x) +
    ∫ s in a..t, ∫ x, ω s x * fderiv ℝ ζ x ((ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)
  have hF (ζ : E → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
      ContinuousOn (F ζ) (Icc a b) ∧
        (fun t ↦ ∫ x, ω t x * ζ x) =ᵐ[volume.restrict (Ioo a b)] F ζ := by
    refine ⟨continuousOn_const.add ?_, h.ae_integral_mul_eq hζ hζc⟩
    have hk := h.integrableOn_integral_mul_fderiv (hζ.of_le (by simp)) hζc
    rw [← integrableOn_Icc_iff_integrableOn_Ioo, ← uIcc_of_le hab.le] at hk
    rw [← uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval hk
  have hpair (t : ℝ) (hm : MemLp (ω t) 2) (hut : u t = hm.toLp (ω t)) {d : Lp ℝ 2 volume}
      {ζ : E → ℝ} (hd : (d : E → ℝ) =ᵐ[volume] ζ) : ⟪u t, d⟫_ℝ = ∫ x, ω t x * ζ x := by
    rw [hut, inner_eq_integral_mul hd]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  obtain ⟨w, hwc, hwu, -⟩ := exists_ae_eq_forall_continuousOn_inner hab
    (Lp.dense_hasCompactSupport_contDiff (E := E) (F := ℝ) (μ := volume) (p := 2) (by simp))
    (hu.mono fun t ⟨_, _, hn⟩ ↦ hn) fun d ⟨ζ, hdζ, hζc, hζ⟩ ↦ ⟨F ζ, (hF ζ hζ hζc).1, by
      filter_upwards [hu, (hF ζ hζ hζc).2] with t ⟨hm, hut, _⟩ ht
      rw [hpair t hm hut hdζ, ht]⟩
  refine ⟨fun t ↦ w t, fun t ↦ Lp.memLp _, ?_, fun g hg ↦ ?_, fun ζ hζ hζc ↦ ?_⟩
  · filter_upwards [hwu, hu] with t ht ⟨hm, hut, _⟩
    rw [← ht, hut]; exact hm.coeFn_toLp
  · exact (hwc (hg.toLp g)).congr fun t _ ↦ (inner_eq_integral_mul hg.coeFn_toLp).symm
  · have hmζ : MemLp ζ 2 := hζ.continuous.memLp_of_hasCompactSupport hζc
    have heq := eqOn_of_ae_eq hab (hwc (hmζ.toLp ζ)) (hF ζ hζ hζc).1 (by
      filter_upwards [hwu, hu, (hF ζ hζ hζc).2] with t ht ⟨hm, hut, _⟩ hFt
      rw [← ht, hpair t hm hut hmζ.coeFn_toLp, hFt]) (left_mem_Icc.2 hab.le)
    simpa [F, inner_eq_integral_mul hmζ.coeFn_toLp] using heq

/-- A bound valid at almost every time passes to the weakly continuous representative at every
time of `[a, b]`. -/
lemma abs_integral_mul_le_of_ae {ω' : ℝ → E → ℝ} (hab : a < b)
    (hω' : ∀ᵐ t ∂volume.restrict (Ioo a b), ω' t =ᵐ[volume] ω t)
    (hc : ∀ g : E → ℝ, MemLp g 2 → ContinuousOn (fun t ↦ ∫ x, ω' t x * g x) (Icc a b))
    {g : E → ℝ} (hg : MemLp g 2) {C : ℝ}
    (hC : ∀ᵐ t ∂volume.restrict (Ioo a b), |∫ x, ω t x * g x| ≤ C) {t : ℝ}
    (ht : t ∈ Icc a b) : |∫ x, ω' t x * g x| ≤ C :=
  forall_le_of_ae_le hab (hc g hg).abs (by
    filter_upwards [hω', hC] with s hs hsC
    have : ∫ x, ω' s x * g x = ∫ x, ω s x * g x :=
      integral_congr_ae (hs.mono fun x hx ↦ by simp only [hx])
    rwa [this]) t ht

/-- A function whose integral over every set `s` of finite measure is at most `M vol(s)` in
absolute value is bounded by `M` almost everywhere. -/
lemma ae_norm_le_of_abs_setIntegral_le {f : E → ℝ} {M : ℝ}
    (hfs : ∀ s : Set E, volume s < ∞ → IntegrableOn f s)
    (hset : ∀ s, MeasurableSet s → volume s < ∞ → |∫ x in s, f x| ≤ M * volume.real s) :
    ∀ᵐ y, ‖f y‖ ≤ M := by
  have hle (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∀ᵐ y, σ * f y ≤ M := by
    have hσf (s : Set E) (hμs : volume s < ∞) : IntegrableOn (fun y ↦ M - σ * f y) s :=
      (integrableOn_const hμs.ne).sub ((hfs s hμs).const_mul σ)
    have hpos (s : Set E) (hs : MeasurableSet s) (hμs : volume s < ∞) :
        0 ≤ ∫ y in s, (M - σ * f y) := by
      rw [integral_sub (integrableOn_const hμs.ne) ((hfs s hμs).const_mul σ), setIntegral_const,
        integral_const_mul, smul_eq_mul]
      have := hset s hs hμs
      rcases hσ with rfl | rfl
      · nlinarith [le_abs_self (∫ x in s, f x)]
      · nlinarith [neg_abs_le (∫ x in s, f x)]
    filter_upwards [ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s _ hμs ↦ hσf s hμs) hpos] with y hy
    simpa using hy
  filter_upwards [hle 1 (Or.inl rfl), hle (-1) (Or.inr rfl)] with y h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- A function whose integral of `‖f‖` over every set of finite measure is at most `A` is
integrable, with `∫ ‖f‖ ≤ A`. -/
lemma integrable_of_setIntegral_norm_le {f : E → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hsm : AEStronglyMeasurable f) (hfs : ∀ s : Set E, volume s < ∞ → IntegrableOn f s)
    (hL : ∀ s, MeasurableSet s → volume s < ∞ → ∫ x in s, ‖f x‖ ≤ A) :
    Integrable f ∧ ∫ x, ‖f x‖ ≤ A := by
  have hlin (s : Set E) (hs : MeasurableSet s) (hμs : volume s ≠ ∞) :
      ∫⁻ x in s, ‖f x‖ₑ ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hfs s hμs.lt_top)]
    exact ENNReal.ofReal_le_ofReal (hL s hs hμs.lt_top)
  refine ⟨integrable_of_forall_fin_meas_le _ ENNReal.ofReal_lt_top hsm hlin, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hsm]
  exact ENNReal.toReal_le_of_le_ofReal hA0 (lintegral_le_of_forall_fin_meas_le _ hlin)

/-- **Bounds for the representative.** The weakly continuous representative of a Yudovich solution
is bounded in `L¹ ∩ L^∞` at every time of `[a, b]`. -/
theorem exists_bounds_of_ae_eq (h : o.IsYudovichSolution ω₀ ω a b) (hab : a < b)
    {ω' : ℝ → E → ℝ} (hm : ∀ t, MemLp (ω' t) 2)
    (hω' : ∀ᵐ t ∂volume.restrict (Ioo a b), ω' t =ᵐ[volume] ω t)
    (hc : ∀ g : E → ℝ, MemLp g 2 → ContinuousOn (fun t ↦ ∫ x, ω' t x * g x) (Icc a b)) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ t ∈ Icc a b,
      Integrable (ω' t) ∧ ∫ y, ‖ω' t y‖ ≤ A ∧ ∀ᵐ y, ‖ω' t y‖ ≤ M := by
  obtain ⟨A, M, hA0, hM0, hb⟩ := h.exists_bounds
  refine ⟨A, M, hA0, hM0, fun t ht ↦ ?_⟩
  set f := ω' t
  have hsm : AEStronglyMeasurable f := (hm t).aestronglyMeasurable
  have hfs (s : Set E) (hμs : volume s < ∞) : IntegrableOn f s := by
    have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
    exact ((hm t).restrict s).integrable (by norm_num)
  -- `L^∞`: pair with indicators.
  have hset (s : Set E) (hs : MeasurableSet s) (hμs : volume s < ∞) :
      |∫ x in s, f x| ≤ M * volume.real s := by
    have hind (g : E → ℝ) : ∫ x, g x * s.indicator (fun _ ↦ (1 : ℝ)) x = ∫ x in s, g x := by
      rw [← integral_indicator hs]; congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx]
    have key := abs_integral_mul_le_of_ae hab hω' hc (memLp_two_indicator hs hμs
      (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (C := 1) fun _ _ ↦ by simp)
      (C := M * volume.real s) (by
        filter_upwards [hb] with r ⟨_, _, hr⟩
        rw [hind, ← Real.norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const_ae hμs (ae_restrict_of_ae hr)) ht
    rwa [hind] at key
  -- `L¹`: pair with the sign of `f` on sets of finite measure.
  set P := {y | 0 ≤ hsm.mk f y}
  have hP : MeasurableSet P :=
    measurableSet_le measurable_const hsm.stronglyMeasurable_mk.measurable
  have hL (s : Set E) (hs : MeasurableSet s) (hμs : volume s < ∞) : ∫ x in s, ‖f x‖ ≤ A := by
    set g : E → ℝ := s.indicator fun y ↦ if y ∈ P then 1 else -1
    have hg1 (y : E) : ‖g y‖ ≤ 1 := by
      by_cases hys : y ∈ s
      · simp only [g, indicator_of_mem hys]; split_ifs <;> simp
      · simp [g, hys]
    have hgm : MemLp g 2 := memLp_two_indicator hs hμs
      ((Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable) (C := 1)
      fun y _ ↦ by split_ifs <;> simp
    have key := abs_integral_mul_le_of_ae hab hω' hc hgm (C := A) (by
      filter_upwards [hb] with r ⟨hi, hA, _⟩
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hi.norm (ae_of_all _ fun x ↦ ?_)).trans hA
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg1 x)) ht
    have heq : ∫ x, f x * g x = ∫ x in s, ‖f x‖ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (hsm.ae_eq_mk.mono fun y hy ↦ ?_)
      by_cases hys : y ∈ s
      · simp only [g, indicator_of_mem hys]
        split_ifs with h0
        · rw [mul_one, hy, Real.norm_of_nonneg (h0 : 0 ≤ hsm.mk f y)]
        · rw [hy, Real.norm_of_nonpos (not_le.1 (h0 : ¬ 0 ≤ hsm.mk f y)).le]; ring
      · simp [g, hys]
    rw [heq] at key
    exact (le_abs_self _).trans key
  obtain ⟨hi, hA⟩ := integrable_of_setIntegral_norm_le hA0 hsm hfs hL
  exact ⟨hi, hA, ae_norm_le_of_abs_setIntegral_le hfs hset⟩

/-- The weak form of a Yudovich solution passes to a family equal to it at almost every time that
starts at `ω₀` in the sense of distributions. -/
theorem integral_integral_mul_fderiv_add_integral_mul_eq_zero_of_ae_eq
    (h : o.IsYudovichSolution ω₀ ω a b) {ω' : ℝ → E → ℝ}
    (hω' : ∀ᵐ t ∂volume.restrict (Ioo a b), ω' t =ᵐ[volume] ω t)
    (hinit : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      ∫ x, ω' a x * ζ x = ∫ x, ω₀ x * ζ x)
    {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Iio b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, ω' t x *
        fderiv ℝ ψ (t, x) (1, (ω' t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) +
      ∫ x, ω' a x * ψ (a, x) = 0 := by
  refine Eq.trans ?_ (h.integral_integral_mul_fderiv_add_integral_mul_eq_zero hψ hψc hψs)
  rw [hinit (fun x ↦ ψ (a, x)) (hψ.comp (contDiff_const.prodMk contDiff_id))
    (HasCompactSupport.intro (hψc.image continuous_snd) fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hax ↦ hx ⟨_, hax, rfl⟩)]
  congr 1
  refine integral_congr_ae (hω'.mono fun t ht ↦ ?_)
  simp only [convolution_congr (lsmul ℝ ℝ) ht (EventuallyEq.refl _ o.biotSavartKernel)]
  exact integral_congr_ae (ht.mul (EventuallyEq.refl _ _))

end IsYudovichSolution

end Orientation
