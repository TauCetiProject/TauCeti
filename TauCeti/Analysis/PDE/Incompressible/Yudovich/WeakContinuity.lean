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
import TauCeti.Analysis.Calculus.FDeriv.Prod.Mul
import TauCeti.Analysis.Distribution.DuBoisReymond.Primitive
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.TimeContinuity
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.WeaklyContinuousRepresentative
import TauCeti.MeasureTheory.Integral.SetIntegralBound
import TauCeti.MeasureTheory.Integral.WeakContinuity
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.Support.Prod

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
point (`Orientation.continuousOn_convolution_biotSavartKernel_of_continuousOn_integral_mul`).
These are the hypotheses of the flow theorem in `BiotSavart/Flow.lean` and of the Lagrangian
uniqueness theorem in `BiotSavart/Lagrangian.lean`.

## Main declarations

* `Orientation.IsYudovichSolution.ae_integral_mul_eq`: the time identity against `ζ`.
* `Orientation.IsYudovichSolution.exists_weaklyContinuous`: the weakly continuous representative.
* `Orientation.IsYudovichSolution.exists_bounds_of_ae_eq`: its bounds at every time.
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
    memLp_one_iff_integrable.1
      ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (h1.trans_lt ENNReal.coe_lt_top))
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

/-- The time integrand `t ↦ ∫ ω t ⟨u t, ∇ζ⟩`, `u t = ω t ⋆ K`, is integrable on `(a, b)` for
every compactly supported `C¹` function `ζ`. -/
lemma integrableOn_integral_mul_fderiv (h : o.IsYudovichSolution ω₀ ω a b) {ζ : E → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    IntegrableOn (fun t ↦ ∫ x, ω t x * fderiv ℝ ζ x
      ((ω t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) (Ioo a b) := by
  obtain ⟨A, M, -, hM0, hb⟩ := h.exists_bounds
  obtain ⟨Dζ, hDζ⟩ :=
    (hζ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hζc.fderiv ℝ)
  have hFc : Continuous fun q : E × E ↦ fderiv ℝ ζ q.1 q.2 :=
    ((hζ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  exact .of_bound measure_Ioo_lt_top (AEStronglyMeasurable.integral_prod_right'
    (h.aestronglyMeasurable.mul (hFc.comp_aestronglyMeasurable
      (measurable_snd.aestronglyMeasurable.prodMk h.aestronglyMeasurable_velocity))))
    _ (hb.mono fun t ht ↦
      o.norm_integral_mul_fderiv_convolution_biotSavartKernel_le hM0 ht.1 ht.2.1 ht.2.2 hDζ)

/-- **The time identity.** For a Yudovich solution and a smooth compactly supported `ζ`, at almost
every time `t ∈ (a, b)`,
`∫ ω t ζ = ∫ ω₀ ζ + ∫_a^t ∫ ω s ⟨u s, ∇ζ⟩ ds`, `u s = ω s ⋆ K`. -/
theorem ae_integral_mul_eq (h : o.IsYudovichSolution ω₀ ω a b)
    {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∫ x, ω t x * ζ x = (∫ x, ω₀ x * ζ x) +
      ∫ s in a..t, ∫ x, ω s x * fderiv ℝ ζ x ((ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨A, M, -, -, hb⟩ := h.exists_bounds
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  obtain ⟨Bζ, hBζ⟩ := hζ1.continuous.bounded_above_of_compact_support hζc
  obtain ⟨Dζ, hDζ⟩ :=
    (hζ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hζc.fderiv ℝ)
  have hBζ0 : 0 ≤ Bζ := (norm_nonneg _).trans (hBζ 0)
  -- The two time integrands are measurable and bounded, hence integrable on `(a, b)`.
  have hgi : IntegrableOn (fun t ↦ ∫ x, ω t x * ζ x) (Ioo a b) :=
    .of_bound measure_Ioo_lt_top (AEStronglyMeasurable.integral_prod_right'
      (h.aestronglyMeasurable.mul hζ.continuous.aestronglyMeasurable.comp_snd))
      (A * Bζ) (hb.mono fun t ht ↦ by
        refine (norm_integral_le_of_norm_le (ht.1.norm.mul_const Bζ)
          (ae_of_all _ fun x ↦ ?_)).trans ?_
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hBζ x) (norm_nonneg _)
        · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right ht.2.1 hBζ0)
  refine ae_eq_const_add_primitive hab hgi (h.integrableOn_integral_mul_fderiv hζ1 hζc)
    fun χ hχ hχc hχb ↦ ?_
  simp only [smul_eq_mul]
  have hχ1 : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hw := h.integral_integral_mul_fderiv_add_integral_mul_eq_zero
    (ψ := fun p : ℝ × E ↦ χ p.1 * ζ p.2) ((hχ.comp contDiff_fst).mul (hζ.comp contDiff_snd))
    (hasCompactSupport_fst_mul_snd hχc hζc)
    ((tsupport_fst_mul_snd_subset χ ζ).trans (prod_mono hχb (subset_univ _)))
  simp only [fderiv_fst_mul_snd_apply (hχ1 _) (hζ1.differentiable one_ne_zero _)] at hw
  have hinner : ∀ᵐ t ∂volume.restrict (Ioo a b), ∫ x, ω t x * (deriv χ t * ζ x + χ t *
      fderiv ℝ ζ x ((ω t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) = deriv χ t * (∫ x, ω t x * ζ x) +
      χ t * ∫ x, ω t x * fderiv ℝ ζ x ((ω t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) := by
    filter_upwards [hb] with t ht
    have hi₁ := ht.1.mul_bdd hζ1.continuous.aestronglyMeasurable (ae_of_all _ hBζ)
    have hi₂ := o.integrable_mul_fderiv_convolution_biotSavartKernel ht.1 ht.2.2 hζ1 hDζ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi₁.const_mul _)
      (hi₂.const_mul _)]
    congr 1; ext x; ring
  rw [integral_congr_ae hinner, show (fun x ↦ ω₀ x * (χ a * ζ x)) = fun x ↦ χ a * (ω₀ x * ζ x)
    by ext; ring, integral_const_mul] at hw
  exact hw

/-! ### A weakly continuous representative -/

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
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure E)) := Lp.SecondCountableTopology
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
    rw [hut, L2.inner_eq_integral_mul hd]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  obtain ⟨w, hwc, hwu, -⟩ := exists_ae_eq_forall_continuousOn_inner hab
    (Lp.dense_hasCompactSupport_contDiff (E := E) (F := ℝ) (μ := volume) (p := 2) (by simp))
    (hu.mono fun t ⟨_, _, hn⟩ ↦ hn) fun d ⟨ζ, hdζ, hζc, hζ⟩ ↦ ⟨F ζ, (hF ζ hζ hζc).1, by
      filter_upwards [hu, (hF ζ hζ hζc).2] with t ⟨hm, hut, _⟩ ht
      rw [hpair t hm hut hdζ, ht]⟩
  refine ⟨fun t ↦ w t, fun t ↦ Lp.memLp _, ?_, fun g hg ↦ ?_, fun ζ hζ hζc ↦ ?_⟩
  · filter_upwards [hwu, hu] with t ht ⟨hm, hut, _⟩
    rw [← ht, hut]; exact hm.coeFn_toLp
  · exact (hwc (hg.toLp g)).congr fun t _ ↦ (L2.inner_eq_integral_mul hg.coeFn_toLp).symm
  · have hmζ : MemLp ζ 2 := hζ.continuous.memLp_of_hasCompactSupport hζc
    have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne
      (by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [hwu, hu, (hF ζ hζ hζc).2] with t ht ⟨hm, hut, _⟩ hFt
        rw [← ht, hpair t hm hut hmζ.coeFn_toLp, hFt])
      (hwc (hmζ.toLp ζ)) (hF ζ hζ hζc).1 (left_mem_Icc.2 hab.le)
    simpa [F, L2.inner_eq_integral_mul hmζ.coeFn_toLp] using heq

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
    have key := abs_integral_mul_le_of_ae hab hω' (hc _ (memLp_two_indicator hs hμs
      (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (C := 1) fun _ _ ↦ by simp))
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
    have key := abs_integral_mul_le_of_ae hab hω' (hc _ hgm) (C := A) (by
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
  exact ⟨integrable_of_setIntegral_norm_le hsm hfs hL,
    integral_norm_le_of_setIntegral_norm_le hsm hfs hL, ae_norm_le_of_abs_setIntegral_le hfs hset⟩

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
