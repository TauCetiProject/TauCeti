/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.Flow.Interval
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Densities transported by a flow solve the transport equation

Let `v : ℝ → E → E` be a time-dependent field on a second-countable real normed space, for
instance a finite-dimensional one, jointly continuous on `[a, b] × E`, and let `φ` be a jointly
continuous flow of `v` on `[a, b]` (`TauCeti.IsFlowOn`). A density `ω₀` carried along the
trajectories, so that the density at time `t` takes the value `ω₀ x` at the point `φ t x`, solves
the transport equation `∂ₜω + v · ∇ω = 0` in the weak sense whenever the time maps `φ t` preserve
the reference measure `μ`. This is the Lagrangian construction of solutions of transport
equations, and of the vorticity equation of the two-dimensional Euler equations, where the
velocity is itself determined by the transported vorticity.

The identity comes in two forms. For every `C¹` test function `ψ : ℝ × E → ℝ` with compact
support and every integrable `ω₀`, differentiating `ψ` along each trajectory and integrating
against `ω₀ μ` gives the *Lagrangian form*
(`TauCeti.IsFlowOn.intervalIntegral_integral_mul_fderiv_comp_eq_sub`)

`∫_a^b ∫ ω₀ x (∂ₜψ + v · ∇ₓψ)(t, φ t x) dμ(x) dt = ∫ ω₀ x ψ (b, φ b x) dμ(x) - ∫ ω₀ ψ (a, ·) dμ`,

which needs no invariance of the measure, only that `μ` is s-finite. If each `φ t` preserves `μ`
and `ω t` satisfies `ω t (φ t x) = ω₀ x` for `μ`-almost every `x`, the change of variables
`y = φ t x` turns it into the *Eulerian form*
(`TauCeti.IsFlowOn.intervalIntegral_integral_mul_fderiv_eq_sub`)

`∫_a^b ∫ ω t y (∂ₜψ + v · ∇ₓψ)(t, y) dμ(y) dt = ∫ ω b ψ (b, ·) dμ - ∫ ω₀ ψ (a, ·) dμ`,

the weak formulation of `∂ₜω + v · ∇ω = 0` with initial value `ω₀`. As in
`TauCeti.IsContinuityEquation`, the space-time derivative of `ψ` applied to the space-time velocity
`(1, v t y)` stands for `∂ₜψ + v · ∇ₓψ`.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2.
* G. Crippa, G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow in
  localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024).
-/

public section

open Function MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]
  {v φ : ℝ → E → E} {a b : ℝ} {ω₀ : E → ℝ} {ψ : ℝ × E → ℝ}

namespace IsFlowOn

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The integrand `∂ₜψ + v · ∇ₓψ` of the transport equation is continuous on `[a, b] × E` and
bounded there, since it vanishes outside the compact support of `ψ`. -/
private lemma continuousOn_fderiv_apply_and_exists_bound
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ)) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ ψ q (1, v q.1 q.2)) (Icc a b ×ˢ univ) ∧
      ∃ B, ∀ q ∈ Icc a b ×ˢ (univ : Set E), ‖fderiv ℝ ψ q (1, v q.1 q.2)‖ ≤ B := by
  have hc : ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ ψ q (1, v q.1 q.2)) (Icc a b ×ˢ univ) :=
    (hψ.continuous_fderiv one_ne_zero).continuousOn.clm_apply (continuousOn_const.prodMk hv)
  refine ⟨hc, ?_⟩
  obtain ⟨B, hB⟩ := (hψc.isCompact.inter_left
    (isClosed_Icc.prod isClosed_univ)).exists_bound_of_continuousOn (hc.mono inter_subset_left)
  refine ⟨max B 0, fun q hq ↦ ?_⟩
  by_cases hqψ : q ∈ tsupport ψ
  · exact (hB q ⟨hq, hqψ⟩).trans (le_max_left _ _)
  · simp [fderiv_of_notMem_tsupport ℝ hqψ]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Along each trajectory, `ψ (b, φ b x) - ψ (a, x)` is the time integral of
`∂ₜψ + v · ∇ₓψ` along the trajectory. -/
private lemma intervalIntegral_fderiv_comp_eq_sub (hφ : IsFlowOn v φ a b) (hab : a ≤ b)
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ)) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (x : E) :
    ∫ t in a..b, fderiv ℝ ψ (t, φ t x) (1, v t (φ t x)) = ψ (b, φ b x) - ψ (a, x) := by
  have hγ : ContinuousOn (fun t ↦ (t, φ t x)) (Icc a b) :=
    continuousOn_id.prodMk (hφ.isIntegralCurveOn x).continuousOn
  have hmaps : MapsTo (fun t ↦ (t, φ t x)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun t ht ↦ ⟨ht, mem_univ _⟩
  -- the chain rule along the trajectory
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun t ↦ ψ (t, φ t x))
      (fderiv ℝ ψ (t, φ t x) (1, v t (φ t x))) (Icc a b) t :=
    ((hψ.differentiable one_ne_zero) (t, φ t x)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t _).prodMk (hφ.isIntegralCurveOn x t ht))
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hψ.continuous.comp_continuousOn hγ)
    (fun t ht ↦ ((hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (((continuousOn_fderiv_apply_and_exists_bound hv hψ hψc).1.comp hγ
      hmaps).intervalIntegrable_of_Icc hab)
  rw [h]
  simp only [comp_apply, hφ.initial]

/-- **Transport along a flow, Lagrangian form.** Let `φ` be a jointly continuous flow on `[a, b]`
of a field `v` that is jointly continuous on `[a, b] × E`, let `ω₀` be integrable and let `ψ` be a
compactly supported `C¹` function on `ℝ × E`. Then

`∫_a^b ∫ ω₀ x (∂ₜψ + v · ∇ₓψ)(t, φ t x) dμ(x) dt = ∫ ω₀ x ψ (b, φ b x) dμ(x) - ∫ ω₀ ψ (a, ·) dμ`,

where `∂ₜψ + v · ∇ₓψ` at `(t, y)` is written `fderiv ℝ ψ (t, y) (1, v t y)`. -/
theorem intervalIntegral_integral_mul_fderiv_comp_eq_sub (hφ : IsFlowOn v φ a b) (hab : a ≤ b)
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hφc : ContinuousOn (uncurry φ) (Icc a b ×ˢ univ)) (hω₀ : Integrable ω₀ μ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ t in a..b, ∫ x, ω₀ x * fderiv ℝ ψ (t, φ t x) (1, v t (φ t x)) ∂μ =
      ∫ x, ω₀ x * ψ (b, φ b x) ∂μ - ∫ x, ω₀ x * ψ (a, x) ∂μ := by
  obtain ⟨hgc, B, hB⟩ := continuousOn_fderiv_apply_and_exists_bound hv hψ hψc
  set G : ℝ → E → ℝ := fun t x ↦ fderiv ℝ ψ (t, φ t x) (1, v t (φ t x))
  have hGc : ContinuousOn (uncurry G) (Icc a b ×ˢ univ) :=
    hgc.comp (continuousOn_fst.prodMk hφc) fun q hq ↦ ⟨hq.1, mem_univ _⟩
  -- the integrand is integrable on `(a, b] × E`
  have hint : Integrable (uncurry fun t x ↦ ω₀ x * G t x)
      ((volume.restrict (Ioc a b)).prod μ) := by
    have hprod : (volume.restrict (Ioc a b)).prod μ =
        (volume.prod μ).restrict (Ioc a b ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine Integrable.mono' ((integrable_const B).mul_prod hω₀.norm) ?_ ?_
    · refine (hω₀.aestronglyMeasurable.comp_snd).mul ?_
      rw [hprod]
      exact (hGc.mono (prod_mono Ioc_subset_Icc_self subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ)
    · rw [hprod]
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq ↦ ?_
      simp only [uncurry_def, norm_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _ ⟨Ioc_subset_Icc_self hq.1, mem_univ _⟩)
        (norm_nonneg _)
  -- `ψ` is bounded, so the boundary terms are integrable
  obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hbdd (f : E → E) (hf : Continuous f) (t : ℝ) :
      Integrable (fun x ↦ ω₀ x * ψ (t, f x)) μ :=
    hω₀.mul_bdd (hψ.continuous.comp (continuous_const.prodMk hf)).aestronglyMeasurable
      (.of_forall fun _ ↦ hC _)
  have hφb : Continuous (φ b) :=
    hφc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨right_mem_Icc.2 hab, mem_univ _⟩
  have h₀ : Integrable (fun x ↦ ω₀ x * ψ (a, x)) μ := hbdd id continuous_id a
  rw [← integral_sub (hbdd _ hφb b) h₀]
  simp_rw [← mul_sub, ← intervalIntegral_fderiv_comp_eq_sub hφ hab hv hψ hψc,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
  exact integral_integral_swap hint

/-- **Transport along a measure-preserving flow, Eulerian form.** Let `φ` be a jointly continuous
flow on `[a, b]` of a field `v` that is jointly continuous on `[a, b] × E`, and let each time map
`φ t` preserve `μ`. Let `ω₀` be integrable, and let `ω t` be carried by the flow:
`ω t (φ t x) = ω₀ x` for `μ`-almost every `x` and every `t ∈ [a, b]`. Then `ω` solves the
transport equation `∂ₜω + v · ∇ω = 0` with initial value `ω₀` in the weak sense: for every
compactly supported `C¹` function `ψ` on `ℝ × E`,

`∫_a^b ∫ ω t y (∂ₜψ + v · ∇ₓψ)(t, y) dμ(y) dt = ∫ ω b ψ (b, ·) dμ - ∫ ω₀ ψ (a, ·) dμ`,

where `∂ₜψ + v · ∇ₓψ` at `(t, y)` is written `fderiv ℝ ψ (t, y) (1, v t y)`. -/
theorem intervalIntegral_integral_mul_fderiv_eq_sub (hφ : IsFlowOn v φ a b) (hab : a ≤ b)
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hφc : ContinuousOn (uncurry φ) (Icc a b ×ˢ univ))
    (hmp : ∀ t ∈ Icc a b, MeasurePreserving (φ t) μ μ) (hω₀ : Integrable ω₀ μ)
    {ω : ℝ → E → ℝ} (hωm : ∀ t ∈ Icc a b, AEStronglyMeasurable (ω t) μ)
    (hω : ∀ t ∈ Icc a b, ω t ∘ φ t =ᵐ[μ] ω₀) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ t in a..b, ∫ y, ω t y * fderiv ℝ ψ (t, y) (1, v t y) ∂μ =
      ∫ y, ω b y * ψ (b, y) ∂μ - ∫ x, ω₀ x * ψ (a, x) ∂μ := by
  -- the change of variables `y = φ t x`
  have hcomp (t : ℝ) (ht : t ∈ Icc a b) {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
      ∫ x, ω₀ x * f (φ t x) ∂μ = ∫ y, ω t y * f y ∂μ := by
    have hφm : AEMeasurable (φ t) μ := (hmp t ht).aemeasurable
    calc ∫ x, ω₀ x * f (φ t x) ∂μ = ∫ x, ω t (φ t x) * f (φ t x) ∂μ :=
          integral_congr_ae ((hω t ht).mono fun x hx ↦ by simp only [← hx, comp_apply])
      _ = ∫ y, ω t y * f y ∂μ := by
          have h := integral_map (f := fun y ↦ ω t y * f y) hφm
            (by rw [(hmp t ht).map_eq]; exact (hωm t ht).mul hf)
          rwa [(hmp t ht).map_eq, eq_comm] at h
  obtain ⟨hgc, -⟩ := continuousOn_fderiv_apply_and_exists_bound hv hψ hψc
  have hgt (t : ℝ) (ht : t ∈ Icc a b) :
      AEStronglyMeasurable (fun y ↦ fderiv ℝ ψ (t, y) (1, v t y)) μ :=
    (hgc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨ht, mem_univ _⟩).aestronglyMeasurable
  rw [← hcomp b (right_mem_Icc.2 hab) (f := fun y ↦ ψ (b, y))
      (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
    ← intervalIntegral_integral_mul_fderiv_comp_eq_sub hφ hab hv hφc hω₀ hψ hψc]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact (hcomp t ht (hgt t ht)).symm

end IsFlowOn

end TauCeti
