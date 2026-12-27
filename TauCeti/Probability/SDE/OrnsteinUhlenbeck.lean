/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.StrongSolution.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.ODE.ScalarLinear.Forcing
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.BrownianMotion.Integral.Ito.Deterministic
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The Ornstein–Uhlenbeck equation

For real numbers `θ` and `σ`, the strong solution of the Ornstein–Uhlenbeck equation
`dX = -θ X dt + σ dW` with initial value `ξ` is

`X t = e^{-θ t} (ξ + σ ∫₀ᵗ e^{θ s} dW s)`.

No sign of `θ` is assumed, and for this formula `ξ` needs no moments. The formula gives the
conditional mean of `X` for integrable `ξ`, and its covariance for square integrable `ξ`. The
theorems are stated for every strong solution, and `X t` is in `Lᵖ` for finite `p` if `ξ` is. The
noise `σ ∫₀ᵗ e^{-θ (t - s)} dW s` is the solution with `ξ = 0`, so its covariance is the case
`Var ξ = 0`.

The solution formula holds for every Itô integral `J` of `e^{θ t}`. The proof writes `J` by parts
along the paths of a continuous modification `B` of `W`. After that, along each path, `X - σ B`
solves a scalar linear equation with a continuous forcing, and the existence and uniqueness theorems
of `TauCeti.ScalarLinear` apply. Itô's formula is not used.

## Main results

* `TauCeti.Probability.IsItoIntegral.isStrongSolution_ornsteinUhlenbeck`: the explicit process is a
  strong solution.
* `TauCeti.Probability.IsFilteredPreBrownianReal.exists_isStrongSolution_ornsteinUhlenbeck`: for a
  driving process with almost surely continuous paths there is such a solution.
* `TauCeti.Probability.IsStrongSolution.ornsteinUhlenbeck_eq`: almost surely, every strong solution
  is given by the formula at all times.
* `TauCeti.Probability.IsStrongSolution.memLp_ornsteinUhlenbeck`: if `ξ` is in `Lᵖ` for a finite
  `p`, then so is `X t`. The case `p = 1` is
  `TauCeti.Probability.IsStrongSolution.integrable_ornsteinUhlenbeck`.
* `TauCeti.Probability.IsStrongSolution.condExp_ornsteinUhlenbeck`:
  for integrable `ξ`, `E[X t | ℱ s] = e^{-θ (t - s)} X s` for `s ≤ t`, and
  `TauCeti.Probability.IsStrongSolution.condExp_zero_ornsteinUhlenbeck`:
  `E[X t | ℱ 0] = e^{-θ t} ξ`.
* `TauCeti.Probability.IsStrongSolution.covariance_ornsteinUhlenbeck`: the covariance of `X s` and
  `X t` for square integrable `ξ`, with the closed form
  `TauCeti.Probability.IsStrongSolution.covariance_ornsteinUhlenbeck_of_ne_zero` for `θ ≠ 0`.
* `TauCeti.Probability.IsStrongSolution.covariance_ornsteinUhlenbeck_of_variance_eq`: if `θ ≠ 0` and
  `Var ξ = σ² / (2 θ)`, the covariance is `σ² / (2 θ) e^{-θ |t - s|}` and depends on `|t - s|` only.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6, for linear stochastic differential equations.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real TauCeti.ScalarLinear
open scoped ENNReal NNReal

namespace TauCeti.Probability

section Pathwise

variable {θ σ c : ℝ} {w j x : ℝ≥0 → ℝ}

/-- Variation of constants along a path. If `j t = ∫₀ᵗ e^{θ u} dw u`, written by parts, then
`e^{-θ t} (c + σ j t) - σ w t` is the solution of a scalar linear equation with a continuous
forcing. -/
private theorem eq_add_integral_iff (hw : Continuous w) (hx : Continuous x)
    (hj : ∀ t : ℝ≥0, j t = exp (θ * t) * w t -
      ∫ u in (0 : ℝ)..t, θ * exp (θ * u) * w u.toNNReal) :
    (∀ t : ℝ≥0, x t = c + (∫ s, -θ * x s ∂timeMeasure t) + σ * w t) ↔
      ∀ t : ℝ≥0, x t = exp (-θ * t) * (c + σ * j t) := by
  set f : ℝ → ℝ := fun u ↦ -θ * σ * w u.toNNReal with hf
  have hfi (t : ℝ) : IntervalIntegrable f volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs (s : ℝ≥0) : exp (-θ * s) * (c + σ * j s) = spectralMode θ 0 c f s + σ * w s := by
    have he : exp (-θ * s) * exp (θ * s) = 1 := by rw [← exp_add]; simp
    have hi : ∫ u in (0 : ℝ)..s, exp (θ * u) * f u =
        -σ * ∫ u in (0 : ℝ)..s, θ * exp (θ * u) * w u.toNNReal := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with u
      simp only [hf]
      ring
    rw [hj, spectralMode_def, hi, mul_zero, exp_zero, one_mul]
    linear_combination σ * w s * he
  simp only [hs]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have hu : Continuous fun r : ℝ ↦ x r.toNNReal - σ * w r.toNNReal := by fun_prop
    have heq (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) t) : x r.toNNReal - σ * w r.toNNReal =
        c + ∫ s in (0 : ℝ)..r, f s - θ * (x s.toNNReal - σ * w s.toNNReal) := by
      lift r to ℝ≥0 using (uIcc_of_le t.coe_nonneg ▸ hr).1
      rw [Real.toNNReal_coe, h r, integral_timeMeasure, add_sub_cancel_right]
      congr 2 with s
      simp only [hf]
      ring
    simpa [sub_eq_iff_eq_add] using
      eqOn_spectralMode_of_eq_add_integral_sub_mul (hfi t) hu.continuousOn heq right_mem_uIcc
  · rw [h t, spectralMode_eq_add_integral_sub_mul (hfi t),
      ← integral_coe_timeMeasure t fun r ↦ f r - θ * spectralMode θ 0 c f r]
    congr 3 with s
    simp only [hf, h s, Real.toNNReal_coe]
    ring

end Pathwise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X J : ℝ≥0 → Ω → ℝ} {θ σ : ℝ} {ξ : Ω → ℝ}

private theorem continuous_exp_mul_coe (θ : ℝ) : Continuous fun t : ℝ≥0 ↦ exp (θ * t) := by
  fun_prop

private theorem brownianIntegrable_exp [IsFiniteMeasure P] (θ : ℝ) :
    BrownianIntegrable ℱ P fun t _ ↦ exp (θ * t) :=
  brownianIntegrable_fst (continuous_exp_mul_coe θ).measurable fun T ↦
    (continuous_exp_mul_coe θ).memLp_timeMeasure 2 T

/-- There is a process `B` with continuous paths such that `σ B` is an Itô integral of `σ` and,
almost surely, `J` is obtained from `B` by parts along the paths. The proof takes a continuous
modification of `W` for `B`. -/
private theorem IsItoIntegral.exists_continuous_of_exp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hJ : IsItoIntegral ℱ P W (fun t _ ↦ exp (θ * t)) J) :
    ∃ B : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (B · ω)) ∧ IsItoIntegral ℱ P W (fun _ _ ↦ σ) (σ • B) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, J t ω = exp (θ * t) * B t ω -
        ∫ u in (0 : ℝ)..t, θ * exp (θ * u) * B u.toNNReal ω := by
  obtain ⟨B, -, hc, hB, hBW⟩ := hW.toIsPreBrownianReal.exists_continuous_modification
  have h (η : ℝ) := hW.isItoIntegral_mul_sub_integral hB hBW (h := fun u ↦ exp (η * u))
    (h' := fun u ↦ η * exp (η * u)) (by fun_prop) (fun x _ ↦ hasDerivAt_exp_mul η x)
    fun T ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : IsItoIntegral ℱ P W (fun _ _ ↦ (1 : ℝ)) B := by simpa using h 0
  exact ⟨B, hc, by simpa [Pi.smul_def] using h1.smul σ, isItoIntegral_unique hW hJ (h θ)⟩

/-- Every filtered pre-Brownian motion has an Itô integral of `e^{θ t}`. -/
private theorem exists_isItoIntegral_exp (hW : IsFilteredPreBrownianReal ℱ W P) :
    ∃ J, IsItoIntegral ℱ P W (fun t _ ↦ exp (θ * t)) J :=
  hW.exists_isItoIntegral_of_memLp (continuous_exp_mul_coe θ).measurable
    ((continuous_exp_mul_coe θ).memLp_timeMeasure 2)

/-- **The explicit solution of the Ornstein–Uhlenbeck equation.** For a progressive Itô integral `J`
of `e^{θ t}` and an `ℱ 0`-measurable `ξ`, the process `e^{-θ t} (ξ + σ J t)` is a strong solution of
`dX = -θ X dt + σ dW` with initial value `ξ`. -/
theorem IsItoIntegral.isStrongSolution_ornsteinUhlenbeck (hW : IsFilteredPreBrownianReal ℱ W P)
    (hJ : IsItoIntegral ℱ P W (fun t _ ↦ exp (θ * t)) J) (hJp : IsStronglyProgressive ℱ J)
    (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ
      fun t ω ↦ exp (-θ * t) * (ξ ω + σ * J t ω) where
  measurable_drift := by fun_prop
  measurable_diffusion := by fun_prop
  isStronglyProgressive :=
    (StronglyAdapted.isStronglyProgressive_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_exp_mul_coe (-θ)).mul
      ((StronglyAdapted.isStronglyProgressive_of_continuous
        (fun _ ↦ hξ.mono (ℱ.mono zero_le)) fun _ ↦ continuous_const).add
        ((isStronglyProgressive_const _ σ).mul hJp))
  ae_continuous := hJ.ae_continuous.mono fun ω hω ↦ by fun_prop
  ae_integrable_drift := hJ.ae_continuous.mono fun ω hω T ↦
    (Continuous.memLp_timeMeasure (p := 1) (by fun_prop) T).integrable le_rfl
  exists_isItoIntegral := by
    obtain ⟨B, hc, hB, hJB⟩ := hJ.exists_continuous_of_exp (σ := σ) hW
    refine ⟨_, _, hB, fun T ↦ .rfl, ?_⟩
    filter_upwards [hJ.ae_continuous, hJB] with ω hω hj
    exact (eq_add_integral_iff (x := fun t ↦ exp (-θ * t) * (ξ ω + σ * J t ω)) (hc ω)
      (by fun_prop) hj).2 fun _ ↦ rfl

/-- For a filtered Brownian motion with almost surely continuous paths, the Ornstein–Uhlenbeck
equation has the strong solution `e^{-θ t} (ξ + σ J t)`, where `J` is an Itô integral of `e^{θ t}`.
No moment of the `ℱ 0`-measurable initial value `ξ` is assumed. -/
theorem IsFilteredPreBrownianReal.exists_isStrongSolution_ornsteinUhlenbeck
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (θ σ : ℝ)
    (hξ : StronglyMeasurable[ℱ 0] ξ) :
    ∃ J, IsItoIntegral ℱ P W (fun t _ ↦ exp (θ * t)) J ∧
      IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ
        fun t ω ↦ exp (-θ * t) * (ξ ω + σ * J t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, hJ, hJp, -⟩ :=
    (brownianIntegrable_exp θ).locallyBrownianIntegrable.exists_isItoIntegral hW hc
  exact ⟨J, hJ, hJ.isStrongSolution_ornsteinUhlenbeck hW hJp hξ⟩

/-- **Variation of constants.** Every strong solution of the Ornstein–Uhlenbeck equation
`dX = -θ X dt + σ dW` with initial value `ξ` is given, almost surely at all times, by
`X t = e^{-θ t} (ξ + σ J t)`, for every Itô integral `J` of `e^{θ t}`. -/
theorem IsStrongSolution.ornsteinUhlenbeck_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X)
    (hJ : IsItoIntegral ℱ P W (fun t _ ↦ exp (θ * t)) J) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = exp (-θ * t) * (ξ ω + σ * J t ω) := by
  obtain ⟨B, hc, hB, hJB⟩ := hJ.exists_continuous_of_exp (σ := σ) hW
  filter_upwards [hX.ae_eq_of_isItoIntegral hW hB fun T ↦ .rfl, hX.ae_continuous, hJB]
    with ω h hx hj
  exact (eq_add_integral_iff (hc ω) hx hj).1 h

/-- The solution formula at one time, as an identity of random variables. -/
private theorem IsStrongSolution.ae_eq_smul_add_smul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X)
    (hJ : IsItoIntegral ℱ P W (fun t _ ↦ exp (θ * t)) J) (t : ℝ≥0) :
    X t =ᵐ[P] exp (-θ * t) • (ξ + σ • J t) := by
  filter_upwards [hX.ornsteinUhlenbeck_eq hW hJ] with ω hω using hω t

/-- **Moments of an Ornstein–Uhlenbeck process.** If the initial value is in `Lᵖ` for a finite `p`,
then so is the solution at every time. -/
theorem IsStrongSolution.memLp_ornsteinUhlenbeck (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hξ : MemLp ξ p P) (t : ℝ≥0) : MemLp (X t) p P := by
  obtain ⟨J, hJ⟩ := exists_isItoIntegral_exp (θ := θ) hW
  have hJp : MemLp (J t) p P :=
    ((hW.toIsPreBrownianReal.hasLaw_wienerIntegral t _).hasGaussianLaw.memLp hp).ae_eq
      (hW.ae_eq_wienerIntegral_of_isItoIntegral (continuous_exp_mul_coe θ).measurable
        ((continuous_exp_mul_coe θ).memLp_timeMeasure 2) hJ t).symm
  exact ((hξ.add (hJp.const_smul σ)).const_smul _).ae_eq (hX.ae_eq_smul_add_smul hW hJ t).symm

/-- If the initial value of the Ornstein–Uhlenbeck equation is integrable, then the solution is
integrable at every time. -/
theorem IsStrongSolution.integrable_ornsteinUhlenbeck (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X) (hξ : Integrable ξ P)
    (t : ℝ≥0) : Integrable (X t) P :=
  memLp_one_iff_integrable.1 <|
    hX.memLp_ornsteinUhlenbeck hW ENNReal.one_ne_top (memLp_one_iff_integrable.2 hξ) t

/-- **The conditional mean of an Ornstein–Uhlenbeck process.** If the initial value is integrable,
then `E[X t | ℱ s] = e^{-θ (t - s)} X s` for `s ≤ t`. -/
theorem IsStrongSolution.condExp_ornsteinUhlenbeck (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X) (hξ : Integrable ξ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[X t | ℱ s] =ᵐ[P] fun ω ↦ exp (-θ * (t - s)) * X s ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, hJ⟩ := exists_isItoIntegral_exp (θ := θ) hW
  have hb : BrownianIntegrable ℱ P fun t _ ↦ exp (θ * t) := brownianIntegrable_exp θ
  have hJi (T : ℝ≥0) : Integrable (J T) P := (hJ.memLp hW hb T).integrable one_le_two
  have hξs : P[ξ | ℱ s] =ᵐ[P] ξ := condExp_of_aestronglyMeasurable' (ℱ.le s)
    ⟨X 0, (hX.stronglyAdapted 0).mono (ℱ.mono zero_le), hX.eval_zero_ae_eq.symm⟩ hξ
  have hXe := hX.ae_eq_smul_add_smul hW hJ
  have he : exp (-θ * t) = exp (-θ * (t - s)) * exp (-θ * s) := by rw [← exp_add]; ring_nf
  filter_upwards [condExp_congr_ae (m := ℱ s) (hXe t), hXe s, hξs,
    condExp_smul (exp (-θ * t)) (ξ + σ • J t) (ℱ s), condExp_smul σ (J t) (ℱ s),
    condExp_add hξ ((hJi t).smul σ) (ℱ s), hJ.condExp_ae_eq hW hb hst]
    with ω h1 h2 h3 h4 h5 h6 h7
  simp only [h1, h2, h3, h4, h5, h6, h7, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [he, mul_assoc]

/-- If the initial value `ξ` is integrable, then `E[X t | ℱ 0] = e^{-θ t} ξ` for a solution `X` of
the Ornstein–Uhlenbeck equation. -/
theorem IsStrongSolution.condExp_zero_ornsteinUhlenbeck (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X) (hξ : Integrable ξ P)
    (t : ℝ≥0) : P[X t | ℱ 0] =ᵐ[P] fun ω ↦ exp (-θ * t) * ξ ω := by
  filter_upwards [hX.condExp_ornsteinUhlenbeck hW hξ (zero_le (a := t)), hX.eval_zero_ae_eq]
    with ω h h0
  rw [h, h0, NNReal.coe_zero, sub_zero]

/-- The covariance of `a (ξ + σ U)` and `b (ξ + σ V)` if `ξ` is uncorrelated with `U` and `V`. -/
private theorem covariance_smul_add_smul_add [IsFiniteMeasure P] {U V : Ω → ℝ} (hξ : MemLp ξ 2 P)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hξU : cov[ξ, U; P] = 0) (hξV : cov[ξ, V; P] = 0)
    (a b : ℝ) :
    cov[a • (ξ + σ • U), b • (ξ + σ • V); P] =
      a * b * (Var[ξ; P] + σ ^ 2 * cov[U, V; P]) := by
  have hσU := hU.const_smul σ
  have hσV := hV.const_smul σ
  have hUξ : cov[U, ξ; P] = 0 := by rw [covariance_comm, hξU]
  simp only [covariance_smul_left, covariance_smul_right, covariance_add_left hξ hσU (hξ.add hσV),
    covariance_add_right hξ hξ hσV, covariance_add_right hσU hξ hσV,
    covariance_self hξ.aemeasurable, hξV, hUξ]
  ring

/-- **The covariance of an Ornstein–Uhlenbeck process** with square integrable initial value `ξ`: it
is `e^{-θ (s + t)} (Var ξ + σ² ∫₀^{s ∧ t} e^{2 θ r} dr)`, for every real `θ`. -/
theorem IsStrongSolution.covariance_ornsteinUhlenbeck (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X) (hξ : MemLp ξ 2 P)
    (s t : ℝ≥0) :
    cov[X s, X t; P] = exp (-θ * (s + t)) *
      (Var[ξ; P] + σ ^ 2 * ∫ r, exp (2 * θ * r) ∂timeMeasure (min s t)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, hJ⟩ := exists_isItoIntegral_exp (θ := θ) hW
  have hJ2 (T : ℝ≥0) : MemLp (J T) 2 P := hJ.memLp hW (brownianIntegrable_exp θ) T
  have h0 (T : ℝ≥0) : cov[ξ, J T; P] = 0 := by
    have hJw := hW.ae_eq_wienerIntegral_of_isItoIntegral (continuous_exp_mul_coe θ).measurable
      ((continuous_exp_mul_coe θ).memLp_timeMeasure 2) hJ T
    refine IndepFun.covariance_eq_zero ?_ hξ (hJ2 T)
    have h := hW.indepFun_wienerIntegral_of_measurable_zero (hX.stronglyAdapted 0).measurable T
    exact ((h _).congr hJw.symm hX.eval_zero_ae_eq).symm
  have he : exp (-θ * (s + t)) = exp (-θ * s) * exp (-θ * t) := by rw [← exp_add]; ring_nf
  have hsq (r : ℝ≥0) : exp (θ * r) * exp (θ * r) = exp (2 * θ * r) := by rw [← exp_add]; ring_nf
  rw [covariance_congr_ae (hX.ae_eq_smul_add_smul hW hJ s) (hX.ae_eq_smul_add_smul hW hJ t),
    covariance_smul_add_smul_add hξ (hJ2 s) (hJ2 t) (h0 s) (h0 t),
    hW.covariance_of_isItoIntegral hJ hJ, he]
  simp only [hsq]

/-- The covariance of an Ornstein–Uhlenbeck process for `θ ≠ 0`, in closed form. -/
theorem IsStrongSolution.covariance_ornsteinUhlenbeck_of_ne_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hθ : θ ≠ 0)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X) (hξ : MemLp ξ 2 P)
    (s t : ℝ≥0) :
    cov[X s, X t; P] = exp (-θ * (s + t)) * Var[ξ; P] +
      σ ^ 2 / (2 * θ) * (exp (-θ * |(t : ℝ) - s|) - exp (-θ * (s + t))) := by
  have hi (T : ℝ≥0) : ∫ r, exp (2 * θ * r) ∂timeMeasure T = (exp (2 * θ * T) - 1) / (2 * θ) := by
    rw [integral_coe_timeMeasure T fun r ↦ exp (2 * θ * r), integral_exp_mul (by simpa using hθ),
      mul_zero, exp_zero]
  have he : exp (-θ * |(t : ℝ) - s|) = exp (-θ * (s + t)) * exp (2 * θ * (min s t : ℝ≥0)) := by
    rw [← exp_add, ← max_sub_min_eq_abs, NNReal.coe_min]
    congr 1
    linear_combination -θ * min_add_max (s : ℝ) t
  rw [hX.covariance_ornsteinUhlenbeck hW hξ, hi, he]
  ring

/-- **The stationary covariance of an Ornstein–Uhlenbeck process.** If the initial value has
variance `σ² / (2 θ)`, then the covariance of `X s` and `X t` is `σ² / (2 θ) e^{-θ |t - s|}`. The
initial value need not be Gaussian. Without square integrability the variance is `0` by convention,
so that `σ = 0`. -/
theorem IsStrongSolution.covariance_ornsteinUhlenbeck_of_variance_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hθ : θ ≠ 0)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X)
    (hv : Var[ξ; P] = σ ^ 2 / (2 * θ)) (s t : ℝ≥0) :
    cov[X s, X t; P] = σ ^ 2 / (2 * θ) * exp (-θ * |(t : ℝ) - s|) := by
  by_cases hξ : MemLp ξ 2 P
  · rw [hX.covariance_ornsteinUhlenbeck_of_ne_zero hW hθ hξ, hv]
    ring
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm : AEStronglyMeasurable ξ P :=
    ((hX.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable.congr hX.eval_zero_ae_eq
  have h0 : Var[ξ; P] = 0 := variance_of_not_memLp hm hξ
  have hσ : σ = 0 := by simpa [hθ] using hv.symm.trans h0
  obtain ⟨J, hJ⟩ := exists_isItoIntegral_exp (θ := θ) hW
  have hXe (T : ℝ≥0) : X T =ᵐ[P] exp (-θ * T) • ξ := by
    filter_upwards [hX.ornsteinUhlenbeck_eq hW hJ] with ω hω
    simp [hω T, hσ]
  rw [covariance_congr_ae (hXe s) (hXe t), covariance_smul_left, covariance_smul_right,
    covariance_self hm.aemeasurable, h0, hσ]
  simp

end TauCeti.Probability
