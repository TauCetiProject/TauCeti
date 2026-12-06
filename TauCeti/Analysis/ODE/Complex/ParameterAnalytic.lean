/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Propagator.Holomorphic.FiniteDimensional

/-!
# Analytic dependence on parameters for second-order linear equations

Let `V` be a finite-dimensional complex normed space and `f g : ℂ × V → ℂ` holomorphic. For each
parameter `p ∈ V` let `W p` be an entire solution of `w'' + f(z, p) w' + g(z, p) w = 0` whose
Cauchy data `(W p z₀, (W p)' z₀)` at a fixed point `z₀` do not depend on `p`. Then
`(z, p) ↦ (W p z, (W p)' z)` is analytic on `ℂ × V`
(`TauCeti.analyticOnNhd_prodMk_deriv_of_deriv_deriv_add_mul_deriv_add_mul_eq_zero`).

For instance, the basic solutions of Mathieu's equation `w'' + (a - 2q cos 2z) w = 0` are entire
functions of `(z, a, q)`.

## Implementation notes

For `x = (z, p)`, the path `r ↦ (w(ζ), w'(ζ))` with `ζ = z₀ + r (z - z₀)` solves on `r ∈ [0, 1]`
the first-order linear system `v' = (z - z₀) (v₂, -(f(ζ, p) v₂ + g(ζ, p) v₁))`, whose coefficient
is holomorphic in `x`. So `(w(z), w'(z))` is the image of the fixed Cauchy data under the
propagator of that system from `0` to `1`, which is analytic in `x` by
`TauCeti.analyticOnNhd_propagator_of_finiteDimensional`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {V : Type*} {f g : ℂ × V → ℂ} {z₀ : ℂ}

/-- The coefficient of the first-order system satisfied by `r ↦ (w(ζ), w'(ζ))`,
`ζ = z₀ + r (x.1 - z₀)`, for a solution `w` of `w'' + f(·, x.2) w' + g(·, x.2) w = 0`. -/
private noncomputable def segmentCoeff (f g : ℂ × V → ℂ) (z₀ : ℂ) (x : ℂ × V) (r : ℝ) :
    (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (x.1 - z₀) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0 -
    f (z₀ + r * (x.1 - z₀), x.2) • (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ) -
    g (z₀ + r * (x.1 - z₀), x.2) • (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ))

private lemma segmentCoeff_apply (x : ℂ × V) (r : ℝ) (v : ℂ × ℂ) :
    segmentCoeff f g z₀ x r v = ((x.1 - z₀) * v.2, -((x.1 - z₀) *
      (f (z₀ + r * (x.1 - z₀), x.2) * v.2 + g (z₀ + r * (x.1 - z₀), x.2) * v.1))) := by
  simp [segmentCoeff]
  ring

private lemma continuous_segmentCoeff [TopologicalSpace V] (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y : (ℂ × V) × ℝ ↦ segmentCoeff f g z₀ y.1 y.2 := by
  unfold segmentCoeff
  fun_prop

/-- `(w(z), w'(z))` is the propagator of `segmentCoeff f g z₀ (z, p)` from `0` to `1` applied to
`(w(z₀), w'(z₀))`. -/
private lemma eq_propagator_segmentCoeff [TopologicalSpace V] (hf : Continuous f)
    (hg : Continuous g) {p : V} {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv (deriv w) z + f (z, p) * deriv w z + g (z, p) * w z = 0) (z : ℂ) :
    (w z, deriv w z) = propagator (segmentCoeff f g z₀ (z, p)) 1 0 (w z₀, deriv w z₀) := by
  set P := segmentCoeff f g z₀ (z, p)
  set x : ℝ → ℂ × ℂ := fun r ↦ (w (z₀ + r * (z - z₀)), deriv w (z₀ + r * (z - z₀)))
  have hPc : Continuous P :=
    (continuous_segmentCoeff hf hg).comp (Continuous.prodMk_right (Y := ℝ) (z, p))
  have hxc : Continuous x :=
    (hw.continuous.prodMk hw.deriv.continuous).comp (by fun_prop)
  have hx : ∀ r : ℝ, HasDerivAt x (P r (x r)) r := fun r ↦ by
    have hmul : HasDerivAt (fun ζ : ℂ ↦ z₀ + ζ * (z - z₀)) (z - z₀) r := by
      simpa using ((hasDerivAt_id (r : ℂ)).mul_const (z - z₀)).const_add z₀
    refine (((hw _).hasDerivAt.comp _ hmul).comp_ofReal.prodMk
      ((hw.deriv _).hasDerivAt.comp _ hmul).comp_ofReal).congr_deriv ?_
    simp only [P, x, segmentCoeff_apply]
    ext
    · simp [mul_comm]
    · simp only
      linear_combination (z - z₀) * hode (z₀ + r * (z - z₀))
  have h := eq_propagator_apply (a := 0) (b := 1) (s := 0) (t := 1)
    (hPc.continuousOn.integrableOn_Icc) (by simp) (by simp) hxc.continuousOn fun r _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hx t)
        ((hPc.clm_apply hxc).intervalIntegrable 0 r)]
      abel
  simpa [x] using h

/-- **Analytic dependence on parameters.** Let `V` be a finite-dimensional complex normed space,
`f g : ℂ × V → ℂ` holomorphic, and for each `p ∈ V` let `W p` be an entire solution of
`w'' + f(z, p) w' + g(z, p) w = 0` with Cauchy data `W p z₀ = w₀`, `(W p)' z₀ = w₁` independent
of `p`. Then `(z, p) ↦ (W p z, (W p)' z)` is analytic on `ℂ × V`. -/
theorem analyticOnNhd_prodMk_deriv_of_deriv_deriv_add_mul_deriv_add_mul_eq_zero
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {W : V → ℂ → ℂ} (hW : ∀ p, Differentiable ℂ (W p))
    (hode : ∀ p z, deriv (deriv (W p)) z + f (z, p) * deriv (W p) z + g (z, p) * W p z = 0)
    {w₀ w₁ : ℂ} (h₀ : ∀ p, W p z₀ = w₀) (h₁ : ∀ p, deriv (W p) z₀ = w₁) :
    AnalyticOnNhd ℂ (fun x : ℂ × V ↦ (W x.2 x.1, deriv (W x.2) x.1)) univ := by
  have hPc := continuous_segmentCoeff (z₀ := z₀) hf.continuous hg.continuous
  have hint (x : ℂ × V) : IntegrableOn (segmentCoeff f g z₀ x) (Icc 0 1) :=
    (hPc.comp (Continuous.prodMk_right (Y := ℝ) x)).continuousOn.integrableOn_Icc
  have heq : (fun x : ℂ × V ↦ (W x.2 x.1, deriv (W x.2) x.1)) =
      fun x ↦ propagator (segmentCoeff f g z₀ x) 1 0 (w₀, w₁) := funext fun x ↦ by
    rw [eq_propagator_segmentCoeff (z₀ := z₀) hf.continuous hg.continuous (hW x.2) (hode x.2),
      h₀, h₁]
  rw [heq]
  refine fun x _ ↦ ((ContinuousLinearMap.apply ℂ (ℂ × ℂ) (w₀, w₁)).analyticAt _).comp
    (analyticOnNhd_propagator_of_finiteDimensional isOpen_univ (fun x _ ↦ hint x)
      (ae_of_all _ fun r _ ↦ ?_) (fun K _ hK ↦ ?_) (a := 0) (b := 1) (s := 0) (t := 1)
      (by simp) (by simp) x (mem_univ x))
  · unfold segmentCoeff
    exact Differentiable.differentiableOn (by fun_prop)
  · obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hPc.continuousOn
    exact ⟨fun _ ↦ C, integrableOn_const (by simp), ae_of_all _ fun r hr x hx ↦
      hC (x, r) ⟨hx, hr⟩⟩

end TauCeti
