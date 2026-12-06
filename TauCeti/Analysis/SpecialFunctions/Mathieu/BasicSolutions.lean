/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Basic
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Series
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Propagator.Holomorphic.FiniteDimensional
import TauCeti.Analysis.ODE.Wronskian

/-!
# The basic solutions of Mathieu's equation

Mathieu's equation `w'' + (a - 2q cos 2z) w = 0` (DLMF 28.2.1) has entire coefficients, so every
initial-value problem has a unique entire solution. The **basic solutions** `w_I(z; a, q)` and
`w_II(z; a, q)` are those with `w_I(0) = 1`, `w_I'(0) = 0` and `w_II(0) = 0`, `w_II'(0) = 1`
(DLMF 28.2.5). Every solution is a combination of them, and the Floquet theory, the characteristic
values and the Mathieu functions are all built from them.

## Main definitions

* `TauCeti.mathieuWI a q`, `TauCeti.mathieuWII a q`: the basic solutions `w_I(·; a, q)`,
  `w_II(·; a, q)`.

## Main results

* `TauCeti.existsUnique_isMathieuSolution`: for all `z₀, w₀, w₁ ∈ ℂ` there is a unique entire
  solution with `w(z₀) = w₀`, `w'(z₀) = w₁`.
* `TauCeti.IsMathieuSolution.eq_add`: every solution is `w(0) w_I + w'(0) w_II`.
* `TauCeti.mathieuWI_neg`, `TauCeti.mathieuWII_neg`: `w_I` is even and `w_II` is odd.
* `TauCeti.mathieuWI_mul_deriv_mathieuWII_sub`: their Wronskian is `1` (DLMF 28.2.6).
* `TauCeti.IsMathieuSolution.hasFPowerSeriesOnBall`: every solution is the sum on all of `ℂ` of
  its Taylor series at any point `z₀`, whose coefficients are the formal solution
  `TauCeti.mathieuTaylorCoeff` of the recurrence; in particular `w_I`, `w_II` are the sums of the
  series with coefficients `mathieuTaylorCoeff a q 0 1 0`, `mathieuTaylorCoeff a q 0 0 1`.
* `TauCeti.analyticOnNhd_mathieuWI`, `TauCeti.analyticOnNhd_mathieuWII`, and the same for their
  `z`-derivatives: `w_I`, `w_II`, `w_I'`, `w_II'` are entire functions of `(z, a, q) ∈ ℂ³`.
* `TauCeti.exists_analyticOnNhd_isMathieuSolution`: the solution with any fixed Cauchy data at
  any fixed point `z₀` is an entire function of `(z, a, q)`.

## Implementation notes

The basic solutions are chosen by the existence and uniqueness theorem for linear equations with
entire coefficients, `TauCeti.existsUnique_differentiable_deriv_deriv_add_mul_deriv_add_mul_eq`.
For joint analyticity, `t ↦ (w(tz), w'(tz))` solves on `t ∈ [0, 1]` the linear system
`v' = z (v₂, -(a - 2q cos 2tz) v₁)`, whose coefficients are entire in `(z, a, q)`; so
`(w(z), w'(z))` is the value at `t = 1` of a propagator depending analytically on the three
parameters (`TauCeti.analyticOnNhd_propagator_of_finiteDimensional`).

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §19.1, p. 406.
* *NIST Digital Library of Mathematical Functions*, equations 28.2.1, 28.2.4–28.2.6.
-/

public section

open Complex Filter Topology Set MeasureTheory

namespace TauCeti

variable {a q : ℂ} {u w : ℂ → ℂ}

section Existence

/-- **Existence and uniqueness for Mathieu's equation.** For all `a, q, z₀, w₀, w₁ ∈ ℂ` there is a
unique entire solution `w` of `w'' + (a - 2q cos 2z) w = 0` with `w(z₀) = w₀` and
`w'(z₀) = w₁`. -/
theorem existsUnique_isMathieuSolution (a q z₀ w₀ w₁ : ℂ) :
    ∃! w, IsMathieuSolution a q w ∧ w z₀ = w₀ ∧ deriv w z₀ = w₁ := by
  obtain ⟨w, ⟨hw, hode, h₀, h₁⟩, huniq⟩ :=
    existsUnique_differentiable_deriv_deriv_add_mul_deriv_add_mul_eq (f := 0)
      (g := fun z ↦ a - 2 * q * Complex.cos (2 * z)) (h := 0) (differentiable_const 0)
      (by fun_prop) (differentiable_const 0) z₀ w₀ w₁
  refine ⟨w, ⟨.mk hw fun z ↦ by simpa using hode z, h₀, h₁⟩, fun u ⟨hu, hu₀, hu₁⟩ ↦
    huniq u ⟨hu.differentiable, fun z ↦ by simpa using hu.deriv_deriv_add z, hu₀, hu₁⟩⟩

/-- Two solutions of Mathieu's equation with the same Cauchy data at one point are equal. -/
theorem IsMathieuSolution.eq_of_eq_of_deriv_eq {z₀ : ℂ} (hu : IsMathieuSolution a q u)
    (hw : IsMathieuSolution a q w) (h₀ : u z₀ = w z₀) (h₁ : deriv u z₀ = deriv w z₀) : u = w :=
  (existsUnique_isMathieuSolution a q z₀ (w z₀) (deriv w z₀)).unique ⟨hu, h₀, h₁⟩ ⟨hw, rfl, rfl⟩

end Existence

section BasicSolutions

/-- The basic solution `w_I(z; a, q)` of Mathieu's equation: the entire solution with
`w(0) = 1`, `w'(0) = 0` (DLMF 28.2.5). -/
noncomputable def mathieuWI (a q : ℂ) : ℂ → ℂ :=
  (existsUnique_isMathieuSolution a q 0 1 0).exists.choose

/-- The basic solution `w_II(z; a, q)` of Mathieu's equation: the entire solution with
`w(0) = 0`, `w'(0) = 1` (DLMF 28.2.5). -/
noncomputable def mathieuWII (a q : ℂ) : ℂ → ℂ :=
  (existsUnique_isMathieuSolution a q 0 0 1).exists.choose

/-- `w_I` solves Mathieu's equation. -/
theorem isMathieuSolution_mathieuWI (a q : ℂ) : IsMathieuSolution a q (mathieuWI a q) :=
  (existsUnique_isMathieuSolution a q 0 1 0).exists.choose_spec.1

/-- `w_II` solves Mathieu's equation. -/
theorem isMathieuSolution_mathieuWII (a q : ℂ) : IsMathieuSolution a q (mathieuWII a q) :=
  (existsUnique_isMathieuSolution a q 0 0 1).exists.choose_spec.1

/-- `w_I(0) = 1`. -/
@[simp]
theorem mathieuWI_zero (a q : ℂ) : mathieuWI a q 0 = 1 :=
  (existsUnique_isMathieuSolution a q 0 1 0).exists.choose_spec.2.1

/-- `w_I'(0) = 0`. -/
@[simp]
theorem deriv_mathieuWI_zero (a q : ℂ) : deriv (mathieuWI a q) 0 = 0 :=
  (existsUnique_isMathieuSolution a q 0 1 0).exists.choose_spec.2.2

/-- `w_II(0) = 0`. -/
@[simp]
theorem mathieuWII_zero (a q : ℂ) : mathieuWII a q 0 = 0 :=
  (existsUnique_isMathieuSolution a q 0 0 1).exists.choose_spec.2.1

/-- `w_II'(0) = 1`. -/
@[simp]
theorem deriv_mathieuWII_zero (a q : ℂ) : deriv (mathieuWII a q) 0 = 1 :=
  (existsUnique_isMathieuSolution a q 0 0 1).exists.choose_spec.2.2

/-- Uniqueness characterization of `w_I`: a solution with `w(0) = 1`, `w'(0) = 0` is `w_I`. -/
theorem eq_mathieuWI (hw : IsMathieuSolution a q w) (h₀ : w 0 = 1) (h₁ : deriv w 0 = 0) :
    w = mathieuWI a q :=
  hw.eq_of_eq_of_deriv_eq (z₀ := 0) (isMathieuSolution_mathieuWI a q) (by simp [h₀])
    (by simp [h₁])

/-- Uniqueness characterization of `w_II`: a solution with `w(0) = 0`, `w'(0) = 1` is `w_II`. -/
theorem eq_mathieuWII (hw : IsMathieuSolution a q w) (h₀ : w 0 = 0) (h₁ : deriv w 0 = 1) :
    w = mathieuWII a q :=
  hw.eq_of_eq_of_deriv_eq (z₀ := 0) (isMathieuSolution_mathieuWII a q) (by simp [h₀])
    (by simp [h₁])

/-- **Basis expansion.** Every solution of Mathieu's equation is `w(0) w_I + w'(0) w_II`. -/
theorem IsMathieuSolution.eq_add (hw : IsMathieuSolution a q w) (z : ℂ) :
    w z = w 0 * mathieuWI a q z + deriv w 0 * mathieuWII a q z := by
  have hI := isMathieuSolution_mathieuWI a q
  have hII := isMathieuSolution_mathieuWII a q
  have hd : deriv (w 0 • mathieuWI a q + deriv w 0 • mathieuWII a q) 0 = deriv w 0 := by
    rw [deriv_add ((hI.smul _).differentiable 0) ((hII.smul _).differentiable 0),
      deriv_const_smul _ (hI.differentiable 0), deriv_const_smul _ (hII.differentiable 0)]
    simp
  exact congrFun (hw.eq_of_eq_of_deriv_eq ((hI.smul (w 0)).add (hII.smul (deriv w 0)))
    (by simp) hd.symm) z

/-- The derivative of a solution in terms of the basic solutions:
`w'(z) = w(0) w_I'(z) + w'(0) w_II'(z)`. -/
theorem IsMathieuSolution.deriv_eq_add (hw : IsMathieuSolution a q w) (z : ℂ) :
    deriv w z = w 0 * deriv (mathieuWI a q) z + deriv w 0 * deriv (mathieuWII a q) z := by
  conv_lhs => rw [funext hw.eq_add]
  exact ((((isMathieuSolution_mathieuWI a q).differentiable z).hasDerivAt.const_mul (w 0)).add
    (((isMathieuSolution_mathieuWII a q).differentiable z).hasDerivAt.const_mul
      (deriv w 0))).deriv

/-- `w_I` is even: `w_I(-z) = w_I(z)`. -/
theorem mathieuWI_neg (a q z : ℂ) : mathieuWI a q (-z) = mathieuWI a q z := by
  have h₁ : deriv (fun t ↦ mathieuWI a q (-t)) 0 = 0 := by
    rw [deriv_comp_neg, neg_zero, deriv_mathieuWI_zero, neg_zero]
  exact congrFun (eq_mathieuWI (isMathieuSolution_mathieuWI a q).comp_neg (by simp) h₁) z

/-- `w_II` is odd: `w_II(-z) = -w_II(z)`. -/
theorem mathieuWII_neg (a q z : ℂ) : mathieuWII a q (-z) = -mathieuWII a q z := by
  have hs := (isMathieuSolution_mathieuWII a q).comp_neg.smul (-1)
  have h₁ : deriv ((-1 : ℂ) • fun t ↦ mathieuWII a q (-t)) 0 = 1 := by
    rw [deriv_const_smul _ ((isMathieuSolution_mathieuWII a q).comp_neg.differentiable 0),
      deriv_comp_neg, neg_zero, deriv_mathieuWII_zero]
    simp
  have h := congrFun (eq_mathieuWII hs (by simp) h₁) z
  simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul] at h
  exact neg_eq_iff_eq_neg.mp h

/-- `w_I'` is odd: `w_I'(-z) = -w_I'(z)`. -/
theorem deriv_mathieuWI_neg (a q z : ℂ) :
    deriv (mathieuWI a q) (-z) = -deriv (mathieuWI a q) z := by
  have h := congrArg (deriv · z) (funext (mathieuWI_neg a q))
  simp only [deriv_comp_neg] at h
  exact neg_eq_iff_eq_neg.mp h

/-- `w_II'` is even: `w_II'(-z) = w_II'(z)`. -/
theorem deriv_mathieuWII_neg (a q z : ℂ) :
    deriv (mathieuWII a q) (-z) = deriv (mathieuWII a q) z := by
  have h := congrArg (deriv · z) (funext (mathieuWII_neg a q))
  simpa only [deriv_comp_neg, deriv.fun_neg, neg_inj] using h

/-- **Unit Wronskian of the basic solutions** (DLMF 28.2.6): `w_I w_II' - w_I' w_II = 1`. -/
theorem mathieuWI_mul_deriv_mathieuWII_sub (a q z : ℂ) :
    mathieuWI a q z * deriv (mathieuWII a q) z - deriv (mathieuWI a q) z * mathieuWII a q z =
      1 := by
  have hI := isMathieuSolution_mathieuWI a q
  have hII := isMathieuSolution_mathieuWII a q
  have h := wronskian_eq_of_hasDerivAt (q := fun t ↦ -(a - 2 * q * Complex.cos (2 * t)))
    isOpen_univ isPreconnected_univ (fun t _ ↦ (hII.differentiable t).hasDerivAt)
    (fun t _ ↦ hII.hasDerivAt_deriv t) (fun t _ ↦ (hI.differentiable t).hasDerivAt)
    (fun t _ ↦ hI.hasDerivAt_deriv t) (mem_univ z) (mem_univ 0)
  simp only [mathieuWI_zero, deriv_mathieuWII_zero, mathieuWII_zero, deriv_mathieuWI_zero] at h
  linear_combination h

end BasicSolutions

section TaylorSeries

/-- **The Taylor series of a solution.** A solution `w` of Mathieu's equation is the sum on all of
`ℂ` of its Taylor series at any point `z₀`, and the coefficients of that series are the formal
solution `TauCeti.mathieuTaylorCoeff a q z₀ (w z₀) (w' z₀)` of the coefficient recurrence. -/
theorem IsMathieuSolution.hasFPowerSeriesOnBall (hw : IsMathieuSolution a q w) (z₀ : ℂ) :
    HasFPowerSeriesOnBall w (FormalMultilinearSeries.ofScalars ℂ
      (mathieuTaylorCoeff a q z₀ (w z₀) (deriv w z₀))) z₀ ⊤ := by
  set g : ℂ → ℂ := fun z ↦ a - 2 * q * Complex.cos (2 * z)
  have hg : Differentiable ℂ g := by fun_prop
  -- The coefficients of `g` at `z₀` are those of the Taylor series in `mathieuTaylorCoeff`.
  have hgs := hg.differentiableOn.hasFPowerSeriesOnBall_ofScalars_eball (z₀ := z₀) (r := ⊤)
    ENNReal.coe_lt_top
  have htaylor : taylorSeries g z₀ = PowerSeries.C a -
      PowerSeries.C (2 * q) * taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀ := by
    have hcos : AnalyticAt ℂ (fun z : ℂ ↦ Complex.cos (2 * z)) z₀ := by fun_prop
    have hg_eq : g = (fun _ ↦ a) - (fun _ ↦ 2 * q) * fun z : ℂ ↦ Complex.cos (2 * z) := by
      ext; simp [g]
    rw [hg_eq, taylorSeries_sub analyticAt_const (analyticAt_const.mul hcos),
      taylorSeries_mul analyticAt_const hcos, taylorSeries_const, taylorSeries_const]
  have hcoeff : (fun k ↦ PowerSeries.coeff k (PowerSeries.C a - PowerSeries.C (2 * q) *
      taylorSeries (fun z : ℂ ↦ Complex.cos (2 * z)) z₀)) =
      fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k g z₀ := by
    funext k
    rw [← htaylor, hgs.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars]
  have hf : HasFPowerSeriesAt (0 : ℂ → ℂ)
      (FormalMultilinearSeries.ofScalars ℂ (0 : ℕ → ℂ)) z₀ := by
    rw [FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero]
    simpa [Pi.zero_def] using hasFPowerSeriesAt_const (𝕜 := ℂ) (E := ℂ) (c := (0 : ℂ)) (e := z₀)
  rw [mathieuTaylorCoeff_def, hcoeff]
  refine hasFPowerSeriesOnBall_ofScalars_ordinaryPointCoeff ENNReal.coe_lt_top hf
    hgs.hasFPowerSeriesAt hw.differentiable.differentiableOn (Eventually.of_forall fun z ↦ ?_)
  simpa using hw.deriv_deriv_add z

/-- `w_I` is the sum on all of `ℂ` of the series `∑ c_n zⁿ` with coefficients
`c = mathieuTaylorCoeff a q 0 1 0`. -/
theorem hasFPowerSeriesOnBall_mathieuWI (a q : ℂ) :
    HasFPowerSeriesOnBall (mathieuWI a q)
      (FormalMultilinearSeries.ofScalars ℂ (mathieuTaylorCoeff a q 0 1 0)) 0 ⊤ := by
  simpa using (isMathieuSolution_mathieuWI a q).hasFPowerSeriesOnBall 0

/-- `w_II` is the sum on all of `ℂ` of the series `∑ c_n zⁿ` with coefficients
`c = mathieuTaylorCoeff a q 0 0 1`. -/
theorem hasFPowerSeriesOnBall_mathieuWII (a q : ℂ) :
    HasFPowerSeriesOnBall (mathieuWII a q)
      (FormalMultilinearSeries.ofScalars ℂ (mathieuTaylorCoeff a q 0 0 1)) 0 ⊤ := by
  simpa using (isMathieuSolution_mathieuWII a q).hasFPowerSeriesOnBall 0

end TaylorSeries

section Analytic

/-- The coefficient of the first-order system satisfied by `t ↦ (w(tz), w'(tz))` on `[0, 1]`,
for a solution `w` of Mathieu's equation with parameters `p = (z, a, q)`. -/
private noncomputable def mathieuSegmentCoeff (p : ℂ × ℂ × ℂ) (r : ℝ) :
    (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  p.1 • ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0 -
    (p.2.1 - 2 * p.2.2 * Complex.cos (2 * (r * p.1))) •
      (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ))

private lemma mathieuSegmentCoeff_apply (p : ℂ × ℂ × ℂ) (r : ℝ) (v : ℂ × ℂ) :
    mathieuSegmentCoeff p r v =
      (p.1 * v.2, -(p.1 * (p.2.1 - 2 * p.2.2 * Complex.cos (2 * (r * p.1))) * v.1)) := by
  simp [mathieuSegmentCoeff]
  ring

private lemma continuous_mathieuSegmentCoeff :
    Continuous fun x : (ℂ × ℂ × ℂ) × ℝ ↦ mathieuSegmentCoeff x.1 x.2 := by
  unfold mathieuSegmentCoeff
  fun_prop

/-- `(w(z), w'(z))` is the propagator of `mathieuSegmentCoeff (z, a, q)` from `0` to `1` applied
to `(w(0), w'(0))`. -/
private lemma eq_propagator_mathieuSegmentCoeff (hw : IsMathieuSolution a q w) (z : ℂ) :
    (w z, deriv w z) = propagator (mathieuSegmentCoeff (z, a, q)) 1 0 (w 0, deriv w 0) := by
  set P := mathieuSegmentCoeff (z, a, q)
  set x : ℝ → ℂ × ℂ := fun r ↦ (w (r * z), deriv w (r * z))
  have hPc : Continuous P :=
    continuous_mathieuSegmentCoeff.comp (Continuous.prodMk_right (Y := ℝ) (z, a, q))
  have hxc : Continuous x :=
    (hw.differentiable.continuous.prodMk hw.differentiable.deriv.continuous).comp (by fun_prop)
  have hx : ∀ r : ℝ, HasDerivAt x (P r (x r)) r := fun r ↦ by
    have hmul : HasDerivAt (fun ζ : ℂ ↦ ζ * z) z r := by
      simpa using (hasDerivAt_id (r : ℂ)).mul_const z
    refine (((hw.differentiable _).hasDerivAt.comp _ hmul).comp_ofReal.prodMk
      ((hw.hasDerivAt_deriv _).comp _ hmul).comp_ofReal).congr_deriv ?_
    simp only [P, x, mathieuSegmentCoeff_apply]
    ext <;> simp <;> ring
  have h := eq_propagator_apply (a := 0) (b := 1) (s := 0) (t := 1)
    (hPc.continuousOn.integrableOn_Icc) (by simp) (by simp) hxc.continuousOn fun r _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hx t)
        ((hPc.clm_apply hxc).intervalIntegrable 0 r)]
      abel
  simpa [x] using h

private lemma analyticOnNhd_propagator_mathieuSegmentCoeff (c : ℂ × ℂ) :
    AnalyticOnNhd ℂ (fun p ↦ propagator (mathieuSegmentCoeff p) 1 0 c) univ := by
  have hint (p : ℂ × ℂ × ℂ) : IntegrableOn (mathieuSegmentCoeff p) (Icc 0 1) :=
    (continuous_mathieuSegmentCoeff.comp
      (Continuous.prodMk_right (Y := ℝ) p)).continuousOn.integrableOn_Icc
  refine fun p _ ↦ ((ContinuousLinearMap.apply ℂ (ℂ × ℂ) c).analyticAt _).comp
    (analyticOnNhd_propagator_of_finiteDimensional isOpen_univ (fun p _ ↦ hint p)
      (ae_of_all _ fun r _ ↦ ?_) (fun K _ hK ↦ ?_) (a := 0) (b := 1) (s := 0) (t := 1)
      (by simp) (by simp) p (mem_univ p))
  · unfold mathieuSegmentCoeff
    exact Differentiable.differentiableOn (by fun_prop)
  · obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      continuous_mathieuSegmentCoeff.continuousOn
    exact ⟨fun _ ↦ C, integrableOn_const (by simp), ae_of_all _ fun r hr p hp ↦
      hC (p, r) ⟨hp, hr⟩⟩

/-- For a family `W a q` of solutions with Cauchy data `c` at `0` independent of `(a, q)`,
`(W a q z, (W a q)' z)` is an entire function of `(z, a, q)`. -/
private lemma analyticOnNhd_pair_of_isMathieuSolution {W : ℂ → ℂ → ℂ → ℂ}
    (hW : ∀ a q, IsMathieuSolution a q (W a q)) {c : ℂ × ℂ}
    (hc : ∀ a q, (W a q 0, deriv (W a q) 0) = c) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ (W p.2.1 p.2.2 p.1, deriv (W p.2.1 p.2.2) p.1)) univ := by
  convert analyticOnNhd_propagator_mathieuSegmentCoeff c using 2 with p
  rw [eq_propagator_mathieuSegmentCoeff (hW _ _), hc]

/-- **Joint analyticity of `w_I`.** `(z, a, q) ↦ w_I(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_mathieuWI :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ mathieuWI p.2.1 p.2.2 p.1) univ := fun p hp ↦
  analyticAt_fst.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWI
    (c := (1, 0))
    (by simp) p hp)

/-- **Joint analyticity of `w_I'`.** `(z, a, q) ↦ w_I'(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_deriv_mathieuWI :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ deriv (mathieuWI p.2.1 p.2.2) p.1) univ := fun p hp ↦
  analyticAt_snd.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWI
    (c := (1, 0))
    (by simp) p hp)

/-- **Joint analyticity of `w_II`.** `(z, a, q) ↦ w_II(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_mathieuWII :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ mathieuWII p.2.1 p.2.2 p.1) univ := fun p hp ↦
  analyticAt_fst.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWII
    (c := (0, 1))
    (by simp) p hp)

/-- **Joint analyticity of `w_II'`.** `(z, a, q) ↦ w_II'(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_deriv_mathieuWII :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ deriv (mathieuWII p.2.1 p.2.2) p.1) univ := fun p hp ↦
  analyticAt_snd.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWII
    (c := (0, 1))
    (by simp) p hp)

/-- **Entire dependence of the general solution on `(z, a, q)`.** For fixed `z₀, w₀, w₁ ∈ ℂ`,
the solution of Mathieu's equation with `w(z₀) = w₀`, `w'(z₀) = w₁` is an entire function of
`(z, a, q) ∈ ℂ³`. -/
theorem exists_analyticOnNhd_isMathieuSolution (z₀ w₀ w₁ : ℂ) :
    ∃ W : ℂ × ℂ × ℂ → ℂ, AnalyticOnNhd ℂ W univ ∧ ∀ a q,
      IsMathieuSolution a q (fun z ↦ W (z, a, q)) ∧ W (z₀, a, q) = w₀ ∧
        deriv (fun z ↦ W (z, a, q)) z₀ = w₁ := by
  -- `W = c₁ w_I + c₂ w_II`, with the coefficients given by the unit Wronskian at `z₀`.
  set c₁ : ℂ → ℂ → ℂ := fun a q ↦ w₀ * deriv (mathieuWII a q) z₀ - w₁ * mathieuWII a q z₀
  set c₂ : ℂ → ℂ → ℂ := fun a q ↦ w₁ * mathieuWI a q z₀ - w₀ * deriv (mathieuWI a q) z₀
  have hW (a q : ℂ) : IsMathieuSolution a q (c₁ a q • mathieuWI a q + c₂ a q • mathieuWII a q) :=
    ((isMathieuSolution_mathieuWI a q).smul _).add ((isMathieuSolution_mathieuWII a q).smul _)
  have hcomp {f : ℂ × ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) :
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ f (z₀, p.2)) univ :=
    hf.comp (fun p _ ↦ analyticAt_const.prod analyticAt_snd) (mapsTo_univ _ _)
  refine ⟨fun p ↦ c₁ p.2.1 p.2.2 * mathieuWI p.2.1 p.2.2 p.1 +
    c₂ p.2.1 p.2.2 * mathieuWII p.2.1 p.2.2 p.1, ?_, fun a q ↦ ⟨hW a q, ?_, ?_⟩⟩
  · exact ((analyticOnNhd_const.mul (hcomp analyticOnNhd_deriv_mathieuWII)).sub
      (analyticOnNhd_const.mul (hcomp analyticOnNhd_mathieuWII))).mul analyticOnNhd_mathieuWI |>.add
      (((analyticOnNhd_const.mul (hcomp analyticOnNhd_mathieuWI)).sub
        (analyticOnNhd_const.mul (hcomp analyticOnNhd_deriv_mathieuWI))).mul
        analyticOnNhd_mathieuWII)
  · linear_combination w₀ * mathieuWI_mul_deriv_mathieuWII_sub a q z₀
  · refine ((((isMathieuSolution_mathieuWI a q).differentiable z₀).hasDerivAt.const_mul
      (c₁ a q)).add (((isMathieuSolution_mathieuWII a q).differentiable z₀).hasDerivAt.const_mul
      (c₂ a q))).deriv.trans ?_
    linear_combination w₁ * mathieuWI_mul_deriv_mathieuWII_sub a q z₀

end Analytic

end TauCeti
