/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Basic
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Series
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Complex.ParameterAnalytic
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
* `TauCeti.IsMathieuSolution.eq_zero_iff`: a solution is zero if and only if its value and its
  derivative at one point are.
* `TauCeti.IsMathieuSolution.apply_mul_eq_apply_mul`,
  `TauCeti.IsMathieuSolution.deriv_mul_eq_deriv_mul`: two solutions whose Wronskian vanishes at one
  point are linearly dependent, with explicit coefficients.
* `TauCeti.IsMathieuSolution.eq_add`: every solution is `w(0) w_I + w'(0) w_II`, and
  `TauCeti.IsMathieuSolution.deriv_eq_add` is the same for its derivative.
* `TauCeti.mathieuWI_neg`, `TauCeti.mathieuWII_neg`: `w_I` is even and `w_II` is odd.
* `TauCeti.wronskian_mathieuWI_mathieuWII`: their Wronskian is `1` (DLMF 28.2.6).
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
Joint analyticity in `(z, a, q)` is the case of Mathieu's coefficient of the analytic dependence
on parameters of the solutions of second-order linear equations with fixed Cauchy data,
`TauCeti.analyticOnNhd_prodMk_deriv_of_deriv_deriv_add_mul_deriv_add_mul_eq_zero`.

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

/-- A solution of Mathieu's equation is zero if and only if its value and its derivative at one
point `z₀` are zero. -/
theorem IsMathieuSolution.eq_zero_iff (hw : IsMathieuSolution a q w) (z₀ : ℂ) :
    w = 0 ↔ w z₀ = 0 ∧ deriv w z₀ = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h₀, h₁⟩ ↦ ?_⟩
  have h := hw.smul 0
  rw [zero_smul] at h
  exact hw.eq_of_eq_of_deriv_eq (z₀ := z₀) h (by simp [h₀]) (by simp [h₁])

/-- Two solutions `v`, `w` of Mathieu's equation whose Wronskian vanishes at one point `z₀` are
linearly dependent, with the coefficients `w z₀`, `v z₀` given by the values at `z₀`. -/
theorem IsMathieuSolution.apply_mul_eq_apply_mul {v : ℂ → ℂ} {z₀ : ℂ}
    (hv : IsMathieuSolution a q v) (hw : IsMathieuSolution a q w)
    (h : v z₀ * deriv w z₀ = deriv v z₀ * w z₀) (z : ℂ) : w z₀ * v z = v z₀ * w z :=
  congrFun ((hv.smul (w z₀)).eq_of_eq_of_deriv_eq (z₀ := z₀) (hw.smul (v z₀))
    (by simp [mul_comm]) (by
      rw [deriv_const_smul _ (hv.differentiable z₀), deriv_const_smul _ (hw.differentiable z₀),
        smul_eq_mul, smul_eq_mul, h, mul_comm])) z

/-- Two solutions `v`, `w` of Mathieu's equation whose Wronskian vanishes at one point `z₀` are
linearly dependent, with the coefficients `w' z₀`, `v' z₀` given by the derivatives at `z₀`. -/
theorem IsMathieuSolution.deriv_mul_eq_deriv_mul {v : ℂ → ℂ} {z₀ : ℂ}
    (hv : IsMathieuSolution a q v) (hw : IsMathieuSolution a q w)
    (h : v z₀ * deriv w z₀ = deriv v z₀ * w z₀) (z : ℂ) :
    deriv w z₀ * v z = deriv v z₀ * w z :=
  congrFun ((hv.smul (deriv w z₀)).eq_of_eq_of_deriv_eq (z₀ := z₀) (hw.smul (deriv v z₀))
    (by simpa [mul_comm] using h) (by
      rw [deriv_const_smul _ (hv.differentiable z₀), deriv_const_smul _ (hw.differentiable z₀),
        smul_eq_mul, smul_eq_mul, mul_comm])) z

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
  have hs := ((isMathieuSolution_mathieuWI a q).smul (w 0)).add
    ((isMathieuSolution_mathieuWII a q).smul (deriv w 0))
  simp only [Pi.add_def, Pi.smul_apply, smul_eq_mul] at hs
  refine congrFun (hw.eq_of_eq_of_deriv_eq (z₀ := 0) hs (by simp) ?_) z
  rw [deriv_fun_add (((isMathieuSolution_mathieuWI a q).differentiable 0).const_mul _)
    (((isMathieuSolution_mathieuWII a q).differentiable 0).const_mul _)]
  simp

/-- The derivative of a solution in terms of the basic solutions:
`w'(z) = w(0) w_I'(z) + w'(0) w_II'(z)`. -/
theorem IsMathieuSolution.deriv_eq_add (hw : IsMathieuSolution a q w) (z : ℂ) :
    deriv w z = w 0 * deriv (mathieuWI a q) z + deriv w 0 * deriv (mathieuWII a q) z := by
  conv_lhs => rw [funext hw.eq_add]
  rw [deriv_fun_add (((isMathieuSolution_mathieuWI a q).differentiable z).const_mul _)
    (((isMathieuSolution_mathieuWII a q).differentiable z).const_mul _), deriv_const_mul_field,
    deriv_const_mul_field]

/-- `w_I` is even: `w_I(-z) = w_I(z)`. -/
@[simp]
theorem mathieuWI_neg (a q z : ℂ) : mathieuWI a q (-z) = mathieuWI a q z := by
  have h₁ : deriv (fun t ↦ mathieuWI a q (-t)) 0 = 0 := by
    rw [deriv_comp_neg, neg_zero, deriv_mathieuWI_zero, neg_zero]
  exact congrFun (eq_mathieuWI (isMathieuSolution_mathieuWI a q).comp_neg (by simp) h₁) z

/-- `w_II` is odd: `w_II(-z) = -w_II(z)`. -/
@[simp]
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
@[simp]
theorem deriv_mathieuWI_neg (a q z : ℂ) :
    deriv (mathieuWI a q) (-z) = -deriv (mathieuWI a q) z :=
  deriv_neg_eq_neg_of_eventually_even (.of_forall (mathieuWI_neg a q))

/-- `w_II'` is even: `w_II'(-z) = w_II'(z)`. -/
@[simp]
theorem deriv_mathieuWII_neg (a q z : ℂ) :
    deriv (mathieuWII a q) (-z) = deriv (mathieuWII a q) z :=
  deriv_neg_eq_of_eventually_odd (.of_forall (mathieuWII_neg a q))

/-- **Unit Wronskian of the basic solutions** (DLMF 28.2.6): `w_I w_II' - w_I' w_II = 1`. -/
theorem wronskian_mathieuWI_mathieuWII (a q z : ℂ) :
    mathieuWI a q z * deriv (mathieuWII a q) z - deriv (mathieuWI a q) z * mathieuWII a q z =
      1 := by
  have hI := isMathieuSolution_mathieuWI a q
  have hII := isMathieuSolution_mathieuWII a q
  simpa [mul_comm] using wronskian_eq_one_of_hasDerivAt
    (q := fun t ↦ -(a - 2 * q * Complex.cos (2 * t))) (fun t ↦ (hII.differentiable t).hasDerivAt)
    (fun t ↦ hII.hasDerivAt_deriv t) (fun t ↦ (hI.differentiable t).hasDerivAt)
    (fun t ↦ hI.hasDerivAt_deriv t) (mathieuWII_zero a q) (deriv_mathieuWII_zero a q)
    (mathieuWI_zero a q) z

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

/-- For a family `W a q` of solutions with Cauchy data `(w₀, w₁)` at `z₀` independent of
`(a, q)`, `(W a q z, (W a q)' z)` is an entire function of `(z, a, q)`. -/
private lemma analyticOnNhd_pair_of_isMathieuSolution {W : ℂ → ℂ → ℂ → ℂ} {z₀ w₀ w₁ : ℂ}
    (hW : ∀ a q, IsMathieuSolution a q (W a q)) (h₀ : ∀ a q, W a q z₀ = w₀)
    (h₁ : ∀ a q, deriv (W a q) z₀ = w₁) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ (W p.2.1 p.2.2 p.1, deriv (W p.2.1 p.2.2) p.1)) univ :=
  analyticOnNhd_prodMk_deriv_of_deriv_deriv_add_mul_deriv_add_mul_eq_zero (V := ℂ × ℂ) (f := 0)
    (g := fun x ↦ x.2.1 - 2 * x.2.2 * Complex.cos (2 * x.1)) (differentiable_const 0)
    (by fun_prop) (W := fun p ↦ W p.1 p.2) (fun p ↦ (hW p.1 p.2).differentiable)
    (fun p z ↦ by simpa using (hW p.1 p.2).deriv_deriv_add z) (fun p ↦ h₀ p.1 p.2)
    (fun p ↦ h₁ p.1 p.2)

/-- **Joint analyticity of `w_I`.** `(z, a, q) ↦ w_I(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_mathieuWI :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ mathieuWI p.2.1 p.2.2 p.1) univ := fun p hp ↦
  analyticAt_fst.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWI
    mathieuWI_zero deriv_mathieuWI_zero p hp)

/-- **Joint analyticity of `w_I'`.** `(z, a, q) ↦ w_I'(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_deriv_mathieuWI :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ deriv (mathieuWI p.2.1 p.2.2) p.1) univ := fun p hp ↦
  analyticAt_snd.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWI
    mathieuWI_zero deriv_mathieuWI_zero p hp)

/-- **Joint analyticity of `w_II`.** `(z, a, q) ↦ w_II(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_mathieuWII :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ mathieuWII p.2.1 p.2.2 p.1) univ := fun p hp ↦
  analyticAt_fst.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWII
    mathieuWII_zero deriv_mathieuWII_zero p hp)

/-- **Joint analyticity of `w_II'`.** `(z, a, q) ↦ w_II'(z; a, q)` is entire on `ℂ³`. -/
theorem analyticOnNhd_deriv_mathieuWII :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ deriv (mathieuWII p.2.1 p.2.2) p.1) univ := fun p hp ↦
  analyticAt_snd.comp (analyticOnNhd_pair_of_isMathieuSolution isMathieuSolution_mathieuWII
    mathieuWII_zero deriv_mathieuWII_zero p hp)

/-- **Entire dependence of the general solution on `(z, a, q)`.** For fixed `z₀, w₀, w₁ ∈ ℂ`,
the solution of Mathieu's equation with `w(z₀) = w₀`, `w'(z₀) = w₁` is an entire function of
`(z, a, q) ∈ ℂ³`. -/
theorem exists_analyticOnNhd_isMathieuSolution (z₀ w₀ w₁ : ℂ) :
    ∃ W : ℂ × ℂ × ℂ → ℂ, AnalyticOnNhd ℂ W univ ∧ ∀ a q,
      IsMathieuSolution a q (fun z ↦ W (z, a, q)) ∧ W (z₀, a, q) = w₀ ∧
        deriv (fun z ↦ W (z, a, q)) z₀ = w₁ := by
  choose W hW using fun a q ↦ (existsUnique_isMathieuSolution a q z₀ w₀ w₁).exists
  exact ⟨fun p ↦ W p.2.1 p.2.2 p.1, fun p hp ↦ analyticAt_fst.comp
    (analyticOnNhd_pair_of_isMathieuSolution (fun a q ↦ (hW a q).1) (fun a q ↦ (hW a q).2.1)
      (fun a q ↦ (hW a q).2.2) p hp), hW⟩

end Analytic

end TauCeti
