/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# The associated Legendre equation: continuation of solutions, and the variable `cosh t`

The associated Legendre equation (DLMF 14.2.2, 14.21.1) of degree `ν` and order `μ` is
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`, written out with `deriv` and
`deriv^[2]`; the equation is not packaged as a predicate. Its left side is holomorphic wherever `w`
is and `1 - z²` does not vanish, so by the identity theorem a holomorphic function that solves the
equation near one point of a preconnected set avoiding `±1` solves it on the whole set. This is how
the equation, proved near one point from a series expansion, is carried to the whole domain of a
Legendre function.

For a solution `w` the function `y t = w (cosh t)` of a real variable `t ≠ 0` satisfies
`y'' + coth t y' = (ν (ν + 1) + μ² / sinh² t) y`, the radial equation of separated solutions of
Laplace's equation.

## Main results

* `AnalyticOnNhd.legendreEquation_of_preconnected_of_eventually`: on a preconnected set avoiding
  `±1`, a holomorphic function that solves the associated Legendre equation near one point solves
  it everywhere.
* `ContDiffAt.legendreEquation_comp_cosh`: the associated Legendre equation in the variable `t`,
  `z = cosh t`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §14.2 and §14.21,
  <https://dlmf.nist.gov/14.2>.
-/

public section

open scoped Topology

namespace AnalyticOnNhd

/-- **Continuation of solutions of the associated Legendre equation.** Let `f` be holomorphic on a
neighbourhood of each point of a preconnected set `V` on which `1 - z²` does not vanish. If `f`
solves the associated Legendre equation with degree `ν` and order `μ` at every point near one point
`z₀ ∈ V`, then it solves it at every point of `V`. -/
theorem legendreEquation_of_preconnected_of_eventually {f : ℂ → ℂ} {V : Set ℂ} {ν μ : ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hVc : IsPreconnected V) (hV₁ : ∀ z ∈ V, 1 - z ^ 2 ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hfe : ∀ᶠ z in 𝓝 z₀, (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0)
    {z : ℂ} (hz : z ∈ V) :
    (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0 := by
  -- The left side of the equation is holomorphic on `V`, so the identity theorem applies.
  have hR : AnalyticOnNhd ℂ (fun z ↦ (1 - z ^ 2) * deriv (deriv f) z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z) V := by
    intro x hx
    have hq : AnalyticAt ℂ (fun z ↦ ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) x := by
      fun_prop (disch := exact hV₁ x hx)
    exact (((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2) x).mul
      (hf.deriv.deriv x hx)).sub ((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) x).mul
        (hf.deriv x hx))).add (hq.mul (hf x hx))
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at hfe ⊢
  exact hR.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc hz₀ hfe hz

end AnalyticOnNhd

/-- **The associated Legendre equation in the variable `t`, `z = cosh t`.** If `f` is complex `C²`
at `cosh t`, `t ≠ 0`, and solves there the associated Legendre equation with degree `ν` and order
`μ`, then `y s = f (cosh s)` satisfies `y'' + coth t y' = (ν (ν + 1) + μ² / sinh² t) y` at `t`. -/
theorem ContDiffAt.legendreEquation_comp_cosh {f : ℂ → ℂ} {ν μ : ℂ} {t : ℝ} (ht : t ≠ 0)
    (hf : ContDiffAt ℂ 2 f (Real.cosh t))
    (hode : (1 - (Real.cosh t : ℂ) ^ 2) * deriv^[2] f (Real.cosh t) -
      2 * Real.cosh t * deriv f (Real.cosh t) +
      (ν * (ν + 1) - μ ^ 2 / (1 - (Real.cosh t : ℂ) ^ 2)) * f (Real.cosh t) = 0) :
    deriv (deriv fun s : ℝ ↦ f (Real.cosh s)) t +
        Real.cosh t / Real.sinh t * deriv (fun s : ℝ ↦ f (Real.cosh s)) t =
      (ν * (ν + 1) + μ ^ 2 / (Real.sinh t : ℂ) ^ 2) * f (Real.cosh t) := by
  have hc (s : ℝ) : HasDerivAt (fun s : ℝ ↦ (Real.cosh s : ℂ)) (Real.sinh s) s :=
    (Real.hasDerivAt_cosh s).ofReal_comp
  have h₁ := ((hf.differentiableAt two_ne_zero).hasDerivAt.comp t (hc t)).deriv
  rw [Function.comp_def] at h₁
  have hc' : deriv (fun s : ℝ ↦ (Real.cosh s : ℂ)) = fun s ↦ (Real.sinh s : ℂ) :=
    funext fun s ↦ (hc s).deriv
  have hs' := (Real.hasDerivAt_sinh t).ofReal_comp
  have hf' : DifferentiableAt ℂ (deriv f) (Real.cosh t) :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₂ := (TauCeti.hasDerivAt_deriv_comp (φ := fun s : ℝ ↦ (Real.cosh s : ℂ)) (F := f)
    (.of_forall fun s ↦ (hc s).differentiableAt)
    (((hc t).continuousAt.eventually (hf.eventually (by simp))).mono
      fun _ h ↦ h.differentiableAt two_ne_zero)
    (by rw [hc']; exact hs'.differentiableAt) hf').deriv
  rw [hc', hs'.deriv, smul_eq_mul, smul_eq_mul] at h₂
  have hs : (Real.sinh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_ne_zero.2 ht)
  have hsq : 1 - (Real.cosh t : ℂ) ^ 2 = -(Real.sinh t : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.cosh_sq t] : 1 - Real.cosh t ^ 2 = -Real.sinh t ^ 2)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, hsq,
    div_neg] at hode
  rw [h₂, h₁]
  field_simp at hode ⊢
  linear_combination -hode
