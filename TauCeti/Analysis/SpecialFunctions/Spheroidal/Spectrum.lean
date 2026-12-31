/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.Factor.Series
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Spheroidal.RegularSolution

/-!
# Entire solutions of the spheroidal factor equation

The substitution `w = (1 - z²) ^ (m / 2) g` in the spheroidal wave equation of order `m : ℕ`, with
eigenvalue parameter `λ` and `γ² = c2`, gives the factor equation

`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`.

For real `γ²`, the spheroidal spectrum is the set of the real `λ` for which it has a nonzero entire
solution. This file proves the properties of the entire solutions that do not need the existence of
eigenvalues, and determines the spectrum for `γ² = 0`. That the spectrum is infinite and discrete
for every `γ²` is not proved here.

## Main definitions

* `TauCeti.spheroidalSpectrum`: the spheroidal spectrum.

## Main results

For complex `λ` and `γ²`:

* `Differentiable.eq_zero_of_spheroidal_factor_equation`: an entire solution that vanishes at `1`
  is zero.
* `Differentiable.apply_one_mul_eq_of_spheroidal_factor_equation`: two entire solutions `f`, `g`
  satisfy `f(1) g = g(1) f`, so the entire solutions form a space of dimension at most one.
* `Differentiable.exists_eq_mul_factorSeries`: every entire solution is a multiple of one of the two
  power series `TauCeti.factorSeries` with `j = 0` (even) and `j = 1` (odd).
* `TauCeti.factorSeries_ne_zero`: these two power series are not identically zero.
* `Differentiable.integral_mul_eq_zero_of_spheroidal_factor_equation`: entire solutions for
  different `λ` are orthogonal on `[-1, 1]` with the weight `(1 - x²) ^ m`.

For real `γ²`:

* `Differentiable.im_eq_zero_of_spheroidal_factor_equation`: if there is a nonzero entire solution,
  then `λ` is real.
* `TauCeti.mem_spheroidalSpectrum`: membership in the spectrum, written out.
* `TauCeti.mem_spheroidalSpectrum_iff_differentiable_factorSeries`: `λ` is in the spectrum exactly
  when one of the two power series is entire.
* `TauCeti.exists_forall_eq_mul_factorSeries`: for `λ` in the spectrum the entire solutions are the
  multiples of one of the two power series.
* `TauCeti.spheroidalSpectrum_zero`: for `γ² = 0` the spectrum is `{n (n + 1) : n ≥ m}`.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/>, §30.2(i), §30.3(i).
* A. Osipov, V. Rokhlin, H. Xiao, *Prolate Spheroidal Wave Functions of Order Zero*, Springer,
  2013, Theorem 2.5, p. 9.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace TauCeti

variable {m : ℕ} {lam c2 : ℂ}

/-! ### Uniqueness at the point `1` -/

/-- An entire solution of the spheroidal factor equation that vanishes at `1` is zero. -/
theorem _root_.Differentiable.eq_zero_of_spheroidal_factor_equation {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (h1 : g 1 = 0) : g = 0 := by
  refine (Complex.analyticOnNhd_univ_iff_differentiable.2 hg).eq_of_eventuallyEq
    analyticOnNhd_const (z₀ := 1) ?_
  filter_upwards [(hg.analyticAt 1).eventuallyEq_mul_factorRegular (.of_forall hode)] with z hz
  rw [hz, h1, zero_mul, Pi.zero_apply]

/-- **Simplicity.** Two entire solutions `f`, `g` of the spheroidal factor equation satisfy
`f(1) g = g(1) f`. -/
theorem _root_.Differentiable.apply_one_mul_eq_of_spheroidal_factor_equation {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfode : ∀ z, (1 - z ^ 2) * deriv (deriv f) z - 2 * (m + 1) * z * deriv f z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * f z = 0)
    (hgode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (z : ℂ) :
    f 1 * g z = g 1 * f z := by
  refine congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.2
    (hg.const_mul (f 1))).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.2 (hf.const_mul (g 1))) (z₀ := 1) ?_) z
  filter_upwards [(hf.analyticAt 1).eventuallyEq_mul_factorRegular (.of_forall hfode),
    (hg.analyticAt 1).eventuallyEq_mul_factorRegular (.of_forall hgode)] with x hx hx'
  rw [hx, hx']
  ring

/-! ### Entire solutions and the power series at `0` -/

/-- The even (`j = 0`) and the odd (`j = 1`) power series solution are not identically zero. -/
theorem factorSeries_ne_zero {j : ℕ} (hj : j < 2) : factorSeries m lam c2 j ≠ 0 := by
  intro h
  have h₀ := factorSeries_zero m lam c2 j
  have h₁ := deriv_factorSeries_zero m lam c2 j
  rw [h] at h₀ h₁
  interval_cases j <;> simp at h₀ h₁

/-- An entire function that solves the factor equation near `0` solves it in the whole plane. -/
private theorem factor_equation_of_eventually {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ᶠ z in 𝓝 0, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (z : ℂ) :
    (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0 := by
  have h' := hg.deriv
  have := h'.deriv
  have hdiff : Differentiable ℂ fun z ↦ (1 - z ^ 2) * deriv (deriv g) z -
      2 * (m + 1) * z * deriv g z + (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z := by
    fun_prop
  exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.2 hdiff).eq_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℂ))) h) z

/-- The power series solution solves the factor equation near `0`. -/
private theorem eventually_factorSeries_equation (m : ℕ) (lam c2 : ℂ) (j : ℕ) : ∀ᶠ z in 𝓝 0,
    (1 - z ^ 2) * deriv (deriv (factorSeries m lam c2 j)) z -
        2 * (m + 1) * z * deriv (factorSeries m lam c2 j) z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * factorSeries m lam c2 j z = 0 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact factorSeries_ode (mem_ball_zero_iff.1 hz)

/-- If a multiple of the power series `TauCeti.factorSeries` agrees near `0` with an entire
function, then the multiple converges to that function in the whole plane. -/
private theorem hasSum_mul_factorCoeff_of_eventuallyEq {j : ℕ} {g : ℂ → ℂ} {a : ℂ}
    (hg : Differentiable ℂ g) (h : g =ᶠ[𝓝 0] fun z ↦ a * factorSeries m lam c2 j z) (z : ℂ) :
    HasSum (fun k ↦ a * (factorCoeff m lam c2 j k * z ^ k)) (g z) := by
  have hp := (((hasFPowerSeriesOnBall_factorSeries m lam c2 j).hasFPowerSeriesAt.const_smul
    (c := a)).congr h.symm).hasFPowerSeriesOnBall_of_differentiableOn (r := ⊤)
    hg.differentiableOn ENNReal.zero_lt_top
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm, mul_left_comm] using
    hp.hasSum (y := z) (by simp)

/-- An entire solution of the factor equation with the value and the derivative of
`a * factorSeries m lam c2 j` at `0` is equal to this function. -/
private theorem eq_mul_factorSeries_of_initial {j : ℕ} {g : ℂ → ℂ} {a : ℂ}
    (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0)
    (h0 : g 0 = a * factorSeries m lam c2 j 0)
    (h0' : deriv g 0 = a * deriv (factorSeries m lam c2 j) 0) :
    g = fun z ↦ a * factorSeries m lam c2 j z := by
  have hF := (hasFPowerSeriesOnBall_factorSeries m lam c2 j).analyticOnNhd.differentiableOn
  rw [← ENNReal.ofReal_one, eball_ofReal] at hF
  have hne : ∀ᶠ z : ℂ in 𝓝 0, 1 - z ^ 2 ≠ 0 :=
    (by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 - z ^ 2) 0).eventually_ne (by simp)
  have heq : EqOn g (fun z ↦ a * factorSeries m lam c2 j z) (ball 0 1) := by
    refine eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq (z₀ := 0)
      (f := fun z ↦ -(2 * (m + 1) * z) / (1 - z ^ 2))
      (g := fun z ↦ (lam - m * (m + 1) + c2 * (1 - z ^ 2)) / (1 - z ^ 2)) isOpen_ball
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos)
      (by fun_prop (disch := simp)) (by fun_prop (disch := simp)) hg.differentiableOn
      (hF.const_mul a) ?_ h0 (by rw [deriv_const_mul_field, h0'])
    filter_upwards [hne, eventually_factorSeries_equation m lam c2 j] with z hz h₂
    simp only [deriv_const_mul_field']
    have h₁ := hode z
    field_simp
    linear_combination h₁ - a * h₂
  funext z
  rw [factorSeries_def, ← tsum_mul_left]
  exact (hasSum_mul_factorCoeff_of_eventuallyEq hg
    (heq.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)) z).tsum_eq.symm

/-- **Parity of the entire solutions.** Every entire solution of the spheroidal factor equation is
a multiple of the even (`j = 0`) or of the odd (`j = 1`) power series solution
`TauCeti.factorSeries`. -/
theorem _root_.Differentiable.exists_eq_mul_factorSeries {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    ∃ j < 2, ∃ a, g = fun z ↦ a * factorSeries m lam c2 j z := by
  by_cases h1 : g 1 = 0
  · exact ⟨0, two_pos, 0, by simp [hg.eq_zero_of_spheroidal_factor_equation hode h1, funext_iff]⟩
  -- `g (-z)` is an entire solution too, so it is a multiple of `g`; the factor is `1` or `-1`.
  have hneg (z : ℂ) : g (-1) * g z = g 1 * g (-z) := by
    refine Differentiable.apply_one_mul_eq_of_spheroidal_factor_equation (f := fun z ↦ g (-z))
      (hg.comp differentiable_neg) hg (fun z ↦ ?_) hode z
    have h := hode (-z)
    simp only [deriv_comp_neg, funext fun x ↦ deriv_comp_neg (f := g) (x := x), deriv.fun_neg,
      neg_neg]
    linear_combination h
  have hd : deriv (fun z ↦ g (-z)) 0 = -deriv g 0 := by simp [deriv_comp_neg]
  rcases mul_self_eq_mul_self_iff.1 ((hneg (-1)).trans (by rw [neg_neg])) with h | h
  · have heven : (fun z ↦ g (-z)) = g := funext fun z ↦ (mul_left_cancel₀ h1 (h ▸ hneg z)).symm
    rw [heven] at hd
    exact ⟨0, two_pos, g 0, eq_mul_factorSeries_of_initial hg hode (by simp)
      (by simp [self_eq_neg.1 hd])⟩
  · have hodd (z : ℂ) : g (-z) = -g z := mul_left_cancel₀ h1 (by rw [← hneg z, h]; ring)
    exact ⟨1, one_lt_two, deriv g 0, eq_mul_factorSeries_of_initial hg hode
      (by simpa using self_eq_neg.1 (by simpa using hodd 0)) (by simp)⟩

/-! ### Orthogonality and reality -/

/-- **Orthogonality.** Entire solutions `f`, `g` of the spheroidal factor equation with the same `m`
and `γ²` and different `λ` satisfy `∫₋₁¹ (1 - x²) ^ m f(x) g(x) dx = 0`. -/
theorem _root_.Differentiable.integral_mul_eq_zero_of_spheroidal_factor_equation
    {lam₁ lam₂ : ℂ} {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfode : ∀ z, (1 - z ^ 2) * deriv (deriv f) z - 2 * (m + 1) * z * deriv f z +
      (lam₁ - m * (m + 1) + c2 * (1 - z ^ 2)) * f z = 0)
    (hgode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam₂ - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hne : lam₁ ≠ lam₂) :
    ∫ x in (-1 : ℝ)..1, (1 - (x : ℂ) ^ 2) ^ m * (f x * g x) = 0 := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  -- Lagrange's identity for the equation multiplied by `(1 - z²) ^ m`.
  have hW (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) ^ (m + 1) *
      (f t * deriv g t - deriv f t * g t))
      ((lam₁ - lam₂) * ((1 - (x : ℂ) ^ 2) ^ m * (f x * g x))) x := by
    have hp : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ (m + 1))
        (-(2 * (m + 1) * x * (1 - (x : ℂ) ^ 2) ^ m)) (x : ℂ) :=
      (((hasDerivAt_pow 2 (x : ℂ)).const_sub 1).fun_pow (m + 1)).congr_deriv (by
        push_cast
        ring)
    have h := hasDerivAt_mul_wronskian_of_sturmLiouville (𝕜 := ℂ)
      (q₁ := (lam₁ - m * (m + 1) + c2 * (1 - (x : ℂ) ^ 2)) * (1 - (x : ℂ) ^ 2) ^ m)
      (q₂ := (lam₂ - m * (m + 1) + c2 * (1 - (x : ℂ) ^ 2)) * (1 - (x : ℂ) ^ 2) ^ m) hp
      (hf x) (hf.deriv x) (hg x) (hg.deriv x)
      (by linear_combination (1 - (x : ℂ) ^ 2) ^ m * hfode x)
      (by linear_combination (1 - (x : ℂ) ^ 2) ^ m * hgode x)
    exact h.comp_ofReal.congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun x _ ↦ hW x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  refine (mul_eq_zero.1 (hint.trans ?_)).resolve_left (sub_ne_zero.2 hne)
  simp

/-- **Reality of the eigenvalues.** If the spheroidal factor equation with real `γ²` has a nonzero
entire solution, then `λ` is real. -/
theorem _root_.Differentiable.im_eq_zero_of_spheroidal_factor_equation {c2 : ℝ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hode : ∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) (hg0 : g ≠ 0) : lam.im = 0 := by
  by_contra him
  have hconj : Differentiable ℂ (conj ∘ g ∘ conj) := fun z ↦
    differentiableAt_conj_conj_iff.2 (hg _)
  -- `conj (g (conj z))` is an entire solution for `conj λ`, so orthogonality applies.
  have horth := hg.integral_mul_eq_zero_of_spheroidal_factor_equation (lam₂ := conj lam) hconj hode
    (fun z ↦ ?_) (fun h ↦ him (Complex.conj_eq_iff_im.1 h.symm))
  · have hcont := hg.continuous
    have hreal : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * ‖g x‖ ^ 2 = 0 := by
      refine Complex.ofReal_injective ?_
      rw [← intervalIntegral.integral_ofReal, Complex.ofReal_zero, ← horth]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [Complex.mul_conj']
    -- The integrand is positive at a point near `1`, since `g 1 ≠ 0`.
    have hnear : ∀ᶠ x : ℝ in 𝓝[<] 1, g x ≠ 0 ∧ x ∈ Ioo (-1 : ℝ) 1 := by
      refine .and (nhdsWithin_le_nhds (ContinuousAt.eventually_ne
        (g := fun x : ℝ ↦ g x) (by fun_prop) ?_)) (Ioo_mem_nhdsLT (by norm_num))
      exact fun h1 ↦ hg0 (hg.eq_zero_of_spheroidal_factor_equation hode (by simpa using h1))
    obtain ⟨x, hgx, hx⟩ := hnear.exists
    refine (intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun y hy ↦ ?_)
      ⟨x, Ioo_subset_Icc_self hx, ?_⟩).ne' hreal
    · have : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      positivity
    · have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  · have h := congrArg conj (hode (conj z))
    simpa [deriv_conj_conj, Complex.conj_ofNat] using h

/-! ### The spectrum -/

/-- The spheroidal spectrum: the set of the real `λ` for which the spheroidal factor equation
`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`, with `c2 = γ²` real, has a
nonzero entire solution `g`. These are the `λ` for which the spheroidal wave equation of order `m`
has a nonzero solution `(1 - x²) ^ (m / 2) g(x)` on `(-1, 1)` with `g` entire. -/
def spheroidalSpectrum (m : ℕ) (c2 : ℝ) : Set ℝ :=
  {lam | ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g ≠ 0 ∧ ∀ z, (1 - z ^ 2) * deriv (deriv g) z -
    2 * (m + 1) * z * deriv g z + (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0}

/-- The defining property of `TauCeti.spheroidalSpectrum`. -/
theorem mem_spheroidalSpectrum {c2 lam : ℝ} :
    lam ∈ spheroidalSpectrum m c2 ↔
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g ≠ 0 ∧ ∀ z, (1 - z ^ 2) * deriv (deriv g) z -
        2 * (m + 1) * z * deriv g z + (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0 := by
  rw [spheroidalSpectrum, mem_ofPred_eq]

/-- A real `λ` is in the spheroidal spectrum exactly when the even (`j = 0`) or the odd (`j = 1`)
power series solution `TauCeti.factorSeries` is entire. -/
theorem mem_spheroidalSpectrum_iff_differentiable_factorSeries {c2 lam : ℝ} :
    lam ∈ spheroidalSpectrum m c2 ↔ ∃ j < 2, Differentiable ℂ (factorSeries m lam c2 j) := by
  rw [mem_spheroidalSpectrum]
  refine ⟨fun ⟨g, hg, hg0, hode⟩ ↦ ?_, fun ⟨j, hj, h⟩ ↦
    ⟨_, h, fun h0 ↦ ?_,
      factor_equation_of_eventually h (eventually_factorSeries_equation m lam c2 j)⟩⟩
  · obtain ⟨j, hj, a, rfl⟩ := hg.exists_eq_mul_factorSeries hode
    have ha : a ≠ 0 := by
      rintro rfl
      exact hg0 (by simp [funext_iff])
    exact ⟨j, hj, by simpa [inv_mul_cancel_left₀ ha] using hg.const_mul a⁻¹⟩
  · exact factorSeries_ne_zero hj h0

/-- For `λ` in the spheroidal spectrum, one of the two power series solutions
`TauCeti.factorSeries`, the even (`j = 0`) or the odd one (`j = 1`), is entire, and the entire
solutions of the spheroidal factor equation are its multiples. -/
theorem exists_forall_eq_mul_factorSeries {c2 lam : ℝ} (hlam : lam ∈ spheroidalSpectrum m c2) :
    ∃ j < 2, Differentiable ℂ (factorSeries m lam c2 j) ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (∀ z, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
        (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) →
      ∃ a, g = fun z ↦ a * factorSeries m lam c2 j z := by
  obtain ⟨j, hj, h⟩ := mem_spheroidalSpectrum_iff_differentiable_factorSeries.1 hlam
  have hode := factor_equation_of_eventually h (eventually_factorSeries_equation m lam c2 j)
  refine ⟨j, hj, h, fun g hg hgode ↦ ⟨g 1 / factorSeries m lam c2 j 1, funext fun z ↦ ?_⟩⟩
  have h1 : factorSeries m lam c2 j 1 ≠ 0 := fun h1 ↦
    factorSeries_ne_zero hj (h.eq_zero_of_spheroidal_factor_equation hode h1)
  rw [div_mul_eq_mul_div, eq_div_iff h1, mul_comm]
  exact h.apply_one_mul_eq_of_spheroidal_factor_equation hg hode hgode z

/-! ### The spectrum for `γ² = 0` -/

/-- The recurrence of the coefficients for `γ² = 0`. -/
private theorem factorCoeff_add_two_of_zero (j k : ℕ) :
    ((k : ℂ) + 1) * (k + 2) * factorCoeff m lam 0 j (k + 2) =
      ((m + k) * (m + k + 1) - lam) * factorCoeff m lam 0 j k := by
  simpa using factorCoeff_add_two m lam 0 j k

/-- The recurrence of the norms of the coefficients for `γ² = 0`. -/
private theorem norm_factorCoeff_add_two_of_zero (j k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * ‖factorCoeff m lam 0 j (k + 2)‖ =
      ‖(m + k) * (m + k + 1) - lam‖ * ‖factorCoeff m lam 0 j k‖ := by
  have hleft : ‖((k : ℂ) + 1) * (k + 2)‖ = ((k : ℝ) + 1) * (k + 2) := by
    exact_mod_cast Complex.norm_natCast ((k + 1) * (k + 2))
  rw [← hleft, ← norm_mul, ← norm_mul, factorCoeff_add_two_of_zero]

/-- For `γ² = 0` and `λ = (m + n) (m + n + 1)` the power series solution with the parity of `n` is a
polynomial: its coefficients with index greater than `n` vanish. -/
private theorem factorCoeff_eq_zero_of_lt {n k : ℕ} (hk : n < k) :
    factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) k = 0 := by
  rcases Nat.even_or_odd (k + n % 2) with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, k = n + 2 * i + 2 := ⟨(k - n) / 2 - 1, by grind⟩
    clear hk h
    have hstep (i : ℕ) (h : ((m + (n + 2 * i : ℕ)) * (m + (n + 2 * i : ℕ) + 1) -
        ((m : ℂ) + n) * (m + n + 1)) *
          factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) (n + 2 * i) = 0) :
        factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) (n + 2 * i + 2) = 0 := by
      rw [← factorCoeff_add_two_of_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast (by positivity :
        (n + 2 * i + 1) * (n + 2 * i + 2) ≠ 0))
    induction i with
    | zero => exact hstep 0 (by simp)
    | succ i ih => exact hstep (i + 1) (mul_eq_zero_of_right _ ih)
  · exact factorCoeff_eq_zero_of_odd_add h

/-- For `γ² = 0`, if a power series solution with `j < 2` is entire, then `λ = (m + k) (m + k + 1)`
for some `k`. -/
private theorem exists_eq_of_differentiable_factorSeries_zero {j : ℕ} (hj : j < 2)
    (h : Differentiable ℂ (factorSeries m lam 0 j)) : ∃ k : ℕ, lam = (m + k) * (m + k + 1) := by
  by_contra! hne
  -- By convergence at `z = 2` the terms `u i = ‖g_{j + 2 i}‖ 2 ^ (j + 2 i)` tend to `0`; by the
  -- recurrence they do not vanish and are eventually nondecreasing.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = ‖factorCoeff m lam 0 j (j + 2 * i)‖ * 2 ^ (j + 2 * i) :=
    ⟨_, fun _ ↦ rfl⟩
  have hlim : Tendsto u atTop (𝓝 0) := by
    have hsum := (hasSum_mul_factorCoeff_of_eventuallyEq (a := 1) h
      (.of_forall fun z ↦ (one_mul _).symm) 2).summable.tendsto_atTop_zero.norm
    have hcomp := hsum.comp (tendsto_atTop_mono (fun i ↦ (by lia : i ≤ j + 2 * i)) tendsto_id)
    simpa [funext hu, Function.comp_def] using hcomp
  have hrec (i : ℕ) : (((j + 2 * i : ℕ) : ℝ) + 1) * ((j + 2 * i : ℕ) + 2) * u (i + 1) =
      4 * ‖((m + (j + 2 * i : ℕ)) * (m + (j + 2 * i : ℕ) + 1) - lam : ℂ)‖ * u i := by
    rw [hu, hu, mul_add 2 i 1, mul_one, ← add_assoc, pow_add 2 (j + 2 * i) 2]
    linear_combination 4 * 2 ^ (j + 2 * i) *
      norm_factorCoeff_add_two_of_zero (m := m) (lam := lam) j (j + 2 * i)
  have hpos (i : ℕ) : 0 < u i := by
    induction i with
    | zero =>
      rw [hu]
      interval_cases j <;> simp
    | succ i ih =>
      have hM := norm_pos_iff.2 (sub_ne_zero.2 (hne (j + 2 * i)).symm)
      exact pos_of_mul_pos_right ((by positivity : (0 : ℝ) < _).trans_eq (hrec i).symm)
        (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖lam‖ + 1)
  have hmono (i : ℕ) (hi : N ≤ i) : u i ≤ u (i + 1) := by
    refine le_of_mul_le_mul_left (le_of_le_of_eq ?_ (hrec i).symm)
      (by positivity : (0 : ℝ) < ((j + 2 * i : ℕ) + 1) * ((j + 2 * i : ℕ) + 2))
    refine mul_le_mul_of_nonneg_right ?_ (hpos i).le
    have hk : 2 * ‖lam‖ + 1 ≤ (j + 2 * i : ℕ) := hN.trans (by exact_mod_cast (by lia))
    generalize j + 2 * i = k at hk ⊢
    have hM : ‖((m + k) * (m + k + 1) : ℂ)‖ = ((m : ℝ) + k) * (m + k + 1) := by
      exact_mod_cast Complex.norm_natCast ((m + k) * (m + k + 1))
    have hsub := norm_sub_norm_le ((m + k) * (m + k + 1) : ℂ) lam
    rw [hM] at hsub
    have := norm_nonneg lam
    nlinarith [m.cast_nonneg (α := ℝ), mul_nonneg m.cast_nonneg (k.cast_nonneg (α := ℝ))]
  exact (hpos N).not_ge (ge_of_tendsto hlim (eventually_atTop.2 ⟨N, fun i hi ↦
    monotoneOn_nat_Ici_of_le_succ hmono self_mem_Ici hi hi⟩))

/-- **The spectrum for `γ² = 0`** consists of the numbers `n (n + 1)` with `n ≥ m`, here written
with `n = m + k`. -/
theorem spheroidalSpectrum_zero (m : ℕ) :
    spheroidalSpectrum m 0 = range fun k : ℕ ↦ ((m + k) * (m + k + 1) : ℝ) := by
  ext lam
  rw [mem_spheroidalSpectrum_iff_differentiable_factorSeries, Complex.ofReal_zero]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨k, hk⟩ := exists_eq_of_differentiable_factorSeries_zero hj h
    exact ⟨k, by exact_mod_cast hk.symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n % 2, Nat.mod_lt _ two_pos, ?_⟩
    have h : factorSeries m ((m + n) * (m + n + 1)) 0 (n % 2) = fun z ↦
        ∑ k ∈ Finset.range (n + 1), factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) k * z ^ k := by
      funext z
      rw [factorSeries_def, tsum_eq_sum fun k hk ↦ ?_]
      rw [factorCoeff_eq_zero_of_lt (by simpa using hk), zero_mul]
    push_cast
    rw [h]
    fun_prop

end TauCeti
