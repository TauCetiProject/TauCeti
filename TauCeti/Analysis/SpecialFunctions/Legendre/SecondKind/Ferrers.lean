/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Ferrers function of the second kind

The even and odd functions `Complex.ferrersW₁` and `Complex.ferrersW₂` give a representation
of `Complex.ferrersQ` on the doubly cut plane that needs no division by the sine of the
order times π. In particular it works at integer orders. The variable enters the Gauss
function through its square, so the Gauss cut pulls back to the two rays outside `(-1, 1)`.

We prove joint analyticity away from the parameter poles, conjugation symmetry and the
initial values at zero for use in comparing solutions of the associated Legendre equation.
At a negative integral sum of degree and order the definitions use the totalized values
of Gamma at its poles and have no prescribed classical meaning.

Both components, and hence `Complex.ferrersQ`, solve the associated Legendre equation
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0` (DLMF 14.2.2). The substitution
`w = (1 - z²)^{-μ/2} v` turns it into `(1 - z²) v'' - 2 (1 - μ) z v' + (ν + μ) (ν - μ + 1) v = 0`,
and with the variable `t = z²` this becomes Gauss's hypergeometric equation (DLMF 15.10.1) with
`c = 1/2` for `v(z) = u(z²)` and with `c = 3/2` for `v(z) = z u(z²)`.

## Main results

* `TauCeti.legendreEquation_of_hypergeometricEquation_sq`,
  `TauCeti.legendreEquation_of_hypergeometricEquation_sq_odd`: if `u` solves the hypergeometric
  equation with the parameters of the even, respectively odd, component at `z²`, then
  `(1 - z²)^{-μ/2} u(z²)`, respectively `z (1 - z²)^{-μ/2} u(z²)`, solves the associated Legendre
  equation at `z`.
* `Complex.ferrersW₁_legendreEquation`, `Complex.ferrersW₂_legendreEquation`,
  `Complex.ferrersQ_legendreEquation`: the even and odd components and the Ferrers function of the
  second kind solve the associated Legendre equation on the doubly cut plane; on the rays
  `(-∞, -1]` and `[1, ∞)`, where they vanish with their derivatives, the identity holds trivially.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5 §15.2, (15.10)–(15.12).
* NIST Digital Library of Mathematical Functions, [14.2.2](https://dlmf.nist.gov/14.2),
  [14.3.12–14.3.14](https://dlmf.nist.gov/14.3), [14.5.3–14.5.4](https://dlmf.nist.gov/14.5) and
  [15.10.1](https://dlmf.nist.gov/15.10).
-/

public section

open scoped ComplexConjugate Real

namespace Complex

/-- Even component of the Ferrers functions (DLMF 14.3.13). -/
noncomputable def ferrersW₁ (ν μ z : ℂ) : ℂ :=
  2 ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) * (Gamma (ν / 2 - μ / 2 + 1))⁻¹ *
    (1 - z ^ 2) ^ (-μ / 2) *
    regularizedGaussHypergeometric (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (z ^ 2)

theorem ferrersW₁_def (ν μ z : ℂ) :
    ferrersW₁ ν μ z =
      2 ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) * (Gamma (ν / 2 - μ / 2 + 1))⁻¹ *
        (1 - z ^ 2) ^ (-μ / 2) *
        regularizedGaussHypergeometric (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (z ^ 2) :=
  (rfl)

/-- Odd component of the Ferrers functions (DLMF 14.3.14). -/
noncomputable def ferrersW₂ (ν μ z : ℂ) : ℂ :=
  2 ^ μ * Gamma (ν / 2 + μ / 2 + 1) * (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * z *
    (1 - z ^ 2) ^ (-μ / 2) *
    regularizedGaussHypergeometric (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2) (z ^ 2)

theorem ferrersW₂_def (ν μ z : ℂ) :
    ferrersW₂ ν μ z =
      2 ^ μ * Gamma (ν / 2 + μ / 2 + 1) * (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * z *
        (1 - z ^ 2) ^ (-μ / 2) *
        regularizedGaussHypergeometric (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1)
          (3 / 2) (z ^ 2) :=
  (rfl)

/-- The Ferrers function of the second kind of degree `ν` and order `μ` (DLMF 14.3.12),
on the doubly cut plane for `ν + μ` outside the negative integers. -/
noncomputable def ferrersQ (ν μ z : ℂ) : ℂ :=
  -(π / 2 : ℂ) * sin ((ν + μ) * π / 2) * ferrersW₁ ν μ z +
    (π / 2 : ℂ) * cos ((ν + μ) * π / 2) * ferrersW₂ ν μ z

theorem ferrersQ_def (ν μ z : ℂ) :
    ferrersQ ν μ z =
      -(π / 2 : ℂ) * sin ((ν + μ) * π / 2) * ferrersW₁ ν μ z +
        (π / 2 : ℂ) * cos ((ν + μ) * π / 2) * ferrersW₂ ν μ z := (rfl)

@[simp] theorem ferrersW₁_neg (ν μ z : ℂ) : ferrersW₁ ν μ (-z) = ferrersW₁ ν μ z := by
  simp only [ferrersW₁_def, neg_sq]

@[simp] theorem ferrersW₂_neg (ν μ z : ℂ) : ferrersW₂ ν μ (-z) = -ferrersW₂ ν μ z := by
  simp only [ferrersW₂_def, neg_sq, mul_neg, neg_mul]

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private theorem analyticAt_ferrersCoeff {ν μ : ℂ} (z s t : ℂ)
    (h : ∀ n : ℕ, ν / 2 + μ / 2 + s ≠ -n) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => 2 ^ p.2.1 * Gamma (p.1 / 2 + p.2.1 / 2 + s) *
      (Gamma (p.1 / 2 - p.2.1 / 2 + t))⁻¹) (ν, μ, z) := by
  refine (AnalyticAt.mul ?_ ?_).mul ?_
  · exact AnalyticAt.cpow analyticAt_const (by fun_prop) (by simp)
  · exact (analyticAt_Gamma h).comp_of_eq (by fun_prop) rfl
  · exact (differentiable_one_div_Gamma.analyticAt (ν / 2 - μ / 2 + t)).comp_of_eq
      (x := (ν, μ, z)) (f := fun p : ℂ × ℂ × ℂ => p.1 / 2 - p.2.1 / 2 + t)
      (by fun_prop) rfl

/-- Joint analyticity of the even component away from the poles of its numerator. -/
theorem analyticAt_ferrersW₁ {ν μ z : ℂ}
    (h : ∀ n : ℕ, ν / 2 + μ / 2 + 1 / 2 ≠ -n)
    (hz : 1 - z ^ 2 ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => ferrersW₁ p.1 p.2.1 p.2.2) (ν, μ, z) := by
  simp only [ferrersW₁_def]
  refine ((analyticAt_ferrersCoeff z (1 / 2) 1 h).mul ?_).mul ?_
  · exact AnalyticAt.cpow (by fun_prop) (by fun_prop) hz
  · exact (analyticAt_regularizedGaussHypergeometric
      (x := (-ν / 2 - μ / 2, ν / 2 - μ / 2 + 1 / 2, 1 / 2, z ^ 2)) hz).comp_of_eq
        (f := fun p : ℂ × ℂ × ℂ =>
          (-p.1 / 2 - p.2.1 / 2, p.1 / 2 - p.2.1 / 2 + 1 / 2, 1 / 2, p.2.2 ^ 2))
        (by fun_prop) rfl

/-- Joint analyticity of the odd component away from the poles of its numerator. -/
theorem analyticAt_ferrersW₂ {ν μ z : ℂ}
    (h : ∀ n : ℕ, ν / 2 + μ / 2 + 1 ≠ -n)
    (hz : 1 - z ^ 2 ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => ferrersW₂ p.1 p.2.1 p.2.2) (ν, μ, z) := by
  simp only [ferrersW₂_def]
  refine (((analyticAt_ferrersCoeff z 1 (1 / 2) h).mul (by fun_prop)).mul ?_).mul ?_
  · exact AnalyticAt.cpow (by fun_prop) (by fun_prop) hz
  · exact (analyticAt_regularizedGaussHypergeometric
      (x := (1 / 2 - ν / 2 - μ / 2, ν / 2 - μ / 2 + 1, 3 / 2, z ^ 2)) hz).comp_of_eq
        (f := fun p : ℂ × ℂ × ℂ =>
          (1 / 2 - p.1 / 2 - p.2.1 / 2, p.1 / 2 - p.2.1 / 2 + 1, 3 / 2, p.2.2 ^ 2))
        (by fun_prop) rfl

/-- Joint holomorphy of the Ferrers function of the second kind on the doubly cut plane
when the sum of the degree and order is not a negative integer. -/
theorem analyticAt_ferrersQ {ν μ z : ℂ} (h : ∀ n : ℕ, ν + μ ≠ -(n + 1))
    (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => ferrersQ p.1 p.2.1 p.2.2) (ν, μ, z) := by
  have hz := one_sub_sq_mem_slitPlane_iff.2 ⟨hz₁, hz₂⟩
  have h₁ : ∀ n : ℕ, ν / 2 + μ / 2 + 1 / 2 ≠ -n := by
    intro n hn
    apply h (2 * n)
    push_cast
    linear_combination 2 * hn
  have h₂ : ∀ n : ℕ, ν / 2 + μ / 2 + 1 ≠ -n := by
    intro n hn
    apply h (2 * n + 1)
    push_cast
    linear_combination 2 * hn
  simp only [ferrersQ_def]
  exact (AnalyticAt.mul (by fun_prop) (analyticAt_ferrersW₁ h₁ hz)).add
    (AnalyticAt.mul (by fun_prop) (analyticAt_ferrersW₂ h₂ hz))

private theorem analyticAt_ferrersFactor (μ a b c : ℂ) {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) :
    AnalyticAt ℂ (fun w : ℂ => (1 - w ^ 2) ^ (-μ / 2) *
      regularizedGaussHypergeometric a b c (w ^ 2)) z := by
  refine AnalyticAt.mul (AnalyticAt.cpow (by fun_prop) analyticAt_const hz) ?_
  exact (analyticOnNhd_regularizedGaussHypergeometric a b c _ hz).comp
    (f := fun w : ℂ => w ^ 2) (by fun_prop)

/-- The even component is holomorphic in the variable on the doubly cut plane. -/
theorem analyticOnNhd_ferrersW₁ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersW₁ ν μ) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := by
  intro z hz
  have hs := one_sub_sq_mem_slitPlane_iff.2 hz
  unfold ferrersW₁
  simp only [mul_assoc _ ((1 - _ ^ 2 : ℂ) ^ (-μ / 2))]
  exact analyticAt_const.mul (analyticAt_ferrersFactor μ _ _ _ hs)

/-- The odd component is holomorphic in the variable on the doubly cut plane. -/
theorem analyticOnNhd_ferrersW₂ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersW₂ ν μ) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := by
  intro z hz
  have hs := one_sub_sq_mem_slitPlane_iff.2 hz
  unfold ferrersW₂
  simp only [mul_assoc _ ((1 - _ ^ 2 : ℂ) ^ (-μ / 2))]
  exact (analyticAt_const.mul analyticAt_id).mul (analyticAt_ferrersFactor μ _ _ _ hs)

/-- Holomorphy in the variable also holds for the totalized values at parameter poles. -/
theorem analyticOnNhd_ferrersQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersQ ν μ) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := by
  intro z hz
  unfold ferrersQ
  exact (analyticAt_const.mul (analyticOnNhd_ferrersW₁ ν μ z hz)).add
    (analyticAt_const.mul (analyticOnNhd_ferrersW₂ ν μ z hz))

/-- Conjugation symmetry of the second-kind Ferrers function including its zero extension. -/
theorem ferrersQ_conj (ν μ z : ℂ) :
    ferrersQ (conj ν) (conj μ) (conj z) = conj (ferrersQ ν μ z) := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  case neg =>
    have hz' : 1 - conj z ^ 2 ∉ slitPlane := by
      simpa using (mt conj_mem_slitPlane.mp hz)
    simp [ferrersQ_def, ferrersW₁_def, ferrersW₂_def, hz, hz']
  have hp : conj ((1 - z ^ 2) ^ (-μ / 2)) = (1 - conj z ^ 2) ^ (-conj μ / 2) := by
    simpa [map_div₀, map_ofNat] using (conj_cpow _ (conj (-μ / 2)) (slitPlane_arg_ne_pi hz)).symm
  have ht := (TauCeti.ofNat_cpow_conj 2 μ).symm
  simp only [ferrersQ_def, ferrersW₁_def, ferrersW₂_def, map_add, map_mul, map_neg, map_inv₀,
    ← Gamma_conj, ← regularizedGaussHypergeometric_conj, ← sin_conj, ← cos_conj,
    map_sub, map_div₀, map_pow, map_one, map_ofNat, conj_ofReal, hp, ht]

/-- The totalized Ferrers function of the second kind is real for real arguments. -/
@[simp] theorem ferrersQ_ofReal_im (ν μ x : ℝ) : (ferrersQ ν μ x).im = 0 :=
  conj_eq_iff_im.1 (by simpa using (ferrersQ_conj ν μ x).symm)

/-! ### Initial values -/

/-- Value of the even component at the ordinary point zero. -/
@[simp] theorem ferrersW₁_zero (ν μ : ℂ) :
    ferrersW₁ ν μ 0 = 2 ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) *
      (Gamma (ν / 2 - μ / 2 + 1))⁻¹ * (Gamma (1 / 2))⁻¹ := by
  simp [ferrersW₁_def]

@[simp] theorem ferrersW₂_zero (ν μ : ℂ) : ferrersW₂ ν μ 0 = 0 :=
  Function.Odd.map_zero (ferrersW₂_neg ν μ)

@[simp] theorem deriv_ferrersW₁_zero (ν μ : ℂ) : deriv (ferrersW₁ ν μ) 0 = 0 :=
  Function.Even.deriv_zero (ferrersW₁_neg ν μ)

/-- Slope of the odd component at zero. -/
@[simp] theorem deriv_ferrersW₂_zero (ν μ : ℂ) :
    deriv (ferrersW₂ ν μ) 0 = 2 ^ μ * Gamma (ν / 2 + μ / 2 + 1) *
      (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * (Gamma (3 / 2))⁻¹ := by
  have hf := (analyticAt_ferrersFactor μ (1 / 2 - ν / 2 - μ / 2)
    (ν / 2 - μ / 2 + 1) (3 / 2) (z := 0) (by simp)).differentiableAt
  unfold ferrersW₂
  simp only [mul_assoc _ ((1 - _ ^ 2 : ℂ) ^ (-μ / 2))]
  rw [deriv_fun_mul (by fun_prop) hf]
  simp

/-- Value of the Ferrers function of the second kind at zero (DLMF 14.5.3). -/
theorem ferrersQ_zero (ν μ : ℂ) :
    ferrersQ ν μ 0 = -(π / 2 : ℂ) * sin ((ν + μ) * π / 2) *
      (2 ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) *
        (Gamma (ν / 2 - μ / 2 + 1))⁻¹ * (Gamma (1 / 2))⁻¹) := by
  simp [ferrersQ_def]

/-- Slope of the Ferrers function of the second kind at zero (DLMF 14.5.4). -/
theorem deriv_ferrersQ_zero (ν μ : ℂ) :
    deriv (ferrersQ ν μ) 0 = (π / 2 : ℂ) * cos ((ν + μ) * π / 2) *
      (2 ^ μ * Gamma (ν / 2 + μ / 2 + 1) *
        (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * (Gamma (3 / 2))⁻¹) := by
  have h₁ := (analyticOnNhd_ferrersW₁ ν μ 0 (by simp)).differentiableAt
  have h₂ := (analyticOnNhd_ferrersW₂ ν μ 0 (by simp)).differentiableAt
  unfold ferrersQ
  rw [deriv_fun_add (h₁.const_mul _) (h₂.const_mul _),
    deriv_const_mul _ h₁, deriv_const_mul _ h₂]
  simp

end Complex

/-! ### The associated Legendre equation -/

namespace TauCeti

open Complex Filter
open scoped Topology ComplexOrder

/-- The substitution `w = (1 - z²)^{-μ/2} v` turns the associated Legendre operator of degree `ν`
and order `μ` into `(1 - z²)^{-μ/2}` times the Gegenbauer-type operator
`(1 - z²) v'' - 2 (1 - μ) z v' + (ν + μ) (ν - μ + 1) v`, at every point of the doubly cut plane
where `v` is analytic. -/
private theorem legendreEquation_one_sub_sq_cpow_mul {ν μ z : ℂ} {v : ℂ → ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) (hv : AnalyticAt ℂ v z) :
    let w : ℂ → ℂ := fun y => (1 - y ^ 2) ^ (-μ / 2) * v y
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
        (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z =
      (1 - z ^ 2) ^ (-μ / 2) * ((1 - z ^ 2) * deriv^[2] v z - 2 * (1 - μ) * z * deriv v z +
        (ν + μ) * (ν - μ + 1) * v z) := by
  intro w
  have hz₀ : 1 - z ^ 2 ≠ 0 := slitPlane_ne_zero hz
  set q : ℂ → ℂ := fun y => (1 - y ^ 2) ^ (-μ / 2)
  -- The prefactor `q` has the logarithmic derivative `μ y / (1 - y²)` near `z`.
  have hq : ∀ᶠ y in 𝓝 z, HasDerivAt q (q y * (μ * y / (1 - y ^ 2))) y := by
    filter_upwards [(by fun_prop : Continuous fun y : ℂ => 1 - y ^ 2).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds hz)] with y hy
    refine (((hasDerivAt_pow 2 y).const_sub 1).cpow_const hy).congr_deriv ?_
    rw [cpow_sub _ _ (slitPlane_ne_zero hy), cpow_one]
    simp only [q]
    field_simp [slitPlane_ne_zero hy]
    ring
  have hℓ : HasDerivAt (fun y : ℂ => μ * y / (1 - y ^ 2))
      (μ * (1 + z ^ 2) / (1 - z ^ 2) ^ 2) z := by
    refine (((hasDerivAt_id' z).const_mul μ).fun_div ((hasDerivAt_pow 2 z).const_sub 1)
      hz₀).congr_deriv ?_
    field_simp
    ring
  -- The product rule for `w = q v`, once near `z` and once more at `z`.
  have hev : deriv w =ᶠ[𝓝 z] fun y => q y * (μ * y / (1 - y ^ 2)) * v y + q y * deriv v y := by
    filter_upwards [hq, hv.eventually_analyticAt] with y hqy hvy
    exact (hqy.mul hvy.differentiableAt.hasDerivAt).deriv
  have h2 := (((hq.self_of_nhds.fun_mul hℓ).fun_mul hv.differentiableAt.hasDerivAt).fun_add
    (hq.self_of_nhds.fun_mul hv.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hev
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [h2.deriv, hev.self_of_nhds]
  simp only [w, q]
  field_simp
  ring

/-- On the two real rays `(-∞, -1]` and `[1, ∞)`, where `1 - z²` leaves the slit plane, a function
that vanishes on these rays has vanishing first and second derivatives there (each point is a
limit of other points of the rays), so it satisfies the associated Legendre equation there. -/
private theorem legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane {ν μ z : ℂ}
    {w : ℂ → ℂ} (hw : ∀ y : ℂ, 1 - y ^ 2 ∉ slitPlane → w y = 0) (hz : 1 - z ^ 2 ∉ slitPlane) :
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  -- Every point `y` of the rays is the limit of the points `s y`, `s > 1`, of the rays.
  have hR (y : ℂ) (hy : 1 - y ^ 2 ∉ slitPlane) : ∃ᶠ t in 𝓝[≠] y, 1 - t ^ 2 ∉ slitPlane := by
    have hy₀ : y ≠ 0 := by
      rintro rfl
      exact hy (by simp [one_mem_slitPlane])
    have hlim : Tendsto (fun s : ℝ => (s : ℂ) * y) (𝓝[>] 1) (𝓝[≠] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        simpa using ((continuous_ofReal.mul continuous_const).tendsto (1 : ℝ) (f := fun s : ℝ =>
          (s : ℂ) * y))
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
        intro h
        apply hy₀
        have : ((s : ℂ) - 1) * y = 0 := by linear_combination Set.mem_singleton_iff.1 h
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by exact_mod_cast hs.ne'))
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [mem_slitPlane_iff_not_le_zero, not_not] at hy ⊢
    have h1 : ((1 - s ^ 2 : ℝ) : ℂ) ≤ 0 := by
      exact_mod_cast (by nlinarith : (1 : ℝ) - s ^ 2 ≤ 0)
    have h2 : ((s ^ 2 : ℝ) : ℂ) * (1 - y ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast sq_nonneg s) hy
    convert add_nonpos h1 h2 using 1
    push_cast
    ring
  have h1 (y : ℂ) (hy : 1 - y ^ 2 ∉ slitPlane) : deriv w y = 0 :=
    deriv_zero_of_frequently_const (c := 0) ((hR y hy).mono fun t ht => hw t ht)
  have h2 : deriv (deriv w) z = 0 :=
    deriv_zero_of_frequently_const (c := 0) ((hR z hz).mono fun t ht => h1 t ht)
  rw [Function.iterate_succ_apply, Function.iterate_one, h2, h1 z hz, hw z hz]
  ring

/-- **The associated Legendre equation from the hypergeometric equation in `z²`**, even case
(DLMF 14.3.13, 15.10.1). Let `1 - z²` lie in the slit plane, and let `u` be analytic at `t = z²`
and solve the hypergeometric equation `t (1 - t) u'' + (c - (a + b + 1) t) u' - a b u = 0` there,
with `a = -ν/2 - μ/2`, `b = ν/2 - μ/2 + 1/2` and `c = 1/2`. Then
`w(z) = (1 - z²)^{-μ/2} u(z²)` solves the associated Legendre equation
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0` at `z`. -/
theorem legendreEquation_of_hypergeometricEquation_sq {ν μ z : ℂ} {u : ℂ → ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) (hu : AnalyticAt ℂ u (z ^ 2))
    (h : z ^ 2 * (1 - z ^ 2) * deriv^[2] u (z ^ 2) +
        (1 / 2 - (-ν / 2 - μ / 2 + (ν / 2 - μ / 2 + 1 / 2) + 1) * z ^ 2) * deriv u (z ^ 2) -
        (-ν / 2 - μ / 2) * (ν / 2 - μ / 2 + 1 / 2) * u (z ^ 2) = 0) :
    let w : ℂ → ℂ := fun y => (1 - y ^ 2) ^ (-μ / 2) * u (y ^ 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  have hv : AnalyticAt ℂ (fun y => u (y ^ 2)) z := hu.comp_of_eq (by fun_prop) rfl
  refine (legendreEquation_one_sub_sq_cpow_mul (ν := ν) hz hv).trans ?_
  -- The chain rule for `v(y) = u(y²)`: `v' = 2 y u'(y²)` and `v'' = 4 y² u''(y²) + 2 u'(y²)`.
  have hsq : AnalyticAt ℂ (fun y : ℂ => y ^ 2) z := by fun_prop
  have h1 := (analyticAt_const (v := (1 : ℂ))).deriv_mul_comp_eventuallyEq hsq hu
  have h2 := (analyticAt_const (v := (1 : ℂ))).hasDerivAt_deriv_mul_comp hsq hu
  have hd : deriv (fun y : ℂ => y ^ 2) = fun y => 2 * y := funext fun y => by simp
  simp only [one_mul, zero_mul, zero_add, mul_zero, deriv_const', hd, deriv_const_mul_id'] at h1 h2
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at h ⊢
  rw [h2.deriv, h1.self_of_nhds]
  linear_combination 4 * (1 - z ^ 2) ^ (-μ / 2) * h

/-- **The associated Legendre equation from the hypergeometric equation in `z²`**, odd case
(DLMF 14.3.14, 15.10.1). Let `1 - z²` lie in the slit plane, and let `u` be analytic at `t = z²`
and solve the hypergeometric equation `t (1 - t) u'' + (c - (a + b + 1) t) u' - a b u = 0` there,
with `a = 1/2 - ν/2 - μ/2`, `b = ν/2 - μ/2 + 1` and `c = 3/2`. Then
`w(z) = z (1 - z²)^{-μ/2} u(z²)` solves the associated Legendre equation
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0` at `z`. -/
theorem legendreEquation_of_hypergeometricEquation_sq_odd {ν μ z : ℂ} {u : ℂ → ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) (hu : AnalyticAt ℂ u (z ^ 2))
    (h : z ^ 2 * (1 - z ^ 2) * deriv^[2] u (z ^ 2) +
        (3 / 2 - (1 / 2 - ν / 2 - μ / 2 + (ν / 2 - μ / 2 + 1) + 1) * z ^ 2) * deriv u (z ^ 2) -
        (1 / 2 - ν / 2 - μ / 2) * (ν / 2 - μ / 2 + 1) * u (z ^ 2) = 0) :
    let w : ℂ → ℂ := fun y => y * (1 - y ^ 2) ^ (-μ / 2) * u (y ^ 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  have hv : AnalyticAt ℂ (fun y => y * u (y ^ 2)) z :=
    analyticAt_id.mul (hu.comp_of_eq (by fun_prop) rfl)
  have hw : (fun y : ℂ => y * (1 - y ^ 2) ^ (-μ / 2) * u (y ^ 2)) =
      fun y => (1 - y ^ 2) ^ (-μ / 2) * (y * u (y ^ 2)) := funext fun y => by ring
  rw [hw]
  refine (legendreEquation_one_sub_sq_cpow_mul (ν := ν) hz hv).trans ?_
  -- The chain rule for `v(y) = y u(y²)`: `v' = u(y²) + 2 y² u'(y²)` and
  -- `v'' = 4 y³ u''(y²) + 6 y u'(y²)`.
  have hsq : AnalyticAt ℂ (fun y : ℂ => y ^ 2) z := by fun_prop
  have hid : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
  have h1 := hid.deriv_mul_comp_eventuallyEq hsq hu
  have h2 := hid.hasDerivAt_deriv_mul_comp hsq hu
  have hd : deriv (fun y : ℂ => y ^ 2) = fun y => 2 * y := funext fun y => by simp
  simp only [one_mul, mul_one, deriv_id'', deriv_const', hd, deriv_const_mul_id'] at h1 h2
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at h ⊢
  rw [h2.deriv, h1.self_of_nhds]
  linear_combination 4 * z * (1 - z ^ 2) ^ (-μ / 2) * h

end TauCeti

namespace Complex

/-- On the real rays `(-∞, -1]` and `[1, ∞)`, where `1 - z²` leaves the slit plane, the even
component takes the value `0` of the zero extension of `𝐅`. -/
@[simp] theorem ferrersW₁_of_one_sub_sq_notMem_slitPlane (ν μ : ℂ) {z : ℂ}
    (hz : 1 - z ^ 2 ∉ slitPlane) : ferrersW₁ ν μ z = 0 := by
  simp [ferrersW₁_def, hz]

/-- On the real rays `(-∞, -1]` and `[1, ∞)`, where `1 - z²` leaves the slit plane, the odd
component takes the value `0` of the zero extension of `𝐅`. -/
@[simp] theorem ferrersW₂_of_one_sub_sq_notMem_slitPlane (ν μ : ℂ) {z : ℂ}
    (hz : 1 - z ^ 2 ∉ slitPlane) : ferrersW₂ ν μ z = 0 := by
  simp [ferrersW₂_def, hz]

/-- On the real rays `(-∞, -1]` and `[1, ∞)`, where `1 - z²` leaves the slit plane, the Ferrers
function of the second kind takes the value `0` of the zero extension of `𝐅`. -/
@[simp] theorem ferrersQ_of_one_sub_sq_notMem_slitPlane (ν μ : ℂ) {z : ℂ}
    (hz : 1 - z ^ 2 ∉ slitPlane) : ferrersQ ν μ z = 0 := by
  simp [ferrersQ_def, hz]

/-- **The associated Legendre equation** for the even component (DLMF 14.3.13, 14.2.2): on the
doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, `w = ferrersW₁ ν μ` solves
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`, for all complex `ν`, `μ`. On the
rays `(-∞, -1]` and `[1, ∞)`, `w`, `deriv w` and `deriv^[2] w` all vanish, so the identity holds at
every `z`; these values do not assert complex differentiability on the rays. -/
theorem ferrersW₁_legendreEquation (ν μ z : ℂ) :
    (1 - z ^ 2) * deriv^[2] (ferrersW₁ ν μ) z - 2 * z * deriv (ferrersW₁ ν μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * ferrersW₁ ν μ z = 0 := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  swap
  · exact TauCeti.legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane
      (fun _ hy => ferrersW₁_of_one_sub_sq_notMem_slitPlane ν μ hy) hz
  have ht : z ^ 2 ∈ {t : ℂ | 1 - t ∈ slitPlane} := hz
  have key := TauCeti.legendreEquation_of_hypergeometricEquation_sq (ν := ν) (μ := μ) hz
    (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ ht)
    (regularizedGaussHypergeometric_hypergeometricEquation _ _ _ hz)
  set C := 2 ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) * (Gamma (ν / 2 - μ / 2 + 1))⁻¹
  have hW : ferrersW₁ ν μ = fun y => C * ((1 - y ^ 2) ^ (-μ / 2) *
      regularizedGaussHypergeometric (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (y ^ 2)) :=
    funext fun y => by rw [ferrersW₁_def, mul_assoc]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at key ⊢
  rw [hW, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination C * key

/-- **The associated Legendre equation** for the odd component (DLMF 14.3.14, 14.2.2): on the
doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, `w = ferrersW₂ ν μ` solves
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`, for all complex `ν`, `μ`. On the
rays `(-∞, -1]` and `[1, ∞)`, `w`, `deriv w` and `deriv^[2] w` all vanish, so the identity holds at
every `z`; these values do not assert complex differentiability on the rays. -/
theorem ferrersW₂_legendreEquation (ν μ z : ℂ) :
    (1 - z ^ 2) * deriv^[2] (ferrersW₂ ν μ) z - 2 * z * deriv (ferrersW₂ ν μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * ferrersW₂ ν μ z = 0 := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  swap
  · exact TauCeti.legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane
      (fun _ hy => ferrersW₂_of_one_sub_sq_notMem_slitPlane ν μ hy) hz
  have ht : z ^ 2 ∈ {t : ℂ | 1 - t ∈ slitPlane} := hz
  have key := TauCeti.legendreEquation_of_hypergeometricEquation_sq_odd (ν := ν) (μ := μ) hz
    (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ ht)
    (regularizedGaussHypergeometric_hypergeometricEquation _ _ _ hz)
  set C := 2 ^ μ * Gamma (ν / 2 + μ / 2 + 1) * (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹
  have hW : ferrersW₂ ν μ = fun y => C * (y * (1 - y ^ 2) ^ (-μ / 2) *
      regularizedGaussHypergeometric (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2)
        (y ^ 2)) :=
    funext fun y => by rw [ferrersW₂_def]; ring
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at key ⊢
  rw [hW, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination C * key

/-- **The associated Legendre equation** for the Ferrers function of the second kind (DLMF 14.2.2;
Olver, Ch. 5 (12.02) and §15.2): on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`,
`w = ferrersQ ν μ` solves `(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`, for all
complex `ν`, `μ`, including the junk values where `ν + μ` is a negative integer. The equation
depends on `μ` only through `μ²`, so `ferrersQ ν (-μ)` solves the same equation. On the rays
`(-∞, -1]` and `[1, ∞)`, `w`, `deriv w` and `deriv^[2] w` all vanish, so the identity holds at
every `z`; these values do not assert complex differentiability on the rays. -/
theorem ferrersQ_legendreEquation (ν μ z : ℂ) :
    (1 - z ^ 2) * deriv^[2] (ferrersQ ν μ) z - 2 * z * deriv (ferrersQ ν μ) z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * ferrersQ ν μ z = 0 := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  swap
  · exact TauCeti.legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane
      (fun _ hy => ferrersQ_of_one_sub_sq_notMem_slitPlane ν μ hy) hz
  have hD := one_sub_sq_mem_slitPlane_iff.1 hz
  -- `ferrersQ` is a constant-coefficient combination of the two components.
  have key := TauCeti.deriv_deriv_linearCombination_eq_zero
    (analyticOnNhd_ferrersW₁ ν μ z hD).contDiffAt (analyticOnNhd_ferrersW₂ ν μ z hD).contDiffAt
    (A := 1 - z ^ 2) (B := -2 * z) (C := ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2))
    (by linear_combination ferrersW₁_legendreEquation ν μ z)
    (by linear_combination ferrersW₂_legendreEquation ν μ z)
    (-(π / 2 : ℂ) * sin ((ν + μ) * π / 2)) ((π / 2 : ℂ) * cos ((ν + μ) * π / 2))
  rw [show ferrersQ ν μ = _ from funext (ferrersQ_def ν μ)]
  linear_combination key

end Complex
