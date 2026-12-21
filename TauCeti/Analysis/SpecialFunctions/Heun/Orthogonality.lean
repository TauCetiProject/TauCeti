/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Heun.Function
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Beta.Abelian
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Lagrange identity for Heun's equation and orthogonality on `[0, 1]`

With `ε = α + β + 1 - γ - δ`, Heun's equation with accessory parameter `q` is the eigenvalue
equation `D w = q w` of Heun's operator `TauCeti.heunOperator`

`D w = z (z - 1) (z - a) w'' + (γ (z - 1) (z - a) + δ z (z - a) + ε z (z - 1)) w' + αβ z w`.

On `(0, 1)`, with `p(t) = t ^ γ (1 - t) ^ δ (a - t) ^ ε` and
`ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`, it satisfies the Lagrange identity
`(p (g f' - g' f))' = ρ (g D f - f D g)`, a case of `HasDerivAt.mul_wronskian`; integrated over a
segment it is Green's identity `∫ ρ (g D f - f D g) = [p (g f' - g' f)]`. If `f` and `g`
solve the equation for `q ≠ q'` and are analytic on `[0, 1]`, including the singular points `0` and
`1`, then for `Re γ > 0` and `Re δ > 0` the function `p (g f' - g' f)` vanishes at both endpoints,
and integration gives `(q - q') ∫₀¹ ρ f g = 0`.

For `1 < ‖a‖` this applies to the local solutions `Hl(a, q; α, β, γ, δ; ·)` at `0` that are also
analytic at `1`, the Heun functions relative to `{0, 1}`.

## Main results

* `TauCeti.hasDerivAt_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian`: the Lagrange
  identity.
* `TauCeti.heun_green_identity`, `TauCeti.heun_green_identity_Icc`: Green's identity
  `∫ ρ (g D f - f D g) = [p (g f' - g' f)]` on a segment, and its case `∫₀¹ ρ (g D f - f D g) = 0`
  for `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`.
* `TauCeti.integral_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_mul_eq_zero`: solutions
  analytic on `[0, 1]` with distinct accessory parameters are orthogonal.
* `TauCeti.IsHeunEigenvalue01.exists_isHeunSolutionOn_Ioo`: for `1 < ‖a‖`, a Heun function
  relative to `{0, 1}` agrees almost everywhere on `[0, 1]` with a solution on `(0, 1)` analytic at
  every point of `[0, 1]`.
* `TauCeti.heun_orthogonal_Icc`: Heun functions relative to `{0, 1}` with distinct eigenvalues are
  orthogonal on `[0, 1]`.

## Implementation notes

The weight has the factor `(a - t) ^ (ε - 1)` with the principal power, where DLMF 31.9.2 has
`(t - a) ^ (ε - 1)`. For `a ∉ [0, 1]` the branch does not matter for the orthogonality: for real
`a < 0` the base `a - t` lies on the branch cut for all `t ∈ [0, 1]`, and the power is still smooth
in the real variable `t`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §5.2, (5.2.1)–(5.2.12), pp. 60–61.
* *NIST Digital Library of Mathematical Functions*, §31.4 and 31.9.1–31.9.2.
-/

public section

open Complex Metric MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

variable {a q q' α β γ δ : ℂ}

/-! ### The Lagrange identity -/

/-- **The Lagrange identity** for Heun's equation. Let
`D w = t (t - 1) (t - a) w'' + (γ (t - 1) (t - a) + δ t (t - a) + ε t (t - 1)) w' + αβ t w`,
`p(t) = t ^ γ (1 - t) ^ δ (a - t) ^ ε` and
`ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`. At a real `t` different from `0`, `1`
and `a` at which the complex-valued functions `f` and `g` of a real variable are twice
differentiable, `(p (g f' - g' f))' = ρ (g D f - f D g)`. The functions `f'` and `g'` need to be the
derivatives of `f` and `g` only at `t`. -/
theorem hasDerivAt_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian
    {f g f' g' : ℝ → ℂ} {f'' g'' : ℂ} {t : ℝ}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (hat : a ≠ t) (hf : HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' t)
    (hg : HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g'' t) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - x) ^ δ * (a - x) ^ heunEps α β γ δ *
        (g x * f' x - g' x * f x))
      ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) *
        (g t * (t * (t - 1) * (t - a) * f'' +
            (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) * f' t +
            α * β * t * f t) -
          f t * (t * (t - 1) * (t - a) * g'' +
            (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) * g' t +
            α * β * t * g t))) t := by
  have h1' : (1 : ℂ) ≠ t := by exact_mod_cast h1.symm
  refine ((hasDerivAt_ofReal_cpow_mul_const_sub_cpow_mul_const_sub_cpow h0 h1' hat γ δ _
    ).mul_wronskian hg hg' hf hf').congr_deriv ?_
  rw [← mul_cpow_sub_one (ofReal_ne_zero.mpr h0) γ, ← mul_cpow_sub_one (sub_ne_zero.mpr h1') δ,
    ← mul_cpow_sub_one (sub_ne_zero.mpr hat) (heunEps α β γ δ)]
  ring

/-- The Lagrange identity in terms of Heun's operator: at a real point `x` off `0`, `1` and `a`
where `f` and `g` are analytic, `(p (g f' - g' f))' = ρ (g D f - f D g)`. -/
private theorem hasDerivAt_heunBracket {f g : ℂ → ℂ} {x : ℝ}
    (hx : (x : ℂ) ∈ ({0, 1, a}ᶜ : Set ℂ)) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ γ * (1 - t) ^ δ * (a - t) ^ heunEps α β γ δ *
        (g t * deriv f t - deriv g t * f t))
      ((x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) *
        (g x * heunOperator a α β γ δ f x - f x * heunOperator a α β γ δ g x)) x := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  refine (hasDerivAt_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian
    (f := fun t : ℝ ↦ f t) (g := fun t : ℝ ↦ g t) (by exact_mod_cast hx.1)
    (by exact_mod_cast hx.2.1) (Ne.symm hx.2.2) hf.differentiableAt.hasDerivAt.comp_ofReal
    hf.deriv.differentiableAt.hasDerivAt.comp_ofReal hg.differentiableAt.hasDerivAt.comp_ofReal
    hg.deriv.differentiableAt.hasDerivAt.comp_ofReal).congr_deriv ?_
  rw [heunOperator_apply, heunOperator_apply]

/-! ### Green's identity -/

/-- **Green's identity** for Heun's operator `D` on a segment. Let the open real segment between
`x₀` and `x₁` avoid `0`, `1` and `a`, and let `f` and `g` be analytic at its points. If the bracket
`p (g f' - g' f)`, with `p(x) = x ^ γ (1 - x) ^ δ (a - x) ^ ε`, is continuous on the closed segment
and `ρ (g D f - f D g)`, with `ρ(x) = x ^ (γ - 1) (1 - x) ^ (δ - 1) (a - x) ^ (ε - 1)`, is
integrable on it, then the integral of `ρ (g D f - f D g)` from `x₀` to `x₁` is the difference of
the values of the bracket at `x₁` and `x₀`. The ends of the segment may be singular points. -/
theorem heun_green_identity {x₀ x₁ : ℝ} {f g : ℂ → ℂ}
    (hs : ofReal '' uIoo x₀ x₁ ⊆ {0, 1, a}ᶜ) (hfa : ∀ x ∈ uIoo x₀ x₁, AnalyticAt ℂ f x)
    (hga : ∀ x ∈ uIoo x₀ x₁, AnalyticAt ℂ g x)
    (hP : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - x) ^ δ * (a - x) ^ heunEps α β γ δ *
      (g x * deriv f x - deriv g x * f x)) [[x₀, x₁]])
    (hint : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) *
      (a - x) ^ (heunEps α β γ δ - 1) *
        (g x * heunOperator a α β γ δ f x - f x * heunOperator a α β γ δ g x)) volume x₀ x₁) :
    ∫ x in x₀..x₁, (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) *
        (g x * heunOperator a α β γ δ f x - f x * heunOperator a α β γ δ g x) =
      (x₁ : ℂ) ^ γ * (1 - x₁) ^ δ * (a - x₁) ^ heunEps α β γ δ *
          (g x₁ * deriv f x₁ - deriv g x₁ * f x₁) -
        (x₀ : ℂ) ^ γ * (1 - x₀) ^ δ * (a - x₀) ^ heunEps α β γ δ *
          (g x₀ * deriv f x₀ - deriv g x₀ * f x₀) :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right hP (fun x hx ↦
    (hasDerivAt_heunBracket (hs (mem_image_of_mem _ hx)) (hfa x hx) (hga x hx)).hasDerivWithinAt)
    hint

/-- For `a ∉ [0, 1]`, the points of the open real interval `(0, 1)` avoid `0`, `1` and `a`. -/
theorem ofReal_image_Ioo_zero_one_subset_compl (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) :
    ofReal '' Ioo 0 1 ⊆ ({0, 1, a}ᶜ : Set ℂ) := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨by exact_mod_cast ht.1.ne', by exact_mod_cast ht.2.ne,
    (ha t (Ioo_subset_Icc_self ht)).symm⟩

/-- For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, if `f` and `g` are analytic at every point of
`[0, 1]`, the bracket `t ^ γ (1 - t) ^ δ (a - t) ^ ε (g f' - g' f)` of the Lagrange identity is
continuous on `[0, 1]`. -/
theorem continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian
    (hγ : 0 < γ.re) (hδ : 0 < δ.re) (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ γ * (1 - t) ^ δ * (a - t) ^ heunEps α β γ δ *
      (g t * deriv f t - deriv g t * f t)) (Icc 0 1) := by
  have hcont {h : ℂ → ℂ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ h t) :
      ContinuousOn (fun t : ℝ ↦ h t) (Icc 0 1) := fun t ht ↦
    ((hh t ht).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  exact (continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow hγ hδ ha _).mul
    (((hcont hga).mul (hcont fun t ht ↦ (hfa t ht).deriv)).sub
      ((hcont fun t ht ↦ (hga t ht).deriv).mul (hcont hfa)))

/-- **Green's identity on `[0, 1]`.** For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, if `f` and `g`
are analytic at every point of `[0, 1]`, then
`∫₀¹ ρ (g D f - f D g) = 0` with `ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`: the
bracket of the Lagrange identity vanishes at both ends. -/
theorem heun_green_identity_Icc (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) {f g : ℂ → ℂ} (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t)
    (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) *
      (g t * heunOperator a α β γ δ f t - f t * heunOperator a α β γ δ g t) = 0 := by
  have hcont {h : ℂ → ℂ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ h t) :
      ContinuousOn (fun t : ℝ ↦ h t) (Icc 0 1) := fun t ht ↦
    ((hh t ht).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  rw [heun_green_identity
    (by rw [uIoo_of_le zero_le_one]; exact ofReal_image_Ioo_zero_one_subset_compl ha)
    (by rw [uIoo_of_le zero_le_one]; exact fun t ht ↦ hfa t (Ioo_subset_Icc_self ht))
    (by rw [uIoo_of_le zero_le_one]; exact fun t ht ↦ hga t (Ioo_subset_Icc_self ht))
    (by rw [uIcc_of_le zero_le_one]
        exact continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian hγ hδ ha
          hfa hga)
    (intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul hγ hδ ha _
      (((hcont hga).mul (hcont fun t ht ↦ (hfa t ht).heunOperator)).sub
        ((hcont hfa).mul (hcont fun t ht ↦ (hga t ht).heunOperator))))]
  simp [zero_cpow (ne_zero_of_re_pos hγ), zero_cpow (ne_zero_of_re_pos hδ)]

/-! ### Orthogonality -/

/-- **Orthogonality of solutions analytic on `[0, 1]`.** Let `Re γ > 0`, `Re δ > 0` and
`a ∉ [0, 1]`, and let `f` and `g` be analytic on a neighbourhood of `[0, 1]` and solve Heun's
equation on `(0, 1)` with the same `a, α, β, γ, δ` and with accessory parameters `q ≠ q'`. Then `f`
and `g` are orthogonal on `[0, 1]` for the weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`. -/
theorem integral_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_mul_eq_zero
    (hγ : 0 < γ.re) (hδ : 0 < δ.re) (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q α β γ δ f (ofReal '' Ioo 0 1))
    (hg : IsHeunSolutionOn a q' α β γ δ g (ofReal '' Ioo 0 1)) (hne : q ≠ q') :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) *
      f t * g t = 0 := by
  rw [isHeunSolutionOn_iff_eq_mul (ofReal_image_Ioo_zero_one_subset_compl ha)] at hf hg
  -- On `(0, 1)` the integrand of Green's identity is `(q - q') ρ f g`.
  have h := heun_green_identity_Icc (α := α) (β := β) hγ hδ ha hfa hga
  rw [intervalIntegral.integral_congr_uIoo (g := fun t : ℝ ↦ (q - q') * ((t : ℂ) ^ (γ - 1) *
      (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) * f t * g t)) fun t ht ↦ by
    rw [uIoo_of_le zero_le_one] at ht
    simp only [hf.2 t (mem_image_of_mem _ ht), hg.2 t (mem_image_of_mem _ ht)]
    ring, intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- **Heun functions on `[0, 1]`.** For `1 < ‖a‖` and `γ ∉ {0, -1, -2, …}`, if `q` is an
eigenvalue relative to `{0, 1}` then the local solution at `0` agrees, for almost every
`t ∈ (0, 1]`, with a function `f` that is analytic at every point of `[0, 1]` and solves Heun's
equation on `(0, 1)`. -/
theorem IsHeunEigenvalue01.exists_isHeunSolutionOn_Ioo (hq : IsHeunEigenvalue01 a α β γ δ q)
    (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -n) :
    ∃ f : ℂ → ℂ, (∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) ∧
      IsHeunSolutionOn a q α β γ δ f (ofReal '' Ioo 0 1) ∧
      ∀ᵐ t : ℝ, t ∈ Ι 0 1 → heunLocal a q α β γ δ t = f t := by
  obtain ⟨f, hfa, hfe, hf⟩ := hq.exists_isHeunSolutionOn hγ
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) ∈ ball 0 ‖a‖ := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1]
    exact ht.2.trans_lt ha
  refine ⟨f, fun t ht ↦ hfa t (hmem ht), hf.mono ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨hmem (Ioo_subset_Icc_self ht), ?_⟩
    simp [ht.1.ne', ht.2.ne]
  -- Off the measure-zero point `1`, the continuation agrees with the local solution.
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  have hball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]
    exact lt_of_le_of_ne ht.2 ht1
  exact (hfe hball).symm

/-- **Orthogonality of Heun functions on `[0, 1]`** (DLMF 31.9.1–31.9.2). For `1 < ‖a‖`,
`Re γ > 0` and `Re δ > 0`, the local solutions `Hl(a, q; α, β, γ, δ; t)` of two distinct eigenvalues
relative to `{0, 1}` are orthogonal on `[0, 1]` with the weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`. -/
theorem heun_orthogonal_Icc (ha : 1 < ‖a‖) (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (hq : IsHeunEigenvalue01 a α β γ δ q) (hq' : IsHeunEigenvalue01 a α β γ δ q') (hne : q ≠ q') :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - (t : ℂ)) ^ (δ - 1) *
      (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * heunLocal a q' α β γ δ t = 0 := by
  obtain ⟨f, hfa, hf, hfe⟩ := hq.exists_isHeunSolutionOn_Ioo ha (ne_neg_natCast_of_re_pos hγ)
  obtain ⟨g, hga, hg, hge⟩ := hq'.exists_isHeunSolutionOn_Ioo ha (ne_neg_natCast_of_re_pos hγ)
  rw [← integral_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_mul_eq_zero hγ hδ
    (fun t ht hat ↦ ha.not_ge (by rw [hat, Complex.norm_of_nonneg ht.1]; exact ht.2))
    hfa hga hf hg hne]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hfe, hge] with t hft hgt ht
  rw [hft ht, hgt ht]

end TauCeti
