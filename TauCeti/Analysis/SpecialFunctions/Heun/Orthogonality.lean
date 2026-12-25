/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Heun.Function
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Cpow
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OfReal
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Green's identity for Heun's equation, moment relations, and orthogonality on `[0, 1]`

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

More generally, if `f` and `g` solve Heun's equations with the same `γ, δ, ε` and with
`(q₁, α₁β₁)`, `(q₂, α₂β₂)`, then `g D₁ f - f D₁ g = ((q₁ - q₂) - (α₁β₁ - α₂β₂) t) f g`, and Green's
identity gives `(q₁ - q₂) ∫ ρ f g = (α₁β₁ - α₂β₂) ∫ t ρ f g` on every segment between singular
points where the bracket vanishes at both ends. For real `a > 0` this holds between `1` and `a`
too, where the principal weight is a constant multiple of
`t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`.

## Main results

* `TauCeti.hasDerivAt_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian`: the Lagrange
  identity.
* `TauCeti.heun_green_identity`, `TauCeti.heun_green_identity_Icc`: Green's identity
  `∫ ρ (g D f - f D g) = [p (g f' - g' f)]` on a segment, and its case `∫₀¹ ρ (g D f - f D g) = 0`
  for `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`.
* `TauCeti.heun_green_identity_uIcc_one_a`: Green's identity `∫₁ᵃ ρ (g D f - f D g) = 0` for
  real `a > 0`, `Re δ > 0` and `Re ε > 0`.
* `TauCeti.heun_sub_mul_integral_Icc`, `TauCeti.heun_sub_mul_integral_uIcc_one_a`:
  `(q₁ - q₂) ∫ ρ f g = (α₁β₁ - α₂β₂) ∫ t ρ f g` on `[0, 1]` and between `1` and `a` for solutions
  analytic on the segment with the same `γ, δ, ε`.
* `TauCeti.heun_sub_mul_integral_rpow_abs_zero_one`,
  `TauCeti.heun_sub_mul_integral_rpow_abs_one_a`: the same relation on `[0, 1]` and on `[1, a]`
  for real parameters, with the weight `t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`.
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
  §5.2, (5.2.1)–(5.2.12), pp. 60–61, and §5.3, (5.3.1)–(5.3.7), pp. 63–64.
* *NIST Digital Library of Mathematical Functions*, §31.4 and 31.9.1–31.9.2.
-/

public section

open Complex Metric MeasureTheory Set
open scoped Interval Real Topology

namespace TauCeti

variable {a q q' q₁ q₂ α β α₁ β₁ α₂ β₂ γ δ : ℂ}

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

/-- For real `a > 0`, the points strictly between `1` and `a` avoid `0`, `1` and `a`. -/
theorem ofReal_image_uIoo_one_a_subset_compl {a : ℝ} (ha : 0 < a) :
    ofReal '' uIoo 1 a ⊆ ({0, 1, (a : ℂ)}ᶜ : Set ℂ) := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨by exact_mod_cast ((lt_min zero_lt_one ha).trans ht.1).ne',
    fun h ↦ left_notMem_uIoo (ofReal_injective h ▸ ht),
    fun h ↦ right_notMem_uIoo (ofReal_injective h ▸ ht)⟩

/-- If `f` and `g` are analytic at every point of `s`, then `g D f - f D g` is continuous on `s`. -/
private theorem continuousOn_heunOperator_wronskian_of_analyticAt {s : Set ℝ} {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ s, AnalyticAt ℂ f t) (hga : ∀ t ∈ s, AnalyticAt ℂ g t) :
    ContinuousOn (fun t : ℝ ↦
      g t * heunOperator a α β γ δ f t - f t * heunOperator a α β γ δ g t) s :=
  ((continuousOn_comp_ofReal_of_analyticAt hga).mul
      (continuousOn_comp_ofReal_of_analyticAt fun t ht ↦ (hfa t ht).heunOperator)).sub
    ((continuousOn_comp_ofReal_of_analyticAt hfa).mul
      (continuousOn_comp_ofReal_of_analyticAt fun t ht ↦ (hga t ht).heunOperator))

/-- For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, if `f` and `g` are analytic at every point of
`[0, 1]`, the bracket `t ^ γ (1 - t) ^ δ (a - t) ^ ε (g f' - g' f)` of the Lagrange identity is
continuous on `[0, 1]`. -/
theorem continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian
    (hγ : 0 < γ.re) (hδ : 0 < δ.re) (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ γ * (1 - t) ^ δ * (a - t) ^ heunEps α β γ δ *
      (g t * deriv f t - deriv g t * f t)) (Icc 0 1) := by
  exact (continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow hγ hδ ha _).mul
    (continuousOn_wronskian_of_analyticAt hfa hga)

/-- **Green's identity on `[0, 1]`.** For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, if `f` and `g`
are analytic at every point of `[0, 1]`, then
`∫₀¹ ρ (g D f - f D g) = 0` with `ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`: the
bracket of the Lagrange identity vanishes at both ends. -/
theorem heun_green_identity_Icc (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) {f g : ℂ → ℂ} (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t)
    (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) *
      (g t * heunOperator a α β γ δ f t - f t * heunOperator a α β γ δ g t) = 0 := by
  rw [heun_green_identity
    (by rw [uIoo_of_le zero_le_one]; exact ofReal_image_Ioo_zero_one_subset_compl ha)
    (by rw [uIoo_of_le zero_le_one]; exact fun t ht ↦ hfa t (Ioo_subset_Icc_self ht))
    (by rw [uIoo_of_le zero_le_one]; exact fun t ht ↦ hga t (Ioo_subset_Icc_self ht))
    (by rw [uIcc_of_le zero_le_one]
        exact continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian hγ hδ ha
          hfa hga)
    (intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul hγ hδ ha _
      (continuousOn_heunOperator_wronskian_of_analyticAt hfa hga))]
  simp [zero_cpow (ne_zero_of_re_pos hγ), zero_cpow (ne_zero_of_re_pos hδ)]

/-! ### Green's identity between `1` and `a`

For real `a > 0` the segment between `1` and `a` joins the singular points `1` and `a`. Strictly
between them one of the bases `1 - t`, `a - t` of the principal weight lies on the branch cut. -/

/-- **Green's identity between `1` and `a`.** For real `a > 0`, `Re δ > 0` and `Re ε > 0` with
`ε = α + β + 1 - γ - δ`, and `f`, `g` analytic at every point of `[1, a]`,
`∫₁ᵃ ρ (g D f - f D g) = 0` with the principal weight
`ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`: the bracket of the Lagrange identity
vanishes at both ends. -/
theorem heun_green_identity_uIcc_one_a {a : ℝ} (ha : 0 < a) (hδ : 0 < δ.re)
    (hε : 0 < (heunEps α β γ δ).re) {f g : ℂ → ℂ} (hfa : ∀ t ∈ uIcc 1 a, AnalyticAt ℂ f t)
    (hga : ∀ t ∈ uIcc 1 a, AnalyticAt ℂ g t) :
    ∫ t in (1 : ℝ)..a, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      ((a : ℂ) - t) ^ (heunEps α β γ δ - 1) *
        (g t * heunOperator a α β γ δ f t - f t * heunOperator a α β γ δ g t) = 0 := by
  have hIoo {φ : ℂ → ℂ} (hφ : ∀ t ∈ uIcc 1 a, AnalyticAt ℂ φ t) : ∀ t ∈ uIoo 1 a,
      AnalyticAt ℂ φ t := fun t ht ↦ hφ t (uIoo_subset_uIcc_self ht)
  -- The bracket `t ^ γ (1 - t) ^ δ (a - t) ^ ε (g f' - g' f)` is continuous on `[1, a]`.
  have hP : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - (x : ℂ)) ^ δ *
      ((a : ℂ) - x) ^ heunEps α β γ δ * (g x * deriv f x - deriv g x * f x)) [[1, a]] := by
    refine ((ContinuousOn.mul (fun x (hx : x ∈ uIcc 1 a) ↦ (continuousAt_ofReal_cpow_const x _
      (Or.inr ((lt_min zero_lt_one ha).trans_le hx.1).ne')).continuousWithinAt) ?_).mul ?_).mul
      (continuousOn_wronskian_of_analyticAt hfa hga)
    · simpa [Function.comp_def] using ((continuous_ofReal_cpow_const hδ).comp
        (continuous_sub_left (1 : ℝ))).continuousOn
    · simpa [Function.comp_def] using ((continuous_ofReal_cpow_const hε).comp
        (continuous_sub_left a)).continuousOn
  refine (heun_green_identity (ofReal_image_uIoo_one_a_subset_compl ha) (hIoo hfa) (hIoo hga) hP
    (intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_one_a ha hδ hε _
      (continuousOn_heunOperator_wronskian_of_analyticAt hfa hga))).trans ?_
  simp [zero_cpow (ne_zero_of_re_pos hδ), zero_cpow (ne_zero_of_re_pos hε)]

/-! ### Relations between moments

For solutions `f`, `g` of Heun's equations with the same `γ, δ, ε` and with `(q₁, α₁β₁)`,
`(q₂, α₂β₂)`, Heun's operators differ only in the term `αβ t`, so
`g D₁ f - f D₁ g = ((q₁ - q₂) - (α₁β₁ - α₂β₂) t) f g`. When Green's identity has no boundary terms
it gives `(q₁ - q₂) ∫ ρ f g = (α₁β₁ - α₂β₂) ∫ t ρ f g`. -/

/-- Green's identity for two solutions with the same `γ, δ, ε`, once its boundary terms are known
to vanish: on a segment `[x₀, x₁]` whose interior avoids `0`, `1` and `a`, on which the principal
weight `ρ` times any continuous function is integrable, the vanishing of `∫ ρ (g D₁ f - f D₁ g)`
gives `(q₁ - q₂) ∫ ρ f g = (α₁β₁ - α₂β₂) ∫ t ρ f g`. The endpoints may come in either order. -/
private theorem heun_sub_mul_integral_of_integral_eq_zero {x₀ x₁ : ℝ}
    {f g : ℂ → ℂ} (hs : ofReal '' uIoo x₀ x₁ ⊆ ({0, 1, a}ᶜ : Set ℂ))
    (hint : ∀ K : ℝ → ℂ, ContinuousOn K (uIcc x₀ x₁) → IntervalIntegrable (fun t : ℝ ↦
      (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α₁ β₁ γ δ - 1) * K t)
      volume x₀ x₁)
    (hfa : ∀ t ∈ uIcc x₀ x₁, AnalyticAt ℂ f t) (hga : ∀ t ∈ uIcc x₀ x₁, AnalyticAt ℂ g t)
    (hε : heunEps α₁ β₁ γ δ = heunEps α₂ β₂ γ δ)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' uIoo x₀ x₁))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' uIoo x₀ x₁))
    (h : ∫ t in x₀..x₁, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      (a - t) ^ (heunEps α₁ β₁ γ δ - 1) *
        (g t * heunOperator a α₁ β₁ γ δ f t - f t * heunOperator a α₁ β₁ γ δ g t) = 0) :
    (q₁ - q₂) * ∫ t in x₀..x₁, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α₁ β₁ γ δ - 1) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in x₀..x₁, (t : ℂ) * ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α₁ β₁ γ δ - 1)) * f t * g t := by
  rw [isHeunSolutionOn_iff_eq_mul hs] at hf hg
  have hfg : ContinuousOn (fun t : ℝ ↦ f t * g t) (uIcc x₀ x₁) :=
    (continuousOn_comp_ofReal_of_analyticAt hfa).mul (continuousOn_comp_ofReal_of_analyticAt hga)
  have hI₀ := (hint _ hfg).congr fun t _ ↦ (mul_assoc _ (f t) (g t)).symm
  have hI₁ : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      (a - t) ^ (heunEps α₁ β₁ γ δ - 1)) * f t * g t) volume x₀ x₁ :=
    (hint _ (continuous_ofReal.continuousOn.mul hfg)).congr fun t _ ↦ by
    simp only [Pi.mul_apply]
    ring
  -- On the open segment the integrand of Green's identity is
  -- `(q₁ - q₂) ρ f g - (α₁β₁ - α₂β₂) t ρ f g`.
  rw [intervalIntegral.integral_congr_uIoo (g := fun t : ℝ ↦
      (q₁ - q₂) * ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α₁ β₁ γ δ - 1) *
        f t * g t) - (α₁ * β₁ - α₂ * β₂) * ((t : ℂ) * ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
          (a - t) ^ (heunEps α₁ β₁ γ δ - 1)) * f t * g t)) fun t ht ↦ ?_,
    intervalIntegral.integral_sub (hI₀.const_mul _) (hI₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  · exact sub_eq_zero.1 h
  have hz := mem_image_of_mem ofReal ht
  have hD : heunOperator a α₁ β₁ γ δ g t = q₂ * g t + (α₁ * β₁ - α₂ * β₂) * t * g t := by
    rw [← hg.2 _ hz, heunOperator_apply, heunOperator_apply, hε]
    ring
  simp only
  rw [hf.2 _ hz, hD]
  ring

/-- **Green's identity for two solutions on `[0, 1]`.** Let `Re γ > 0`, `Re δ > 0` and
`a ∉ [0, 1]`, and let `f`, `g` be analytic at every point of `[0, 1]` and solve, on `(0, 1)`,
Heun's equations with parameters `(a, q₁; α₁, β₁, γ, δ)` and `(a, q₂; α₂, β₂, γ, δ)` sharing the
fifth exponent `ε`. Then, with `ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`,
`(q₁ - q₂) ∫₀¹ ρ f g = (α₁β₁ - α₂β₂) ∫₀¹ t ρ f g`. -/
theorem heun_sub_mul_integral_Icc (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) (hε : heunEps α₁ β₁ γ δ = heunEps α₂ β₂ γ δ) {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' Ioo 0 1))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' Ioo 0 1)) :
    (q₁ - q₂) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α₁ β₁ γ δ - 1) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in (0 : ℝ)..1, (t : ℂ) * ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α₁ β₁ γ δ - 1)) * f t * g t :=
  have h₀ : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h₁ : uIoo (0 : ℝ) 1 = Ioo 0 1 := uIoo_of_le zero_le_one
  heun_sub_mul_integral_of_integral_eq_zero (h₁ ▸ ofReal_image_Ioo_zero_one_subset_compl ha)
    (fun _ hK ↦ intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul hγ hδ ha _
      (h₀ ▸ hK)) (h₀ ▸ hfa) (h₀ ▸ hga) hε (h₁ ▸ hf) (h₁ ▸ hg)
    (heun_green_identity_Icc hγ hδ ha hfa hga)

/-- **Green's identity for two solutions between `1` and `a`.** Let `a > 0` be real, `Re δ > 0`
and `Re ε > 0`, and let `f`, `g` be analytic at every point of `[1, a]` and solve, strictly between
`1` and `a`, Heun's equations with parameters `(a, q₁; α₁, β₁, γ, δ)` and `(a, q₂; α₂, β₂, γ, δ)`
sharing the fifth exponent `ε`. Then, with `ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`,
`(q₁ - q₂) ∫₁ᵃ ρ f g = (α₁β₁ - α₂β₂) ∫₁ᵃ t ρ f g`. -/
theorem heun_sub_mul_integral_uIcc_one_a {a : ℝ} (ha : 0 < a) (hδ : 0 < δ.re)
    (hε₀ : 0 < (heunEps α₁ β₁ γ δ).re) (hε : heunEps α₁ β₁ γ δ = heunEps α₂ β₂ γ δ) {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ uIcc 1 a, AnalyticAt ℂ f t) (hga : ∀ t ∈ uIcc 1 a, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' uIoo 1 a))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' uIoo 1 a)) :
    (q₁ - q₂) * ∫ t in (1 : ℝ)..a, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        ((a : ℂ) - t) ^ (heunEps α₁ β₁ γ δ - 1) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in (1 : ℝ)..a, (t : ℂ) * ((t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        ((a : ℂ) - t) ^ (heunEps α₁ β₁ γ δ - 1)) * f t * g t :=
  heun_sub_mul_integral_of_integral_eq_zero (ofReal_image_uIoo_one_a_subset_compl ha)
    (fun _ ↦
      intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_one_a ha hδ hε₀ _)
    hfa hga hε hf hg (heun_green_identity_uIcc_one_a ha hδ hε₀ hfa hga)

/-- A relation `A ∫ ρ f g = B ∫ t ρ f g` between `u` and `v` passes to any weight `w` with
`ρ = c w` strictly between `u` and `v` for a constant `c ≠ 0`. -/
private theorem mul_integral_eq_of_eqOn_const_mul {u v : ℝ} {ρ : ℝ → ℂ}
    {w : ℝ → ℝ} {c A B : ℂ} (hc : c ≠ 0) (hρ : EqOn ρ (fun t ↦ c * w t) (uIoo u v)) {f g : ℂ → ℂ}
    (h : A * ∫ t in u..v, ρ t * f t * g t = B * ∫ t in u..v, (t : ℂ) * ρ t * f t * g t) :
    A * ∫ t in u..v, (w t : ℂ) * f t * g t = B * ∫ t in u..v, (t : ℂ) * (w t : ℂ) * f t * g t := by
  have e₀ : ∫ t in u..v, ρ t * f t * g t = c * ∫ t in u..v, (w t : ℂ) * f t * g t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_uIoo fun t ht ↦ by simp only [hρ ht]; ring
  have e₁ : ∫ t in u..v, (t : ℂ) * ρ t * f t * g t =
      c * ∫ t in u..v, (t : ℂ) * (w t : ℂ) * f t * g t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_uIoo fun t ht ↦ by simp only [hρ ht]; ring
  rw [e₀, e₁, mul_left_comm A, mul_left_comm B] at h
  exact mul_left_cancel₀ hc h

/-- For real parameters and `t ≥ 0`, if the principal powers `(1 - t) ^ (δ - 1)` and
`(a - t) ^ (ε - 1)` are `c₁ |1 - t| ^ (δ - 1)` and `c₂ |a - t| ^ (ε - 1)`, then the principal weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)` is `c₁ c₂` times the real weight
`t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`. -/
private theorem cpow_mul_cpow_mul_cpow_eq_mul_of_nonneg {a γ δ ε t : ℝ} (ht : 0 ≤ t) {c₁ c₂ : ℂ}
    (h₁ : ((1 - t : ℝ) : ℂ) ^ ((δ - 1 : ℝ) : ℂ) = c₁ * ((|1 - t| ^ (δ - 1) : ℝ) : ℂ))
    (h₂ : ((a - t : ℝ) : ℂ) ^ ((ε - 1 : ℝ) : ℂ) = c₂ * ((|a - t| ^ (ε - 1) : ℝ) : ℂ)) :
    (t : ℂ) ^ ((γ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1) * ((a : ℂ) - t) ^ ((ε : ℂ) - 1) =
      c₁ * c₂ * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) := by
  push_cast at h₁ h₂ ⊢
  rw [h₁, h₂, ofReal_cpow ht]
  push_cast
  ring

/-- **Green's identity for two solutions on `[0, 1]`, real weight.** Let `a ∉ [0, 1]` be real,
`γ, δ > 0`, and let `f`, `g` be analytic at every point of `[0, 1]` and solve, on `(0, 1)`, Heun's
equations with parameters `(a, q₁; α₁, β₁, γ, δ)` and `(a, q₂; α₂, β₂, γ, δ)` sharing the fifth
exponent `ε`. Then, with `ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`,
`(q₁ - q₂) ∫₀¹ ρ f g = (α₁β₁ - α₂β₂) ∫₀¹ t ρ f g`. -/
theorem heun_sub_mul_integral_rpow_abs_zero_one {a γ δ ε : ℝ} (ha : a ∉ Icc (0 : ℝ) 1)
    (hγ : 0 < γ) (hδ : 0 < δ) (hε₁ : heunEps α₁ β₁ γ δ = ε) (hε₂ : heunEps α₂ β₂ γ δ = ε)
    {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' Ioo 0 1))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' Ioo 0 1)) :
    (q₁ - q₂) * ∫ t in (0 : ℝ)..1,
        ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t := by
  have ha' : ∀ t ∈ Icc (0 : ℝ) 1, (a : ℂ) ≠ t := fun t ht h ↦ ha (ofReal_injective h ▸ ht)
  -- The sign of `a - t` is constant on `(0, 1)`, so `(a - t) ^ (ε - 1)` is a constant multiple of
  -- `|a - t| ^ (ε - 1)` there.
  obtain ⟨c, hc, hac⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      ((a - t : ℝ) : ℂ) ^ ((ε - 1 : ℝ) : ℂ) = c * ((|a - t| ^ (ε - 1) : ℝ) : ℂ) := by
    have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h]; exact ⟨le_rfl, zero_le_one⟩)
    rcases lt_or_gt_of_ne ha0 with h0 | h0
    · exact ⟨_, exp_ne_zero _, fun t ht ↦ ofReal_cpow_ofReal_of_nonpos (by linarith [ht.1]) _⟩
    · have h1 : 1 < a := lt_of_not_ge fun h ↦ ha ⟨h0.le, h⟩
      refine ⟨1, one_ne_zero, fun t ht ↦ ?_⟩
      rw [one_mul, abs_of_nonneg (by linarith [ht.2]), ofReal_cpow (by linarith [ht.2])]
  refine mul_integral_eq_of_eqOn_const_mul (ρ := fun t : ℝ ↦
    (t : ℂ) ^ ((γ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1) * ((a : ℂ) - t) ^ ((ε : ℂ) - 1))
    (mul_ne_zero one_ne_zero hc) (fun t ht ↦ ?_) ?_
  · rw [uIoo_of_le zero_le_one] at ht
    refine cpow_mul_cpow_mul_cpow_eq_mul_of_nonneg ht.1.le ?_ (hac t ht)
    rw [one_mul, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t),
      ofReal_cpow (by linarith [ht.2])]
  · have h := heun_sub_mul_integral_Icc (by simpa using hγ) (by simpa using hδ) ha'
      (hε₁.trans hε₂.symm) hfa hga hf hg
    rwa [hε₁] at h

/-- **Green's identity for two solutions between `1` and `a`, real weight.** Let `a > 0` be real,
`δ, ε > 0`, and let `f`, `g` be analytic at every point of `[1, a]` and solve, strictly between `1`
and `a`, Heun's equations with parameters `(a, q₁; α₁, β₁, γ, δ)` and `(a, q₂; α₂, β₂, γ, δ)`
sharing the fifth exponent `ε`. Then, with `ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`,
`(q₁ - q₂) ∫₁ᵃ ρ f g = (α₁β₁ - α₂β₂) ∫₁ᵃ t ρ f g`. -/
theorem heun_sub_mul_integral_rpow_abs_one_a {a γ δ ε : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hε : 0 < ε) (hε₁ : heunEps α₁ β₁ γ δ = ε) (hε₂ : heunEps α₂ β₂ γ δ = ε) {f g : ℂ → ℂ}
    (hfa : ∀ t ∈ uIcc 1 a, AnalyticAt ℂ f t) (hga : ∀ t ∈ uIcc 1 a, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' uIoo 1 a))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' uIoo 1 a)) :
    (q₁ - q₂) * ∫ t in (1 : ℝ)..a,
        ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in (1 : ℝ)..a,
        (t : ℂ) * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t := by
  -- Strictly between `1` and `a` one of the bases `1 - t`, `a - t` is negative and the other
  -- positive, so the principal weight is `e^{iπ(δ - 1)}` or `e^{iπ(ε - 1)}` times the real weight.
  obtain ⟨c₁, c₂, hc, hρ⟩ : ∃ c₁ c₂ : ℂ, c₁ * c₂ ≠ 0 ∧ ∀ t ∈ uIoo 1 a,
      ((1 - t : ℝ) : ℂ) ^ ((δ - 1 : ℝ) : ℂ) = c₁ * ((|1 - t| ^ (δ - 1) : ℝ) : ℂ) ∧
        ((a - t : ℝ) : ℂ) ^ ((ε - 1 : ℝ) : ℂ) = c₂ * ((|a - t| ^ (ε - 1) : ℝ) : ℂ) := by
    rcases le_total 1 a with h1 | h1
    · refine ⟨cexp (π * I * (δ - 1 : ℝ)), 1, mul_ne_zero (exp_ne_zero _) one_ne_zero,
        fun t ht ↦ ?_⟩
      rw [uIoo_of_le h1] at ht
      refine ⟨ofReal_cpow_ofReal_of_nonpos (by linarith [ht.1]) _, ?_⟩
      rw [one_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ a - t),
        ofReal_cpow (by linarith [ht.2])]
    · refine ⟨1, cexp (π * I * (ε - 1 : ℝ)), mul_ne_zero one_ne_zero (exp_ne_zero _),
        fun t ht ↦ ?_⟩
      rw [uIoo_of_ge h1] at ht
      refine ⟨?_, ofReal_cpow_ofReal_of_nonpos (by linarith [ht.1]) _⟩
      rw [one_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t),
        ofReal_cpow (by linarith [ht.2])]
  refine mul_integral_eq_of_eqOn_const_mul (ρ := fun t : ℝ ↦
    (t : ℂ) ^ ((γ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1) * ((a : ℂ) - t) ^ ((ε : ℂ) - 1)) hc
    (fun t ht ↦ cpow_mul_cpow_mul_cpow_eq_mul_of_nonneg ((lt_min zero_lt_one ha).trans ht.1).le
      (hρ t ht).1 (hρ t ht).2) ?_
  · have h := heun_sub_mul_integral_uIcc_one_a ha (by simpa using hδ) (by simpa [hε₁] using hε)
      (hε₁.trans hε₂.symm) hfa hga hf hg
    rwa [hε₁] at h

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
  have h := heun_sub_mul_integral_Icc hγ hδ ha rfl hfa hga hf hg
  rw [sub_self, zero_mul] at h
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
