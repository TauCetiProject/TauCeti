/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Concatenation.Limit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NonlinearFourier.Basic
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation

/-!
# The concatenation law for the scattering data at the boundary

For a potential `q` square-integrable on `[0, ∞)` and a time `s ≥ 0`, write `a₁ = a(s, ·)`,
`b₁ = b(s, ·)`, `ρ₁ = ρ(s, ·) = b₁ / a₁` for the finite-time scattering data of `q`, and
`a₂(x)`, `ρ₂(x) = (q_{>s})^*(x)` for the boundary values of the infinite-time transmission and of
the non-linear Fourier transform of the tail potential `q_{>s} = q(s + ·)`. With the unimodular
factor `u(x) = e^{2isx} conj a₁(x) / a₁(x)`, the concatenation law of the upper half-plane
(`TauCeti.diracScatteringALimit_eq_mul_one_add`, `TauCeti.diracScatteringRhoLimit_eq_add_div`)
passes to the nontangential boundary values: for almost every real `x`,

* `a(∞, x) = a₂(x) a₁(x) (1 + u ρ₂ conj ρ₁)`
  (`TauCeti.ae_diracScatteringABoundary_eq_mul_one_add`);
* `q^*(x) = (u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)`
  (`TauCeti.ae_diracNonlinearFourierBoundary_eq_add_div`);
* the boundary defect is the defect of the tail,
  `|a(∞, x)|² (1 - |q^*(x)|²) = |a₂(x)|² (1 - |ρ₂(x)|²)`
  (`TauCeti.ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq`). Since
  `b(∞, x) = q^*(x) a(∞, x)` at almost every `x`
  (`TauCeti.ae_tendsto_nontangentialFilter_diracScatteringBLimit`), this is the identity
  `|a(∞, x)|² - |b(∞, x)|² = |a₂(x)|² - |b₂(x)|²`.

The last identity uses the pseudo-hyperbolic identity
`TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero` at `z = u ρ₂`, `w = -ρ₁` and
`|a₁(x)|² - |b₁(x)|² = 1` on the real axis, in the form `|a₁(x)|² (1 - |ρ₁(x)|²) = 1`
(`TauCeti.norm_diracScatteringA_sq_mul_one_sub_norm_diracScatteringRho_sq`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {s : ℝ}

/-- The unimodular factor `u(x) = e^{2isx} conj a(s, x) / a(s, x)` of the boundary concatenation
law has norm one at every real `x`, since `a(s, x) ≠ 0` there. -/
theorem norm_exp_mul_conj_diracScatteringA_div_eq_one (hI : IntegrableOn q (Icc 0 s))
    (hs : 0 ≤ s) (x : ℝ) :
    ‖exp (2 * I * (s * x)) * conj (diracScatteringA q s x) / diracScatteringA q s x‖ = 1 := by
  simp only [mul_div_assoc, norm_mul, ← Circle.ofConjDivSelf_coe _
    (diracScatteringA_ne_zero_of_im_nonneg hI hs (z := x) (by simp)), Circle.norm_coe,
    Complex.norm_exp]
  simp

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) (hs : 0 ≤ s)
include hq hs

/-- The finite-time data of `q` at time `s` and their reflections are continuous at a real
point, as `z` tends to it nontangentially. -/
private theorem tendsto_finite_data (α x : ℝ) :
    Tendsto (diracScatteringA q s) (nontangentialFilter α x) (𝓝 (diracScatteringA q s x)) ∧
    Tendsto (diracScatteringB q s) (nontangentialFilter α x) (𝓝 (diracScatteringB q s x)) ∧
    Tendsto (fun z ↦ conj (diracScatteringA q s (conj z))) (nontangentialFilter α x)
      (𝓝 (conj (diracScatteringA q s x))) ∧
    Tendsto (fun z ↦ conj (diracScatteringB q s (conj z))) (nontangentialFilter α x)
      (𝓝 (conj (diracScatteringB q s x))) ∧
    Tendsto (fun z ↦ exp (2 * I * (s * z))) (nontangentialFilter α x)
      (𝓝 (exp (2 * I * (s * x)))) := by
  have hI : IntegrableOn q (uIcc 0 s) := by
    rw [uIcc_of_le hs]
    exact hq.integrableOn_Icc_of_Ici one_le_two
  have hA := (differentiable_diracScatteringA hI).continuous
  have hB := (differentiable_diracScatteringB hI).continuous
  have hle := nontangentialFilter_le_nhds α x
  have hc : ∀ f : ℂ → ℂ, Continuous f →
      Tendsto (fun z ↦ conj (f (conj z))) (nontangentialFilter α x) (𝓝 (conj (f x))) := by
    intro f hf
    have h := (continuous_conj.comp (hf.comp continuous_conj)).tendsto (x : ℂ)
    simp only [Function.comp_def, conj_ofReal] at h
    exact h.mono_left hle
  refine ⟨(hA.tendsto _).mono_left hle, (hB.tendsto _).mono_left hle, hc _ hA, hc _ hB,
    ((Continuous.tendsto (by fun_prop) (x : ℂ)).mono_left hle)⟩

/-- The denominator `1 + e^{2isz} ρ₂ b₁# / a₁` of the upper half-plane concatenation law tends,
nontangentially at a real point `x` where `ρ₂` has the boundary value `ρ₂(x)`, to the boundary
denominator `1 + u ρ₂(x) conj ρ₁`. -/
private theorem tendsto_one_add_mul_conj_div (x : ℝ)
    (hρ₂ : Tendsto (diracScatteringRhoLimit (fun u ↦ q (s + u))) (nontangentialFilter 1 x)
      (𝓝 (diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x))) :
    Tendsto (fun z ↦ 1 + exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
        conj (diracScatteringB q s (conj z)) / diracScatteringA q s z) (nontangentialFilter 1 x)
      (𝓝 (1 + exp (2 * I * (s * x)) * conj (diracScatteringA q s x) / diracScatteringA q s x *
        diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x *
          conj (diracScatteringRho q s x))) := by
  obtain ⟨hA, -, -, hB', he⟩ := tendsto_finite_data hq hs 1 x
  have hA₀ := diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) hs
    (z := x) (by simp)
  have hA₀' : conj (diracScatteringA q s x) ≠ 0 := (map_ne_zero _).2 hA₀
  convert (tendsto_const_nhds (x := (1 : ℂ))).add (((he.mul hρ₂).mul hB').div hA hA₀) using 2
  rw [diracScatteringRho_def, map_div₀]
  field_simp

/-- **Concatenation law for `a(∞, ·)` at the boundary.** For a square-integrable potential, a
time `s ≥ 0` and almost every real `x`, `a(∞, x) = a₂(x) a₁(x) (1 + u ρ₂ conj ρ₁)`, where
`a₁ = a(s, x)`, `ρ₁ = ρ(s, x)`, `u = e^{2isx} conj a₁ / a₁`, and `a₂`, `ρ₂` are the boundary values
of the infinite-time transmission and of the non-linear Fourier transform of the tail
`q(s + ·)`. -/
theorem ae_diracScatteringABoundary_eq_mul_one_add :
    ∀ᵐ x : ℝ, diracScatteringABoundary q x =
      diracScatteringABoundary (fun u ↦ q (s + u)) x * diracScatteringA q s x *
        (1 + exp (2 * I * (s * x)) * conj (diracScatteringA q s x) / diracScatteringA q s x *
          diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x *
            conj (diracScatteringRho q s x)) := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
  filter_upwards [ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq,
    ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq₂,
    ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary hq₂] with x ha ha₂ hρ₂
  have := nontangentialFilter_neBot one_pos x
  obtain ⟨hA, -, -, -, -⟩ := tendsto_finite_data hq hs 1 x
  have hlim := ((ha₂.2 1).mul hA).mul (tendsto_one_add_mul_conj_div hq hs x (hρ₂ 1))
  refine tendsto_nhds_unique (ha.2 1) (hlim.congr' ?_)
  filter_upwards [eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos] with z hz
  exact (diracScatteringALimit_eq_mul_one_add hq hs hz.1).symm

/-- The denominator `1 + u ρ₂ conj ρ₁` of the boundary concatenation law does not vanish at
almost every real `x`, since `a(∞, x)` does not
(`TauCeti.ae_diracScatteringABoundary_eq_mul_one_add`). -/
private theorem ae_one_add_mul_conj_ne_zero :
    ∀ᵐ x : ℝ, 1 + exp (2 * I * (s * x)) * conj (diracScatteringA q s x) /
        diracScatteringA q s x * diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x *
          conj (diracScatteringRho q s x) ≠ 0 := by
  filter_upwards [ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq,
    ae_diracScatteringABoundary_eq_mul_one_add hq hs] with x ha hfac h0
  exact ha.1 (by rw [hfac, h0, mul_zero])

/-- **Concatenation law for the non-linear Fourier transform at the boundary.** For a
square-integrable potential, a time `s ≥ 0` and almost every real `x`,
`q^*(x) = (u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)`, where `ρ₁ = ρ(s, x)`,
`u = e^{2isx} conj a(s, x) / a(s, x)` and `ρ₂ = (q(s + ·))^*(x)`. The denominator does not vanish
(`TauCeti.ae_diracScatteringABoundary_eq_mul_one_add`). -/
theorem ae_diracNonlinearFourierBoundary_eq_add_div :
    ∀ᵐ x : ℝ, diracNonlinearFourierBoundary q x =
      (exp (2 * I * (s * x)) * conj (diracScatteringA q s x) / diracScatteringA q s x *
          diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x + diracScatteringRho q s x) /
        (1 + exp (2 * I * (s * x)) * conj (diracScatteringA q s x) / diracScatteringA q s x *
          diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x *
            conj (diracScatteringRho q s x)) := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
  filter_upwards [ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary hq,
    ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary hq₂,
    ae_one_add_mul_conj_ne_zero hq hs] with x hρ hρ₂ hD
  have := nontangentialFilter_neBot one_pos x
  obtain ⟨hA, hB, hA', -, he⟩ := tendsto_finite_data hq hs 1 x
  have hA₀ := diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) hs
    (z := x) (by simp)
  have hden := tendsto_one_add_mul_conj_div hq hs x (hρ₂ 1)
  have hnum := (((he.mul (hρ₂ 1)).mul hA').div hA hA₀).add (hB.div hA hA₀)
  refine tendsto_nhds_unique (hρ 1) ((hnum.div hden hD).congr' ?_) |>.trans ?_
  · filter_upwards [eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos] with z hz
    rw [diracScatteringRhoLimit_eq_add_div hq hs hz.1, diracScatteringRho_def]
    simp only [Pi.div_apply]
  · rw [diracScatteringRho_def]
    field_simp

/-- **The boundary defect is the defect of the tail.** For a square-integrable potential, a time
`s ≥ 0` and almost every real `x`, `|a(∞, x)|² (1 - |q^*(x)|²) = |a₂(x)|² (1 - |ρ₂(x)|²)`, where
`a₂`, `ρ₂` are the boundary values of the infinite-time transmission and of the non-linear Fourier
transform of the tail `q(s + ·)`. With `b(∞, x) = q^*(x) a(∞, x)` this reads
`|a(∞, x)|² - |b(∞, x)|² = |a₂(x)|² - |b₂(x)|²`. -/
theorem ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq :
    ∀ᵐ x : ℝ, ‖diracScatteringABoundary q x‖ ^ 2 *
        (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) =
      ‖diracScatteringABoundary (fun u ↦ q (s + u)) x‖ ^ 2 *
        (1 - ‖diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x‖ ^ 2) := by
  filter_upwards [ae_diracScatteringABoundary_eq_mul_one_add hq hs,
    ae_diracNonlinearFourierBoundary_eq_add_div hq hs, ae_one_add_mul_conj_ne_zero hq hs]
    with x hfac hρ hD
  have hu := norm_exp_mul_conj_diracScatteringA_div_eq_one
    (hq.integrableOn_Icc_of_Ici one_le_two) hs x
  set u := exp (2 * I * (s * x)) * conj (diracScatteringA q s x) / diracScatteringA q s x
  set ρ₂ := diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x
  set ρ₁ := diracScatteringRho q s x
  have h1 : (1 : ℂ) - conj (-ρ₁) * (u * ρ₂) = 1 + u * ρ₂ * conj ρ₁ := by
    rw [map_neg]
    ring
  have hdef := one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero (h1 ▸ hD)
  rw [pseudoHyperbolicExpr_def, h1, sub_neg_eq_add, norm_neg, norm_mul, hu, one_mul] at hdef
  have hρ₁ := norm_diracScatteringA_sq_mul_one_sub_norm_diracScatteringRho_sq
    (hq.integrableOn_Icc_of_Ici one_le_two) hs x
  have hDn : ‖1 + u * ρ₂ * conj ρ₁‖ ≠ 0 := norm_ne_zero_iff.2 hD
  rw [hρ, hdef, hfac, norm_mul, norm_mul, mul_pow, mul_pow]
  field_simp
  linear_combination (‖diracScatteringABoundary (fun u ↦ q (s + u)) x‖ ^ 2 *
    (1 - ‖ρ₂‖ ^ 2)) * hρ₁

end TauCeti
