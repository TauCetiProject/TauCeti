/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The Dirichlet form of the Ornstein–Uhlenbeck generator

Let `γ` be the standard Gaussian law on `EuclideanSpace ℝ ι` and `L f = Δ f - ⟪x, ∇ f⟫` the
Ornstein–Uhlenbeck generator. This file proves the Gaussian Green formula
`∫ f · L g dγ = -∫ ⟪∇ f, ∇ g⟫ dγ`, for `f` differentiable with derivative of polynomial growth
and `g` with differentiable derivative and second derivative of polynomial growth. The right
side is minus the Dirichlet form `∫ ⟪∇ f, ∇ g⟫ dγ` of the Ornstein–Uhlenbeck semigroup. In
particular `L` is symmetric and nonpositive on twice differentiable functions whose second
derivative grows at most polynomially, and `∫ L g dγ = 0`, the infinitesimal form of the
invariance of `γ`.

"Of polynomial growth" means a bound `C (1 + ‖x‖) ^ m` for all `x`. Such a bound on the top
derivative bounds the lower ones and the function itself polynomially, by the mean value
inequality (`Differentiable.norm_le_mul_one_add_norm_pow_succ`), so every integral below is
finite: `γ` has moments of every order.

The proof is Gaussian integration by parts in each coordinate, `∫ xᵢ h dγ = ∫ ∂ᵢ h dγ`, applied
to `h = f ∂ᵢ g`. Summing over `i`, `∫ f ⟪x, ∇ g⟫ dγ = ∫ ⟪∇ f, ∇ g⟫ dγ + ∫ f Δ g dγ`.

## Main statements

* `TauCeti.Probability.integral_mul_ouGenerator`: `∫ f · L g dγ = -∫ ⟪∇ f, ∇ g⟫ dγ`.
* `TauCeti.Probability.integral_ouGenerator_eq_zero`: `∫ L g dγ = 0`.
* `TauCeti.Probability.integral_mul_ouGenerator_comm`: `∫ f · L g dγ = ∫ g · L f dγ`.
* `TauCeti.Probability.integral_mul_ouGenerator_self_nonpos`: `∫ f · L f dγ ≤ 0`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Lemma 2.22 and Example 8.13.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  Proposition 11.28.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- One coordinate of the Gaussian Green formula: Gaussian integration by parts along the `i`-th
standard basis vector `eᵢ`, applied to `f ∂ᵢ g`, gives
`∫ (f ∂ᵢ² g - xᵢ f ∂ᵢ g) dγ = -∫ ∂ᵢ f ∂ᵢ g dγ`. -/
private theorem integral_mul_fderiv_fderiv_sub_apply_mul [DecidableEq ι]
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ (fderiv ℝ g))
    (i : ι)
    (hA : Integrable (fun x ↦ f x * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)) (stdGaussian (EuclideanSpace ℝ ι)))
    (hB : Integrable (fun x ↦ x i * (f x * fderiv ℝ g x (EuclideanSpace.single i 1)))
      (stdGaussian (EuclideanSpace ℝ ι)))
    (hC : Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ g x (EuclideanSpace.single i 1)) (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ x, (f x * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
        x i * (f x * fderiv ℝ g x (EuclideanSpace.single i 1))) ∂stdGaussian (EuclideanSpace ℝ ι) =
      -∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ g x (EuclideanSpace.single i 1)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hdg : Differentiable ℝ (fun x ↦ fderiv ℝ g x e) := fun x ↦
    (hg x).clm_apply (differentiableAt_const _)
  -- The product rule for the derivative of `f ∂ᵢ g` along `eᵢ`.
  have hprod (x : EuclideanSpace ℝ ι) : fderiv ℝ (fun y ↦ f y * fderiv ℝ g y e) x e =
      fderiv ℝ f x e * fderiv ℝ g x e + f x * fderiv ℝ (fderiv ℝ g) x e e := by
    rw [fderiv_fun_mul (hf x) (hdg x), fderiv_clm_apply (hg x) (differentiableAt_const _)]
    simp
    ring
  -- Stein's identity `∫ xᵢ h dγ = ∫ ∂ᵢ h dγ` for `γ = N(0, I)`, with `h = f ∂ᵢ g`.
  have hstein := integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian (v := 1)
    zero_le_one (θ := 0) (f := fun y ↦ f y * fderiv ℝ g y e) (hf.mul hdg) i
  have he : EuclideanSpace.single i 1 = e := rfl
  simp only [one_smul, multivariateGaussian_zero_one, PiLp.zero_apply, sub_zero, one_mul, he,
    hprod] at hstein
  rw [integral_sub hA hB, hstein hB (hC.add hA), integral_add hC hA]
  ring

/-- The terms of the coordinate expansion of `∫ f · L g dγ` and `∫ ⟪∇ f, ∇ g⟫ dγ` are integrable
when `Df` and `D²g` grow at most polynomially: by the mean value inequality so do `f` and `Dg`, and
`γ` has moments of every order. -/
private theorem integrable_mul_fderiv_fderiv_apply [DecidableEq ι] {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) {C₁ : ℝ} {m₁ : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁ * (1 + ‖x‖) ^ m₁)
    (hg : Differentiable ℝ (fderiv ℝ g)) {C₂ : ℝ} {m₂ : ℕ}
    (hg'' : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C₂ * (1 + ‖x‖) ^ m₂) (i : ι) :
    Integrable (fun x ↦ f x * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    Integrable (fun x ↦ x i * (f x * fderiv ℝ g x (EuclideanSpace.single i 1)))
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ g x (EuclideanSpace.single i 1)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 i
  have hint {h : EuclideanSpace ℝ ι → ℝ} (hh : AEStronglyMeasurable h γ) {C : ℝ} {m : ℕ}
      (hC : ∀ x, ‖h x‖ ≤ C * (1 + ‖x‖) ^ m) : Integrable h γ :=
    memLp_one_iff_integrable.1
      (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le (g := h) hh hC ENNReal.one_ne_top)
  have hmul {u v : EuclideanSpace ℝ ι → ℝ} {C D : ℝ} {m n : ℕ}
      (hu : ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖) ^ m) (hv : ∀ x, ‖v x‖ ≤ D * (1 + ‖x‖) ^ n)
      (x : EuclideanSpace ℝ ι) : ‖u x * v x‖ ≤ C * D * (1 + ‖x‖) ^ (m + n) := by
    rw [norm_mul, pow_add]
    calc ‖u x‖ * ‖v x‖ ≤ C * (1 + ‖x‖) ^ m * (D * (1 + ‖x‖) ^ n) :=
          mul_le_mul (hu x) (hv x) (norm_nonneg _) ((norm_nonneg _).trans (hu x))
      _ = C * D * ((1 + ‖x‖) ^ m * (1 + ‖x‖) ^ n) := by ring
  -- Polynomial bounds on `f`, on `xᵢ` and on the derivatives of `f` and `g` along `eᵢ`.
  have hg2 (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂ * (1 + ‖x‖) ^ m₂ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hg'' x
  have hf0 := hf.norm_le_mul_one_add_norm_pow_succ hf'
  have hx (x : EuclideanSpace ℝ ι) : ‖x i‖ ≤ 1 * (1 + ‖x‖) ^ 1 := by
    rw [one_mul, pow_one]
    exact (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one)
  have hdf (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ f x e‖ ≤ C₁ * (1 + ‖x‖) ^ m₁ :=
    ((fderiv ℝ f x).le_opNorm e).trans (by rw [he, mul_one]; exact hf' x)
  have hdg (x : EuclideanSpace ℝ ι) :
      ‖fderiv ℝ g x e‖ ≤ (‖fderiv ℝ g 0‖ + C₂) * (1 + ‖x‖) ^ (m₂ + 1) :=
    ((fderiv ℝ g x).le_opNorm e).trans
      (by rw [he, mul_one]; exact hg.norm_fderiv_le_mul_one_add_norm_pow_succ hg'' x)
  have hd2g (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fderiv ℝ g) x e e‖ ≤ C₂ * (1 + ‖x‖) ^ m₂ :=
    ((fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ e e).trans (by rw [he, mul_one, mul_one]; exact hg2 x)
  -- Measurability of the factors.
  have hmf : AEStronglyMeasurable f γ := hf.continuous.aestronglyMeasurable
  have hmdg : AEStronglyMeasurable (fun x ↦ fderiv ℝ g x e) γ :=
    (measurable_fderiv_apply_const ℝ g e).aestronglyMeasurable
  have hmd2g : AEStronglyMeasurable (fun x ↦ fderiv ℝ (fderiv ℝ g) x e e) γ :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ g) e)).aestronglyMeasurable
  exact ⟨hint (hmf.mul hmd2g) (hmul hf0 hd2g),
    hint ((PiLp.continuous_apply 2 _ i).aestronglyMeasurable.mul (hmf.mul hmdg))
      (hmul hx (hmul hf0 hdg)),
    hint ((measurable_fderiv_apply_const ℝ f e).aestronglyMeasurable.mul hmdg) (hmul hdf hdg)⟩

/-- **The Dirichlet form of the Ornstein–Uhlenbeck generator.** Let `f` be differentiable with
`‖Df(x)‖ ≤ C₁ (1 + ‖x‖) ^ m₁`, and let `g` have a differentiable derivative with
`‖D²g(x)‖ ≤ C₂ (1 + ‖x‖) ^ m₂`. Then `∫ f · L g dγ = -∫ ⟪∇ f, ∇ g⟫ dγ` for the standard Gaussian
law `γ`. -/
theorem integral_mul_ouGenerator {f g : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C₁ : ℝ} {m₁ : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁ * (1 + ‖x‖) ^ m₁)
    (hg : Differentiable ℝ (fderiv ℝ g)) {C₂ : ℝ} {m₂ : ℕ}
    (hg'' : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C₂ * (1 + ‖x‖) ^ m₂) :
    ∫ x, f x * ouGenerator g x ∂stdGaussian (EuclideanSpace ℝ ι) =
      -∫ x, ⟪∇ f x, ∇ g x⟫ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  set e : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i 1
  have hI := integrable_mul_fderiv_fderiv_apply hf hf' hg hg''
  -- Expand `f · L g` and `⟪∇ f, ∇ g⟫` in coordinates and integrate term by term.
  have hG (x : EuclideanSpace ℝ ι) :
      ⟪∇ f x, ∇ g x⟫ = ∑ i, fderiv ℝ f x (e i) * fderiv ℝ g x (e i) := by
    rw [← (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (∇ g x), EuclideanSpace.basisFun_apply]
    simp only [gradient, toDual_symm_apply, e]
  have hL : ∫ x, f x * ouGenerator g x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∑ i, ∫ x, (f x * fderiv ℝ (fderiv ℝ g) x (e i) (e i) - x i * (f x * fderiv ℝ g x (e i)))
        ∂stdGaussian (EuclideanSpace ℝ ι) :=
    (integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [ouGenerator_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)).trans
      (integral_finsetSum _ fun i _ ↦ (hI i).1.sub (hI i).2.1)
  simp_rw [hL, hG]
  rw [integral_finsetSum _ fun i _ ↦ (hI i).2.2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_mul_fderiv_fderiv_sub_apply_mul hf hg i (hI i).1 (hI i).2.1 (hI i).2.2

/-- **The Gaussian law is infinitesimally invariant**: if `g` has a differentiable derivative and
`‖D²g(x)‖ ≤ C (1 + ‖x‖) ^ m`, then `∫ L g dγ = 0` for the standard Gaussian law `γ`. -/
theorem integral_ouGenerator_eq_zero {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Differentiable ℝ (fderiv ℝ g)) {C : ℝ} {m : ℕ}
    (hg'' : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ∫ x, ouGenerator g x ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  have h := integral_mul_ouGenerator (f := fun _ ↦ 1) (C₁ := 0) (m₁ := 0)
    (differentiable_const _) (fun x ↦ by simp) hg hg''
  simpa using h

/-- **The Ornstein–Uhlenbeck generator is symmetric** in `L²` of the standard Gaussian law `γ`:
`∫ f · L g dγ = ∫ g · L f dγ` for twice differentiable `f` and `g` whose second derivatives grow
at most polynomially. -/
theorem integral_mul_ouGenerator_comm {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (fderiv ℝ f)) {C₁ : ℝ} {m₁ : ℕ}
    (hf'' : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₁ * (1 + ‖x‖) ^ m₁)
    (hg : Differentiable ℝ g) (hg₂ : Differentiable ℝ (fderiv ℝ g)) {C₂ : ℝ} {m₂ : ℕ}
    (hg'' : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C₂ * (1 + ‖x‖) ^ m₂) :
    ∫ x, f x * ouGenerator g x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, g x * ouGenerator f x ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [integral_mul_ouGenerator hf (hf₂.norm_fderiv_le_mul_one_add_norm_pow_succ hf'') hg₂ hg'',
    integral_mul_ouGenerator hg (hg₂.norm_fderiv_le_mul_one_add_norm_pow_succ hg'') hf₂ hf'']
  simp_rw [real_inner_comm]

/-- **The Ornstein–Uhlenbeck generator is nonpositive** in `L²` of the standard Gaussian law `γ`:
`∫ f · L f dγ ≤ 0` for a twice differentiable `f` whose second derivative grows at most
polynomially. -/
theorem integral_mul_ouGenerator_self_nonpos {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf'' : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ∫ x, f x * ouGenerator f x ∂stdGaussian (EuclideanSpace ℝ ι) ≤ 0 := by
  rw [integral_mul_ouGenerator hf (hf₂.norm_fderiv_le_mul_one_add_norm_pow_succ hf'') hf₂ hf'',
    neg_nonpos]
  exact integral_nonneg fun x ↦ real_inner_self_nonneg

end TauCeti.Probability
