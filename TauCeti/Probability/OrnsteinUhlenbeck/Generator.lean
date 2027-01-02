/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave

/-!
# The Ornstein–Uhlenbeck generator

The generator of the Ornstein–Uhlenbeck semigroup on `EuclideanSpace ℝ ι` is the second order
differential operator `L f = Δ f - ⟪x, ∇ f⟫`, the Laplacian minus the derivative along the radial
field `x`. With this sign `L` is negative semidefinite on `L²` of the standard Gaussian law, which
it leaves invariant. Some sources write the operator with the opposite sign, as `⟪x, ∇ f⟫ - Δ f`.

The drift term `⟪x, ∇ f x⟫` is the derivative of `f` at `x` in the direction `x`
(`TauCeti.Probability.ouGenerator_eq_laplacian_sub_fderiv`), so `L` can be computed from Fréchet
derivatives alone. It is the generator `TauCeti.gibbsGenerator V` of the Gibbs law of the potential
`V x = ‖x‖² / 2` (`TauCeti.Probability.ouGenerator_eq_gibbsGenerator`), from which it inherits
linearity on twice differentiable functions.

## Main definitions

* `TauCeti.Probability.ouGenerator`: the Ornstein–Uhlenbeck operator `Δ f - ⟪x, ∇ f⟫`.

## Main statements

* `TauCeti.Probability.ouGenerator_eq_laplacian_sub_fderiv`: `L f x = Δ f x - Df(x) x`.
* `TauCeti.Probability.ouGenerator_eq_gibbsGenerator`: `L` is the generator of the Gibbs law of
  `‖x‖² / 2`.
* `TauCeti.Probability.ouGenerator_eq_sum`: `L f x = ∑ i, (∂ᵢ² f x - xᵢ ∂ᵢ f x)`.
* `TauCeti.Probability.ouGenerator_comp_inner`: `L` maps a function `h ⟪v, x⟫` of one linear
  functional to `‖v‖² h'' ⟪v, x⟫ - ⟪v, x⟫ h' ⟪v, x⟫`.
* `TauCeti.Probability.ouGenerator_comp_eval`: `L` maps a function `h (x i)` of one coordinate to
  `h'' (x i) - x i * h' (x i)`.
* `TauCeti.Probability.ouGenerator_add`, `TauCeti.Probability.ouGenerator_smul`,
  `TauCeti.Probability.ouGenerator_neg`, `TauCeti.Probability.ouGenerator_sub`: linearity on
  twice differentiable functions.
* `ContDiff.continuous_ouGenerator`: `L f` is continuous for `f` of class `C²`.
* `TauCeti.Probability.norm_ouGenerator_le`: `L f` grows at most polynomially when `Df` and `D²f`
  do.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Example 8.13.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §11.3.
-/

public section

open InnerProductSpace Laplacian Topology
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The Ornstein–Uhlenbeck generator `L f x = Δ f x - ⟪x, ∇ f x⟫`. -/
noncomputable def ouGenerator (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Δ f x - ⟪x, ∇ f x⟫

/-- The Ornstein–Uhlenbeck generator is the Laplacian minus the gradient along `x`. -/
theorem ouGenerator_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ouGenerator f x = Δ f x - ⟪x, ∇ f x⟫ := (rfl)

/-- The Ornstein–Uhlenbeck generator is the generator of the Gibbs law of the potential
`x ↦ ‖x‖² / 2`. -/
theorem ouGenerator_eq_gibbsGenerator (f : EuclideanSpace ℝ ι → ℝ) :
    ouGenerator f = gibbsGenerator (fun y ↦ ‖y‖ ^ 2 / 2) f := by
  have hV : (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 / 2) = fun y ↦ 1 / 2 * ‖y‖ ^ 2 + 0 := by
    ext y
    ring
  ext x
  rw [ouGenerator_def, gibbsGenerator_apply, hV, gradient_mul_norm_sq_add, one_smul]

/-- The drift term of the Ornstein–Uhlenbeck generator is the derivative of `f` at `x` in the
direction `x`. -/
theorem ouGenerator_eq_laplacian_sub_fderiv (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ouGenerator f x = Δ f x - fderiv ℝ f x x := by
  rw [ouGenerator_def, real_inner_comm, gradient, toDual_symm_apply]

/-- The Ornstein–Uhlenbeck generator in coordinates: `L f x = ∑ i, (∂ᵢ² f x - xᵢ ∂ᵢ f x)`, where
`∂ᵢ` is the derivative along the `i`-th standard basis vector. -/
theorem ouGenerator_eq_sum [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ouGenerator f x = ∑ i, (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) - x i * fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hx : fderiv ℝ f x x = ∑ i, x i * fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [← congrArg (fderiv ℝ f x) (b.sum_repr x)]
    simp [b]
  rw [ouGenerator_eq_laplacian_sub_fderiv, laplacian_eq_iteratedFDeriv_orthonormalBasis f b, hx,
    ← Finset.sum_sub_distrib]
  simp [b, iteratedFDeriv_two_apply]

/-- The Ornstein–Uhlenbeck generator on a function of one linear functional:
`L (h ⟪v, ·⟫) x = ‖v‖² h'' ⟪v, x⟫ - ⟪v, x⟫ h' ⟪v, x⟫`. -/
theorem ouGenerator_comp_inner {h h' : ℝ → ℝ} {h'' : ℝ} {v x : EuclideanSpace ℝ ι}
    (hh : ∀ᶠ y in 𝓝 ⟪v, x⟫, HasDerivAt h (h' y) y) (hh' : HasDerivAt h' h'' ⟪v, x⟫) :
    ouGenerator (fun y ↦ h ⟪v, y⟫) x = ‖v‖ ^ 2 * h'' - ⟪v, x⟫ * h' ⟪v, x⟫ := by
  have hd : deriv h =ᶠ[𝓝 ⟪v, x⟫] h' := hh.mono fun y hy ↦ hy.deriv
  rw [ouGenerator_eq_laplacian_sub_fderiv, laplacian_comp_inner, fderiv_comp_inner, hd.deriv_eq,
    hh'.deriv, hd.eq_of_nhds]
  simp

/-- The Ornstein–Uhlenbeck generator acts on a function of one coordinate as the one-dimensional
operator: `L (h (x i)) = h'' (x i) - x i * h' (x i)`. -/
theorem ouGenerator_comp_eval {h h' : ℝ → ℝ} {h'' : ℝ} {i : ι} {x : EuclideanSpace ℝ ι}
    (hh : ∀ᶠ y in 𝓝 (x i), HasDerivAt h (h' y) y) (hh' : HasDerivAt h' h'' (x i)) :
    ouGenerator (fun y ↦ h (y i)) x = h'' - x i * h' (x i) := by
  classical
  have hi (y : EuclideanSpace ℝ ι) : y i = ⟪EuclideanSpace.single i (1 : ℝ), y⟫ := by
    simp [EuclideanSpace.inner_single_left]
  simp_rw [hi] at hh hh' ⊢
  simpa using ouGenerator_comp_inner hh hh'

/-- The Ornstein–Uhlenbeck generator annihilates constants. -/
@[simp]
theorem ouGenerator_const (c : ℝ) :
    ouGenerator (fun _ : EuclideanSpace ℝ ι ↦ c) = 0 := by
  rw [ouGenerator_eq_gibbsGenerator, gibbsGenerator_const]

/-- The Ornstein–Uhlenbeck generator is additive on functions that are twice differentiable at
the point. -/
theorem ouGenerator_add {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ouGenerator (f + g) x = ouGenerator f x + ouGenerator g x := by
  simp only [ouGenerator_eq_gibbsGenerator, gibbsGenerator_add hf hg]

/-- The Ornstein–Uhlenbeck generator commutes with scalar multiplication. No regularity is
needed. -/
@[simp]
theorem ouGenerator_smul (c : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    ouGenerator (c • f) = c • ouGenerator f := by
  simp only [ouGenerator_eq_gibbsGenerator, gibbsGenerator_const_smul]

/-- The Ornstein–Uhlenbeck generator commutes with negation. -/
@[simp]
theorem ouGenerator_neg (f : EuclideanSpace ℝ ι → ℝ) : ouGenerator (-f) = -ouGenerator f := by
  simp only [ouGenerator_eq_gibbsGenerator, gibbsGenerator_neg]

/-- The Ornstein–Uhlenbeck generator commutes with subtraction of functions that are twice
differentiable at the point. -/
theorem ouGenerator_sub {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ouGenerator (f - g) x = ouGenerator f x - ouGenerator g x := by
  simp only [ouGenerator_eq_gibbsGenerator, gibbsGenerator_sub hf hg]

/-- The Ornstein–Uhlenbeck generator of a function of class `C²` is continuous. -/
theorem _root_.ContDiff.continuous_ouGenerator {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (ouGenerator f) := by
  rw [ouGenerator_eq_gibbsGenerator]
  exact ((contDiff_norm_sq ℝ).div_const 2).continuous_gibbsGenerator hf

/-- If `‖Df(y)‖ ≤ C₁ (1 + ‖y‖) ^ m₁` and `‖D²f(y)‖ ≤ C₂ (1 + ‖y‖) ^ m₂` for every `y`, then the
Ornstein–Uhlenbeck generator grows at most polynomially:
`‖L f y‖ ≤ (card ι * C₂ + C₁) (1 + ‖y‖) ^ max m₂ (m₁ + 1)`. -/
theorem norm_ouGenerator_le {f : EuclideanSpace ℝ ι → ℝ} {C₁ C₂ : ℝ} {m₁ m₂ : ℕ}
    (hf₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ C₁ * (1 + ‖y‖) ^ m₁)
    (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C₂ * (1 + ‖y‖) ^ m₂) (y : EuclideanSpace ℝ ι) :
    ‖ouGenerator f y‖ ≤ (Fintype.card ι * C₂ + C₁) * (1 + ‖y‖) ^ max m₂ (m₁ + 1) := by
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (hf₁ 0)
  have hC₂ : 0 ≤ C₂ := by simpa using (norm_nonneg _).trans (hf₂ 0)
  have hy : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hΔ : ‖Δ f y‖ ≤ Fintype.card ι * (C₂ * (1 + ‖y‖) ^ m₂) := by
    simpa only [finrank_euclideanSpace] using (norm_laplacian_le_norm_iteratedFDeriv_two f y).trans
      (mul_le_mul_of_nonneg_left (hf₂ y) (Nat.cast_nonneg _))
  have hD : ‖fderiv ℝ f y y‖ ≤ C₁ * ((1 + ‖y‖) ^ m₁ * ‖y‖) :=
    ((fderiv ℝ f y).le_opNorm y).trans ((mul_le_mul_of_nonneg_right (hf₁ y)
      (norm_nonneg y)).trans_eq (mul_assoc _ _ _))
  have h₁ : (1 + ‖y‖) ^ m₂ ≤ (1 + ‖y‖) ^ max m₂ (m₁ + 1) := pow_le_pow_right₀ hy (le_max_left _ _)
  have h₂ : (1 + ‖y‖) ^ m₁ * ‖y‖ ≤ (1 + ‖y‖) ^ max m₂ (m₁ + 1) := by
    refine le_trans ?_ (pow_le_pow_right₀ hy (le_max_right _ _))
    rw [pow_succ]
    gcongr
    linarith
  rw [ouGenerator_eq_laplacian_sub_fderiv]
  calc ‖Δ f y - fderiv ℝ f y y‖ ≤ Fintype.card ι * (C₂ * (1 + ‖y‖) ^ m₂) +
        C₁ * ((1 + ‖y‖) ^ m₁ * ‖y‖) := (norm_sub_le _ _).trans (add_le_add hΔ hD)
    _ ≤ Fintype.card ι * (C₂ * (1 + ‖y‖) ^ max m₂ (m₁ + 1)) +
        C₁ * (1 + ‖y‖) ^ max m₂ (m₁ + 1) := by gcongr
    _ = _ := by ring

end TauCeti.Probability
