/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Ornstein–Uhlenbeck generator

The generator of the Ornstein–Uhlenbeck semigroup on `EuclideanSpace ℝ ι` is the second order
differential operator `L f = Δ f - ⟪x, ∇ f⟫`, the Laplacian minus the derivative along the radial
field `x`. With this sign `L` is negative semidefinite on `L²` of the standard Gaussian law, which
it leaves invariant. Some sources write the operator with the opposite sign, as `⟪x, ∇ f⟫ - Δ f`.

The drift term `⟪x, ∇ f x⟫` is the derivative of `f` at `x` in the direction `x`
(`TauCeti.Probability.ouGenerator_eq_laplacian_sub_fderiv`), so `L` can be computed from Fréchet
derivatives alone. On twice differentiable functions `L` is linear.

## Main definitions

* `TauCeti.Probability.ouGenerator`: the Ornstein–Uhlenbeck operator `Δ f - ⟪x, ∇ f⟫`.

## Main statements

* `TauCeti.Probability.ouGenerator_eq_laplacian_sub_fderiv`: `L f x = Δ f x - Df(x) x`.
* `TauCeti.Probability.ouGenerator_eq_sum`: `L f x = ∑ i, (∂ᵢ² f x - xᵢ ∂ᵢ f x)`.
* `TauCeti.Probability.ouGenerator_add`, `TauCeti.Probability.ouGenerator_smul`,
  `TauCeti.Probability.ouGenerator_neg`, `TauCeti.Probability.ouGenerator_sub`: linearity on
  twice differentiable functions.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Example 8.13.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §11.3.
-/

public section

open InnerProductSpace Laplacian
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The Ornstein–Uhlenbeck generator `L f x = Δ f x - ⟪x, ∇ f x⟫`. -/
noncomputable def ouGenerator (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Δ f x - ⟪x, ∇ f x⟫

/-- The Ornstein–Uhlenbeck generator is the Laplacian minus the gradient along `x`. -/
theorem ouGenerator_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ouGenerator f x = Δ f x - ⟪x, ∇ f x⟫ := (rfl)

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

/-- The Ornstein–Uhlenbeck generator annihilates constants. -/
@[simp]
theorem ouGenerator_const (c : ℝ) :
    ouGenerator (fun _ : EuclideanSpace ℝ ι ↦ c) = 0 := by
  ext x
  simp [ouGenerator_eq_laplacian_sub_fderiv]

/-- The Ornstein–Uhlenbeck generator is additive on functions that are twice differentiable at
the point. -/
theorem ouGenerator_add {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ouGenerator (f + g) x = ouGenerator f x + ouGenerator g x := by
  simp only [ouGenerator_eq_laplacian_sub_fderiv, hf.laplacian_add hg,
    fderiv_add (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

/-- The Ornstein–Uhlenbeck generator commutes with scalar multiplication on functions that are
twice differentiable at the point. -/
theorem ouGenerator_smul (c : ℝ) {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) :
    ouGenerator (c • f) x = c * ouGenerator f x := by
  simp only [ouGenerator_eq_laplacian_sub_fderiv, laplacian_smul c hf,
    fderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Ornstein–Uhlenbeck generator commutes with negation. -/
@[simp]
theorem ouGenerator_neg (f : EuclideanSpace ℝ ι → ℝ) : ouGenerator (-f) = -ouGenerator f := by
  ext x
  simp only [ouGenerator_eq_laplacian_sub_fderiv, laplacian_neg, fderiv_neg, Pi.neg_apply,
    FunLike.coe_neg]
  ring

/-- The Ornstein–Uhlenbeck generator commutes with subtraction of functions that are twice
differentiable at the point. -/
theorem ouGenerator_sub {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ouGenerator (f - g) x = ouGenerator f x - ouGenerator g x := by
  have hg' : ContDiffAt ℝ 2 (-g) x := hg.neg
  rw [sub_eq_add_neg, ouGenerator_add hf hg', ouGenerator_neg, Pi.neg_apply, ← sub_eq_add_neg]

end TauCeti.Probability
