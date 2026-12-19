/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization

/-!
# The Cauchy–Riemann linearization of a map into a product

Let `J₁` and `J₂` be fields of endomorphisms on `V₁` and `V₂`, and let `J` act on `V₁ × V₂` by the
block field `(y₁, y₂) ↦ J₁ y₁ × J₂ y₂` near the point `(u₁ x, u₂ x)`. For a map
`u = (u₁, u₂) : U → V₁ × V₂` and a direction `ξ = (ξ₁, ξ₂)`, the local-coordinate Cauchy–Riemann
linearization of `u` in the direction `ξ` is the pair of the linearizations of the components:

`D_u ξ = (D_{u₁} ξ₁, D_{u₂} ξ₂)`

(`TauCeti.cauchyRiemannLinearization_prodMk`), and likewise for the half-normalized linearization
(`TauCeti.normalizedCauchyRiemannLinearization_prodMk`). No Cauchy–Riemann equation is assumed:
each of the three terms `dξ ∘ j`, `J(u) ∘ dξ` and `(dJ(u) ξ) ∘ du` of the linearization splits,
the last one because the derivative of a block field is the block field of the derivatives.

This is the coordinate form of the splitting of the linearized operator of a curve in a product
manifold with a product almost complex structure, used to reduce the linearized operator of a
curve in `P × M` to those of its two components.

## Main results

* `TauCeti.cauchyRiemannLinearization_prodMk`: the linearization of a map into a product for a
  block field is the pair of the linearizations of the components.
* `TauCeti.normalizedCauchyRiemannLinearization_prodMk`: the same for the half-normalized
  linearization.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator).
-/

public section

namespace TauCeti

open ContinuousLinearMap Filter
open scoped Topology

variable {U V₁ V₂ : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {j : U →L[ℝ] U} {J : V₁ × V₂ → V₁ × V₂ →L[ℝ] V₁ × V₂}
  {J₁ : V₁ → V₁ →L[ℝ] V₁} {J₂ : V₂ → V₂ →L[ℝ] V₂}
  {u₁ ξ₁ : U → V₁} {u₂ ξ₂ : U → V₂} {x : U}

/-- **The linearization of a map into a product.** If `J` is the block field
`(y₁, y₂) ↦ J₁ y₁ × J₂ y₂` near `(u₁ x, u₂ x)`, then the Cauchy–Riemann linearization of
`u = (u₁, u₂)` in the direction `ξ = (ξ₁, ξ₂)` is the pair of the linearizations of `u₁` in the
direction `ξ₁` for `J₁` and of `u₂` in the direction `ξ₂` for `J₂`. -/
theorem cauchyRiemannLinearization_prodMk
    (hJ : J =ᶠ[𝓝 (u₁ x, u₂ x)] fun y ↦ (J₁ y.1).prodMap (J₂ y.2))
    (hJ₁ : DifferentiableAt ℝ J₁ (u₁ x)) (hJ₂ : DifferentiableAt ℝ J₂ (u₂ x))
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hξ₁ : DifferentiableAt ℝ ξ₁ x) (hξ₂ : DifferentiableAt ℝ ξ₂ x) :
    cauchyRiemannLinearization j J (fun z ↦ (u₁ z, u₂ z)) (fun z ↦ (ξ₁ z, ξ₂ z)) x =
      (cauchyRiemannLinearization j J₁ u₁ ξ₁ x).prod
        (cauchyRiemannLinearization j J₂ u₂ ξ₂ x) := by
  -- The block field is `prodMapL` applied to `(J₁ y.1, J₂ y.2)`, so its derivative is the block
  -- field of the derivatives.
  have hdJ : fderiv ℝ J (u₁ x, u₂ x) =
      (prodMapL ℝ V₁ V₁ V₂ V₂).comp ((fderiv ℝ J₁ (u₁ x)).prodMap (fderiv ℝ J₂ (u₂ x))) :=
    hJ.fderiv_eq.trans ((prodMapL ℝ V₁ V₁ V₂ V₂).hasFDerivAt.comp (u₁ x, u₂ x)
      (hJ₁.hasFDerivAt.prodMap (u₁ x, u₂ x) hJ₂.hasFDerivAt)).fderiv
  ext v <;>
  simp [cauchyRiemannLinearization_apply, hJ.self_of_nhds, hdJ, hu₁.fderiv_prodMk hu₂,
    hξ₁.fderiv_prodMk hξ₂]

/-- **The normalized linearization of a map into a product.** If `J` is the block field
`(y₁, y₂) ↦ J₁ y₁ × J₂ y₂` near `(u₁ x, u₂ x)`, then the half-normalized Cauchy–Riemann
linearization of `u = (u₁, u₂)` in the direction `ξ = (ξ₁, ξ₂)` is the pair of the normalized
linearizations of the components. -/
theorem normalizedCauchyRiemannLinearization_prodMk
    (hJ : J =ᶠ[𝓝 (u₁ x, u₂ x)] fun y ↦ (J₁ y.1).prodMap (J₂ y.2))
    (hJ₁ : DifferentiableAt ℝ J₁ (u₁ x)) (hJ₂ : DifferentiableAt ℝ J₂ (u₂ x))
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hξ₁ : DifferentiableAt ℝ ξ₁ x) (hξ₂ : DifferentiableAt ℝ ξ₂ x) :
    normalizedCauchyRiemannLinearization j J (fun z ↦ (u₁ z, u₂ z)) (fun z ↦ (ξ₁ z, ξ₂ z)) x =
      (normalizedCauchyRiemannLinearization j J₁ u₁ ξ₁ x).prod
        (normalizedCauchyRiemannLinearization j J₂ u₂ ξ₂ x) := by
  ext v <;>
  simp [normalizedCauchyRiemannLinearization_apply, hJ.self_of_nhds,
    cauchyRiemannLinearization_prodMk hJ hJ₁ hJ₂ hu₁ hu₂ hξ₁ hξ₂]

end TauCeti
