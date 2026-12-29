/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Normalization
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Singular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.Birational
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The projective model of a singular Weierstrass curve is a rational curve

Let `W` be a Weierstrass curve over a field `k` with a singular point `(x₀, y₀) ∈ k²`. Its
projective model `E = W.projModel`, the cubic
`Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³` in `ℙ²_k`, is a curve over `k`
(`WeierstrassCurve.isCurveOver_projModel`), and its function field is the rational function field
`k(z)` of the slope `z = (y - y₀) / (x - x₀)` at the singular point
(`WeierstrassCurve.Affine.ratFuncEquivFunctionFieldOfIsSingular`). So `E` has the function field of
the projective line `ℙ¹_k`, its normalization is `ℙ¹_k`, and its normalization genus
`dim_k H¹(E^ν, 𝒪)` is zero. The arithmetic genus `dim_k H¹(E, 𝒪_E)` of a plane cubic is one, so a
singular cubic is the standard example of a curve whose normalization genus is smaller than its
arithmetic genus, and of birational curves (`E` and `ℙ¹_k`) with different arithmetic genera.

The basic example is the **nodal cubic** `Y²Z = X²(X + Z)`, the projective model of
`y² = x³ + x²` (`WeierstrassCurve.nodalCubic`), singular at the origin. With `t` the slope `y / x`,
it is parametrized by `x = t² - 1`, `y = t(t² - 1)`.

## Main results

In the namespace `WeierstrassCurve`, for `W` singular at a point `(x₀, y₀)` over `k`:

* `ratFuncEquivProjModelFunctionFieldOfIsSingular`: the function field of `W.projModel` is
  `k(X)`, as a `k`-algebra.
* `normalizationGenus_projModel_of_isSingular`: the normalization genus of `W.projModel` is zero.
* `exists_normalization_projModel_iso_projectiveLine_of_isSingular`: the normalization of
  `W.projModel` is isomorphic to the projective line over `k`.
* `nonempty_algEquiv_functionField_projModel_projectiveLine_of_isSingular`: `W.projModel` and the
  projective line have `k`-isomorphic function fields.

For the nodal cubic:

* `isSingular_nodalCubic`: `y² = x³ + x²` is singular at the origin.
* `ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericX` and
  `ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericY`: the parametrization
  `x = t² - 1`, `y = t(t² - 1)`.
* `normalizationGenus_projModel_nodalCubic`: the nodal cubic has normalization genus zero, the
  genus of `ℙ¹_k`.

## Implementation notes

The function field of `W.projModel` carries two `k`-algebra structures: the one transported from
the affine function field (`WeierstrassCurve.projModelFunctionFieldAlgebra`) and the one defined by
the structure morphism (`AlgebraicGeometry.Scheme.functionFieldBaseAlgebra`). They agree up to the
isomorphism `WeierstrassCurve.projModelFunctionFieldBaseAlgEquiv`. This file uses the second, the
structure for which the curve theory (normalization genus, the projective line) is stated.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.1.6.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example I.4.9.1 and
  Exercise IV.1.8.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace WeierstrassCurve

universe u

variable {k : Type u} [Field k] (W : WeierstrassCurve k) {x₀ y₀ : k}

/-- **The function field of a singular projective Weierstrass cubic is rational**: if `W` has a
singular point `(x₀, y₀)` over `k`, the `k`-isomorphism from `k(X)` to the function field of
`W.projModel` sending `X` to the slope `(y - y₀) / (x - x₀)` at the singular point. -/
noncomputable def ratFuncEquivProjModelFunctionFieldOfIsSingular
    (hs : W.toAffine.IsSingular x₀ y₀) : RatFunc k ≃ₐ[k] W.projModel.functionField :=
  (Affine.ratFuncEquivFunctionFieldOfIsSingular hs).trans W.projModelFunctionFieldBaseAlgEquiv.symm

/-- The isomorphism `ratFuncEquivProjModelFunctionFieldOfIsSingular` is the affine isomorphism
`Affine.ratFuncEquivFunctionFieldOfIsSingular` followed by the identification of function fields
`projModelFunctionFieldEquiv`. -/
@[simp]
theorem projModelFunctionFieldEquiv_ratFuncEquivProjModelFunctionFieldOfIsSingular
    (hs : W.toAffine.IsSingular x₀ y₀) (f : RatFunc k) :
    W.projModelFunctionFieldEquiv (W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs f) =
      Affine.ratFuncEquivFunctionFieldOfIsSingular hs f := by
  rw [← projModelFunctionFieldBaseAlgEquiv_apply, ratFuncEquivProjModelFunctionFieldOfIsSingular,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]

/-- At a rational singular point, `k` is integrally closed in the function field of
`W.projModel`, as it is in `k(X)`. -/
theorem isIntegrallyClosedIn_functionField_projModel_of_isSingular
    (hs : W.toAffine.IsSingular x₀ y₀) : IsIntegrallyClosedIn k W.projModel.functionField :=
  (W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs).isIntegrallyClosedIn.mp inferInstance

/-- **A singular projective Weierstrass cubic has normalization genus zero**: if `W` has a singular
point over `k`, the normalization of `W.projModel` has `dim_k H¹(E^ν, 𝒪) = 0`, the genus of
`k(X)`. -/
theorem normalizationGenus_projModel_of_isSingular (hs : W.toAffine.IsSingular x₀ y₀) :
    W.projModel.normalizationGenus k = 0 := by
  let e := W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs
  rw [Scheme.normalizationGenus_eq_genus_functionField
      (W.isIntegrallyClosedIn_functionField_projModel_of_isSingular hs),
    ← TauCeti.genus_ratFunc k]
  exact TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes

/-- **The normalization of a singular projective Weierstrass cubic is the projective line**: if
`W` has a singular point over `k`, the normalization of `W.projModel` in its function field is
isomorphic to `ℙ¹_k` over `k`, being a regular proper curve with function field `k(X)`. -/
theorem exists_normalization_projModel_iso_projectiveLine_of_isSingular
    (hs : W.toAffine.IsSingular x₀ y₀) :
    ∃ e : (W.projModel.fromSpecStalk (genericPoint W.projModel)).normalization ≅
      projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have := Scheme.IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := W.projModel)
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W.projModel ↘ Spec (.of k))
  have : (W.projModel.fromSpecStalk (genericPoint W.projModel)).normalization.IsCurveOver k :=
    Scheme.IsCurveOver.isCurveOver_normalization k
  exact ⟨Scheme.isoProjectiveLine _ ((W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs).trans
    ((W.projModel.fromSpecStalk (genericPoint W.projModel)).fromNormalization.functionFieldAlgEquiv
      k)), inferInstance⟩

/-- **A singular projective Weierstrass cubic has the function field of the projective line**: if
`W` has a singular point over `k`, the function fields of `W.projModel` and of `ℙ¹_k` are
`k`-isomorphic. For the nodal cubic `Y²Z = X²(X + Z)` this is the birational equivalence with
`ℙ¹_k` given by `x = t² - 1`, `y = t(t² - 1)`. -/
theorem nonempty_algEquiv_functionField_projModel_projectiveLine_of_isSingular
    (hs : W.toAffine.IsSingular x₀ y₀) :
    Nonempty (W.projModel.functionField ≃ₐ[k] (projectiveLine k).functionField) :=
  ⟨(W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs).symm.trans
    (projectiveLine.functionFieldEquiv k).symm⟩

/-! ### The nodal cubic -/

variable (k) in
/-- **The nodal cubic** `y² = x³ + x²`, whose projective model is `Y²Z = X²(X + Z)`: the Weierstrass
curve with `a₂ = 1` and all other coefficients zero. It is singular at the origin
(`isSingular_nodalCubic`); away from characteristic two the two tangent lines `y = ± x` there are
distinct, so the singularity is a node. -/
@[expose, simps]
def nodalCubic : WeierstrassCurve k where
  a₁ := 0
  a₂ := 1
  a₃ := 0
  a₄ := 0
  a₆ := 0

/-- The nodal cubic `y² = x³ + x²` is singular at the origin. -/
theorem isSingular_nodalCubic : (nodalCubic k).toAffine.IsSingular 0 0 := by
  simp

/-- The tangent quadratic `X² + a₁ X - (3x₀ + a₂)` of the nodal cubic at the origin is `X² - 1`. -/
private theorem tangentQuadratic_nodalCubic :
    (RatFunc.X ^ 2 + RatFunc.C (nodalCubic k).toAffine.a₁ * RatFunc.X -
      RatFunc.C (3 * 0 + (nodalCubic k).toAffine.a₂) : RatFunc k) = RatFunc.X ^ 2 - 1 := by
  simp

/-- **The parametrization of the nodal cubic, `x = t² - 1`**: the identification of `k(t)` with the
function field of `y² = x³ + x²`, `t` being the slope `y / x`, sends `t² - 1` to `x`. -/
theorem ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericX :
    (Affine.ratFuncEquivFunctionFieldOfIsSingular isSingular_nodalCubic).symm
      (nodalCubic k).toAffine.genericX = RatFunc.X ^ 2 - 1 := by
  have h := Affine.ratFuncEquivFunctionFieldOfIsSingular_tangentQuadratic
    (isSingular_nodalCubic (k := k))
  rw [tangentQuadratic_nodalCubic, map_zero, sub_zero] at h
  rw [AlgEquiv.symm_apply_eq, h]

/-- **The parametrization of the nodal cubic, `y = t(t² - 1)`**: the identification of `k(t)` with
the function field of `y² = x³ + x²`, `t` being the slope `y / x`, sends `t(t² - 1)` to `y`. -/
theorem ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericY :
    (Affine.ratFuncEquivFunctionFieldOfIsSingular isSingular_nodalCubic).symm
      (nodalCubic k).toAffine.genericY = RatFunc.X * (RatFunc.X ^ 2 - 1) := by
  have h := Affine.ratFuncEquivFunctionFieldOfIsSingular_X_mul_tangentQuadratic
    (isSingular_nodalCubic (k := k))
  rw [tangentQuadratic_nodalCubic, map_zero, sub_zero] at h
  rw [AlgEquiv.symm_apply_eq, h]

/-- **The nodal cubic has normalization genus zero**, the genus of the projective line, with which
it shares its function field: `dim_k H¹(E^ν, 𝒪) = 0 = dim_k H¹(ℙ¹_k, 𝒪)` for the projective model
`E` of `y² = x³ + x²`. -/
theorem normalizationGenus_projModel_nodalCubic :
    (nodalCubic k).projModel.normalizationGenus k = (projectiveLine k).genus k := by
  rw [(nodalCubic k).normalizationGenus_projModel_of_isSingular isSingular_nodalCubic,
    projectiveLine.genus_eq_zero]

end WeierstrassCurve
