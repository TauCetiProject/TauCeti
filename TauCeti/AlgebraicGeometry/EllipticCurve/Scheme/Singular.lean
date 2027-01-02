/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Normalization
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Normalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Singular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.Birational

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
it is parametrized by `x = t² - 1`, `y = t(t² - 1)`
(`WeierstrassCurve.ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericX` and
`WeierstrassCurve.ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericY`).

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

* `normalizationGenus_projModel_nodalCubic_eq_genus_projectiveLine`: the nodal cubic has
  normalization genus zero, the genus of `ℙ¹_k`.

## Implementation notes

The function field of `W.projModel` carries two `k`-algebra structures: the one transported from
the affine function field (`WeierstrassCurve.projModelFunctionFieldAlgebra`) and the one defined by
the structure morphism (`AlgebraicGeometry.Scheme.functionFieldBaseAlgebra`). Their structure
maps coincide (`WeierstrassCurve.projModelFunctionFieldEquiv_baseRingToFunctionField`), but the
instances are not syntactically the same. The equivalence
`WeierstrassCurve.projModelFunctionFieldBaseAlgEquiv` compares the second structure with the affine
function field. This file uses the second structure, for which the curve theory (normalization
genus, the projective line) is stated.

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

/-- The inverse projective slope isomorphism is the affine inverse after identifying the
projective and affine function fields. -/
@[simp]
theorem ratFuncEquivProjModelFunctionFieldOfIsSingular_symm_apply
    (hs : W.toAffine.IsSingular x₀ y₀) (f : W.projModel.functionField) :
    (W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs).symm f =
      (Affine.ratFuncEquivFunctionFieldOfIsSingular hs).symm (W.projModelFunctionFieldEquiv f) := by
  simp only [ratFuncEquivProjModelFunctionFieldOfIsSingular, AlgEquiv.symm_trans_apply,
    AlgEquiv.symm_symm, projModelFunctionFieldBaseAlgEquiv_apply]

/-- **A singular projective Weierstrass cubic has normalization genus zero**: if `W` has a singular
point over `k`, the normalization of `W.projModel` has `dim_k H¹(E^ν, 𝒪) = 0`, the genus of
`k(X)`. -/
theorem normalizationGenus_projModel_of_isSingular (hs : W.toAffine.IsSingular x₀ y₀) :
    W.projModel.normalizationGenus k = 0 :=
  Scheme.normalizationGenus_eq_zero_of_algEquiv
    (W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs)

/-- **The normalization of a singular projective Weierstrass cubic is the projective line**: if
`W` has a singular point over `k`, the normalization of `W.projModel` in its function field is
isomorphic to `ℙ¹_k` over `k`, being a regular proper curve with function field `k(X)`. -/
theorem exists_normalization_projModel_iso_projectiveLine_of_isSingular
    (hs : W.toAffine.IsSingular x₀ y₀) :
    ∃ e : (W.projModel.fromSpecStalk (genericPoint W.projModel)).normalization ≅
      projectiveLine k, e.hom.IsOver (Spec (.of k)) :=
  Scheme.exists_normalization_iso_projectiveLine_of_algEquiv
    (W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs)

/-- **A singular projective Weierstrass cubic has the function field of the projective line**: if
`W` has a singular point over `k`, the function fields of `W.projModel` and of `ℙ¹_k` are
`k`-isomorphic. An explicit isomorphism is `ratFuncEquivProjModelFunctionFieldOfIsSingular`; for
the nodal cubic its formulas `x = t² - 1`, `y = t(t² - 1)` are
`ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericX` and
`ratFuncEquivFunctionFieldOfIsSingular_nodalCubic_symm_genericY`. -/
theorem nonempty_algEquiv_functionField_projModel_projectiveLine_of_isSingular
    (hs : W.toAffine.IsSingular x₀ y₀) :
    Nonempty (W.projModel.functionField ≃ₐ[k] (projectiveLine k).functionField) :=
  ⟨(W.ratFuncEquivProjModelFunctionFieldOfIsSingular hs).symm.trans
    (projectiveLine.functionFieldEquiv k).symm⟩

/-! ### The nodal cubic -/

/-- **The nodal cubic has normalization genus zero**, the genus of the projective line, with which
it shares its function field: `dim_k H¹(E^ν, 𝒪) = 0 = dim_k H¹(ℙ¹_k, 𝒪)` for the projective model
`E` of `y² = x³ + x²`. -/
theorem normalizationGenus_projModel_nodalCubic_eq_genus_projectiveLine :
    (nodalCubic k).projModel.normalizationGenus k = (projectiveLine k).genus k := by
  rw [(nodalCubic k).normalizationGenus_projModel_of_isSingular isSingular_nodalCubic,
    projectiveLine.genus_eq_zero]

end WeierstrassCurve
