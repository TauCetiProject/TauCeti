/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Normalization
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Birational invariance of the genus of a regular curve and of the normalization genus

A regular curve over a field `k` is determined by its function field: two regular curves `X` and
`Y` over `k` with `k(X) ≃ₐ[k] k(Y)` are isomorphic over `k`
(`AlgebraicGeometry.Scheme.isoOfFunctionFieldAlgEquiv`). Hence their genera `dim_k H¹(X, 𝒪_X)`
and `dim_k H¹(Y, 𝒪_Y)` agree.

The normalization `X^ν` of an arbitrary curve `X` over `k` is a regular curve with the function
field `k(X)`, so the normalization genus `dim_k H¹(X^ν, 𝒪)`
(`AlgebraicGeometry.Scheme.normalizationGenus`) is the genus of every regular curve birational to
`X`. In particular curves with `k`-isomorphic function fields have the same normalization genus,
although their arithmetic genera can differ: the projective nodal cubic and `ℙ¹` share the function
field `k(t)` and the normalization genus `0`, while the nodal cubic has arithmetic genus `1`.

When `k` is integrally closed in `k(X)`, for instance when `k` is algebraically closed, the
normalization genus is the genus of the function field `k(X)` defined through Riemann's theorem,
because on the regular curve `X^ν` the two genera agree
(`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.genus_eq_genus_functionField`).

## Main results

* `AlgebraicGeometry.Scheme.genus_eq_of_algEquiv`: regular curves over `k` with `k`-isomorphic
  function fields have the same genus.
* `AlgebraicGeometry.Scheme.normalizationGenus_eq_genus_of_algEquiv`: the normalization genus of a
  curve is the genus of any regular curve with a `k`-isomorphic function field.
* `AlgebraicGeometry.Scheme.normalizationGenus_eq_genus`: the normalization genus of a regular
  curve is its genus.
* `AlgebraicGeometry.Scheme.normalizationGenus_eq_of_algEquiv`: **the normalization genus is a
  birational invariant**: curves over `k` with `k`-isomorphic function fields have the same
  normalization genus.
* `AlgebraicGeometry.Scheme.normalizationGenus_eq_genus_functionField`: when `k` is integrally
  closed in `k(X)`, the normalization genus of `X` is the genus of the function field `k(X)`.
* `AlgebraicGeometry.Scheme.exists_normalization_iso_projectiveLine_of_algEquiv`: a curve over `k`
  with rational function field has normalization `ℙ¹_k`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Corollary I.6.12 (a regular projective curve is
  determined by its function field) and Exercise IV.1.8 (the arithmetic genus and the genus of the
  normalization).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Appendix B.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k]

/-- **Birational regular curves have the same genus.** If `X` and `Y` are curves over `k` whose
local rings at the closed points are discrete valuation rings, and `k(X) ≃ₐ[k] k(Y)`, then
`dim_k H¹(X, 𝒪_X) = dim_k H¹(Y, 𝒪_Y)`: the isomorphism of function fields is induced by an
isomorphism `X ≅ Y` over `k`. -/
theorem genus_eq_of_algEquiv
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))]
    (e : X.functionField ≃ₐ[k] Y.functionField) : X.genus k = Y.genus k :=
  genus_eq_of_isIso k (isoOfFunctionFieldAlgEquiv (IsCurveOver.valuationRing_stalk k X)
    (IsCurveOver.valuationRing_stalk k Y) e.symm).hom

/-- **The normalization genus is the genus of a regular birational model.** If `X` is a curve over
`k` and `Y` is a curve over `k` whose local rings at the closed points are discrete valuation
rings, with `k(X) ≃ₐ[k] k(Y)`, then the normalization genus of `X` is the genus
`dim_k H¹(Y, 𝒪_Y)` of `Y`. -/
theorem normalizationGenus_eq_genus_of_algEquiv
    [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))]
    (e : X.functionField ≃ₐ[k] Y.functionField) : X.normalizationGenus k = Y.genus k := by
  have := IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := X)
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  rw [normalizationGenus_def]
  exact genus_eq_of_algEquiv
    (((X.fromSpecStalk (genericPoint X)).fromNormalization.functionFieldAlgEquiv k).symm.trans e)

/-- **The normalization genus of a regular curve is its genus.** For a curve `X` over `k` whose
local rings at the closed points are discrete valuation rings, the normalization genus of `X` is
`dim_k H¹(X, 𝒪_X)`. -/
@[simp]
theorem normalizationGenus_eq_genus
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))] :
    X.normalizationGenus k = X.genus k :=
  normalizationGenus_eq_genus_of_algEquiv AlgEquiv.refl

/-- **The normalization genus is a birational invariant.** Curves `X` and `Y` over `k` with
`k(X) ≃ₐ[k] k(Y)` have the same normalization genus: their normalizations are regular curves over
`k` with `k`-isomorphic function fields. The arithmetic genera of `X` and `Y` can differ. -/
theorem normalizationGenus_eq_of_algEquiv (e : X.functionField ≃ₐ[k] Y.functionField) :
    X.normalizationGenus k = Y.normalizationGenus k := by
  have := IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := Y)
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (Y ↘ Spec (.of k))
  rw [normalizationGenus_def k Y]
  exact normalizationGenus_eq_genus_of_algEquiv
    (e.trans ((Y.fromSpecStalk (genericPoint Y)).fromNormalization.functionFieldAlgEquiv k))

/-- **The normalization genus is the genus of the function field.** If `k` is integrally closed in
the function field `k(X)` of a curve `X` over `k`, for instance if `k` is algebraically closed, then
the normalization genus of `X` is the genus of `k(X)` defined through Riemann's theorem. -/
theorem normalizationGenus_eq_genus_functionField (hk : IsIntegrallyClosedIn k X.functionField) :
    X.normalizationGenus k = TauCeti.genus k X.functionField := by
  let N := (X.fromSpecStalk (genericPoint X)).normalization
  have := IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := X)
  have : IsNoetherian N := IsCurveOver.isNoetherian k N
  have : N.IsSeparated := IsSeparated.of_isSeparated (N ↘ Spec (.of k))
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  let e := (X.fromSpecStalk (genericPoint X)).fromNormalization.functionFieldAlgEquiv k
  rw [normalizationGenus_def, SchemeWeilDivisor.genus_eq_genus_functionField
    (IsCurveOver.valuativeCriterion_existence k N) (IsCurveOver.coheight_le_one (k := k))
    IsCurveOver.isFunctionField (e.isIntegrallyClosedIn.mp hk)]
  exact TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes

/-- **A curve with rational function field has normalization `ℙ¹_k`.** If `X` is a curve over `k`
and `e : k(t) ≃ₐ[k] k(X)` identifies the rational function field with its function field, the
normalization of `X` in its function field is isomorphic to `ℙ¹_k` over `k`: it is a regular proper
curve with function field `k(X) ≅ k(t)` (`AlgebraicGeometry.Scheme.isoProjectiveLine`). -/
theorem exists_normalization_iso_projectiveLine_of_algEquiv
    (e : RatFunc k ≃ₐ[k] X.functionField) :
    ∃ i : (X.fromSpecStalk (genericPoint X)).normalization ≅ projectiveLine k,
      i.hom.IsOver (Spec (.of k)) := by
  have := IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := X)
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  exact ⟨isoProjectiveLine _
    (e.trans ((X.fromSpecStalk (genericPoint X)).fromNormalization.functionFieldAlgEquiv k)),
    inferInstance⟩

end AlgebraicGeometry.Scheme
