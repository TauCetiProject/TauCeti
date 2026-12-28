/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# A genus drop obstructs regularity after extension of the base field

Let `X` be a proper, geometrically integral curve over a field `k` whose codimension-one local
rings are discrete valuation rings, for instance the regular proper model of a function field
`F / k` with a separating element and exact constants, and let `X_K = X ×_k Spec K` be its base
change to a field extension `K / k`. This file shows that if `X_K` is a regular scheme, then the
function field `K(X_K)` has the genus of `k(X)`. The base change need not be smooth, and `K / k`
need not be separable or algebraic.

Indeed, `X_K` is then again a proper integral curve, now with discrete valuation rings as its
codimension-one local rings, and geometrically integral over `K`. On both curves the genus
`dim H¹(𝒪)` is the genus of the function field
(`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.genus_eq_genus_functionField`), and flat base change
of cohomology gives `dim_K H¹(X_K, 𝒪) = dim_k H¹(X, 𝒪)`
(`TauCeti.AlgebraicGeometry.genus_eq_of_isPullback_of_isProper`).

For algebraic `K / k` the function field of `X_K` is the compositum `F · K`
(`TauCeti.AlgebraicGeometry.nonempty_functionField_algEquiv_of_isPullback`). So if the genus of
`F` drops under an algebraic extension `K / k` of the constants, the base change `X_K` is not
regular: `X` is regular but not geometrically regular. Over an imperfect field this happens for
the regular model of `y ^ 2 = x ^ p - t` over `𝔽_p(t)`, whose genus drops after adjoining
`t ^ (1 / p)` (`TauCeti.GenusDrop.genus_lt_genus`). Since smoothness is preserved by base change and
smooth schemes are regular, this refines the fact that such a curve is not smooth
(`AlgebraicGeometry.Scheme.exists_codimensionOnePoint_notMem_smoothLocus_of_genus_lt`).

## Main results

* `TauCeti.AlgebraicGeometry.genus_functionField_eq_of_isPullback_of_isRegular`: a regular base
  change keeps the genus of the function field.
* `TauCeti.AlgebraicGeometry.not_isRegular_of_isPullback_of_genus_lt`: if the genus of `F` drops
  under an algebraic constant field extension `K / k`, the base change to `K` of a geometrically
  integral proper curve with function field `F` and discrete valuation rings as codimension-one
  local rings is not regular.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Proposition III.9.3 (flat base change).
* [The Stacks Project, Section 33.12, Geometrically regular schemes](https://stacks.math.columbia.edu/tag/038U).
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- On a curve whose codimension-one local rings are discrete valuation rings and whose base field
is algebraically closed in its function field, the genus `dim H¹(𝒪)` is the genus of the function
field. -/
private theorem genus_eq_genus_functionField_of_isCurveOver {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    (hk : IsIntegrallyClosedIn k X.functionField) :
    haveI := finiteDimensional_cohomology_one_trivial_of_isProper k (X := X)
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
    X.genus k = genus k X.functionField := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  exact SchemeWeilDivisor.genus_eq_genus_functionField
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k)) Scheme.IsCurveOver.isFunctionField hk

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
/-- **A regular base change keeps the genus.** Let `X` be a geometrically integral proper curve
over `k` whose codimension-one local rings are discrete valuation rings, and let
`Y = X ×_k Spec K` be its base change to a field extension `K / k`. If `Y` is a regular scheme,
the function field `K(Y)` has the genus of `k(X)`. Neither smoothness of `X` nor separability or
algebraicity of `K / k` is assumed. -/
theorem genus_functionField_eq_of_isPullback_of_isRegular [X.IsCurveOver k]
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [IsRegular Y] :
    haveI := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
    genus K Y.functionField = genus k X.functionField := by
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  have : IsProper (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) H inferInstance
  -- `Y` is a curve over `K` whose codimension-one local rings, being regular of dimension one,
  -- are discrete valuation rings.
  have : Y.IsCurveOver K := ⟨(topologicalKrullDim_eq_of_isPullback_Spec_map_of_field H).trans
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)⟩
  have (y : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (y : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (y : Y) y.property
  have := finiteDimensional_cohomology_one_trivial_of_isProper k (X := X)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  rw [← genus_eq_genus_functionField_of_isCurveOver
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral,
    ← genus_eq_genus_functionField_of_isCurveOver
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral]
  exact genus_eq_of_isPullback_of_isProper H

include H in
/-- **A genus drop forbids a regular base change.** Let `X` be a geometrically integral proper
curve over `k` whose codimension-one local rings are discrete valuation rings, with function field
`k`-isomorphic to `F`, and let `F' = F · K` for an algebraic extension `K / k`. If
`g(F' / K) < g(F / k)`, the base change `Y = X ×_k Spec K` is not a regular scheme. In particular
`X` is regular but not geometrically regular, and so not smooth over `k`. -/
theorem not_isRegular_of_isPullback_of_genus_lt [X.IsCurveOver k]
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [Algebra.IsAlgebraic k K] {F : Type*} [Field F]
    [Algebra k F] (e : F ≃ₐ[k] X.functionField) {F' : Type*} [Field F'] [Algebra K F']
    [Algebra F F'] [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F']
    (h : constantCompositum F K F' = ⊤) (hlt : genus K F' < genus k F) : ¬ IsRegular Y := by
  intro
  -- Make `F'` an extension of `k(X)` through `e⁻¹`; then `k(X) · K` and `F · K` are the same
  -- subfield of `F'`.
  let : Algebra X.functionField F' :=
    ((algebraMap F F').comp (e.symm : X.functionField →+* F)).toAlgebra
  have : IsScalarTower k X.functionField F' := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply k F F']
  have hrange : (algebraMap X.functionField F').range = (algebraMap F F').range := by
    ext z
    simp [RingHom.algebraMap_toAlgebra, e.symm.surjective.exists]
  have hX : constantCompositum X.functionField K F' = ⊤ :=
    (constantCompositum_eq_top_iff_of_range_eq _ K F' hrange).2 h
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨e'⟩ := nonempty_functionField_algEquiv_of_isPullback H hX
  refine hlt.ne ?_
  rw [genus_eq_of_ringEquiv (RingEquiv.refl K) e'.toRingEquiv e'.commutes,
    genus_functionField_eq_of_isPullback_of_isRegular H]
  exact genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes

end AlgebraicGeometry

end TauCeti
