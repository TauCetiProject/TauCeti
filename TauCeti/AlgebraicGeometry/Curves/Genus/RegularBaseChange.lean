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
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.AlgebraicGeometry.Curves.Genus.Birational
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# A genus drop obstructs regularity after extension of the base field

Let `X` be a proper, geometrically integral curve over a field `k`, for instance the regular
proper model of a function field `F / k` with a separating element and exact constants, and let
`X_K = X ×_k Spec K` be its base change to a field extension `K / k`. This file shows that if
`X_K` is a regular scheme, then the function field `K(X_K)` has the genus of `k(X)`. The base
change need not be smooth, and `K / k` need not be separable or algebraic.

Indeed, `X_K` is then again a proper integral curve, geometrically integral over `K`, and its
codimension-one local rings are discrete valuation rings. Regularity descends along the faithfully
flat projection `X_K → X` (`TauCeti.AlgebraicGeometry.IsRegular.of_flat_of_surjective`), so the
same holds on `X`. On both curves the genus `dim H¹(𝒪)` is the genus of the function field
(`AlgebraicGeometry.Scheme.normalizationGenus_eq_genus_functionField` and
`AlgebraicGeometry.Scheme.normalizationGenus_eq_genus`), and flat base change of cohomology gives
`dim_K H¹(X_K, 𝒪) = dim_k H¹(X, 𝒪)`
(`TauCeti.AlgebraicGeometry.genus_eq_of_isPullback_of_isProper`).

This adapts the argument for smooth curves in the module
`TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension`
(`TauCeti.AlgebraicGeometry.genus_functionField_eq_of_isPullback` and
`TauCeti.AlgebraicGeometry.genus_eq_genus_of_constantCompositum_eq_top_of_algEquiv`) to a regular
base change: regularity of `X_K` replaces smoothness of `X`.

For algebraic `K / k` the function field of `X_K` is the compositum `F · K`
(`TauCeti.AlgebraicGeometry.nonempty_functionField_algEquiv_of_isPullback`). So if the genus of
`F` drops under an algebraic extension `K / k` of the constants, the base change `X_K` is not
regular: `X` is not geometrically regular, even when `X` itself is regular. Over an imperfect
field this happens, for an odd prime `p`, for the regular model of `y ^ 2 = x ^ p - t` over
`𝔽_p(t)`, whose genus drops after adjoining `t ^ (1 / p)` (`TauCeti.GenusDrop.genus_lt_genus`).
Since smoothness is preserved by base change and smooth schemes are regular, this refines the fact
that such a curve is not smooth
(`AlgebraicGeometry.Scheme.exists_codimensionOnePoint_notMem_smoothLocus_of_genus_lt`).

## Main results

* `TauCeti.AlgebraicGeometry.genus_functionField_eq_of_isPullback_of_isRegular`: a regular base
  change keeps the genus of the function field.
* `TauCeti.AlgebraicGeometry.genus_eq_genus_of_isPullback_of_isRegular`: the same equality
  for any field isomorphic to the function field of the original curve.
* `TauCeti.AlgebraicGeometry.not_isRegular_of_isPullback_of_genus_lt`: if the genus of `F` drops
  under an algebraic constant field extension `K / k`, the base change to `K` of a geometrically
  integral proper curve with function field `F` is not regular.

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

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
/-- **A regular base change keeps the genus.** Let `X` be a geometrically integral proper curve
over `k`, and let `Y = X ×_k Spec K` be its base change to a field extension `K / k`. If `Y` is a
regular scheme, the function field `K(Y)` has the genus of `k(X)`. Neither smoothness of `X` nor
separability or algebraicity of `K / k` is assumed. -/
theorem genus_functionField_eq_of_isPullback_of_isRegular [X.IsCurveOver k]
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
  -- Regularity descends to `X` along the faithfully flat projection `g`, so the codimension-one
  -- local rings of `X` are discrete valuation rings as well.
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) H.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) H.flip inferInstance
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : IsRegular X := .of_flat_of_surjective g
  rw [← Scheme.normalizationGenus_eq_genus_functionField
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral,
    ← Scheme.normalizationGenus_eq_genus_functionField
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral,
    Scheme.normalizationGenus_eq_genus, Scheme.normalizationGenus_eq_genus]
  exact genus_eq_of_isPullback_of_isProper H

include H in
/-- **A regular base change preserves the genus of any isomorphic function field.** Let `X` be
a geometrically integral proper curve over `k` with function field `k`-isomorphic to `F`, and let
`F' = F · K` for an algebraic extension `K / k`. If the base change `Y = X ×_k Spec K` is regular,
then `g(F' / K) = g(F / k)`. -/
theorem genus_eq_genus_of_isPullback_of_isRegular [X.IsCurveOver k] [IsRegular Y]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [Algebra.IsAlgebraic k K] {F : Type*} [Field F]
    [Algebra k F] (e : F ≃ₐ[k] X.functionField) {F' : Type*} [Field F'] [Algebra K F']
    [Algebra F F'] [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F']
    (h : constantCompositum F K F' = ⊤) : genus K F' = genus k F := by
  -- Make `F'` an extension of `k(X)` through `e⁻¹`; then `k(X) · K` and `F · K` are the same
  -- subfield of `F'`.
  let f := (IsScalarTower.toAlgHom k F F').comp e.symm.toAlgHom
  let := f.toAlgebra
  have := IsScalarTower.of_algHom f
  have hX : constantCompositum X.functionField K F' = ⊤ :=
    constantCompositum_eq_top_of_surjective F K F' e.symm.toRingHom e.symm.surjective rfl h
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨e'⟩ := nonempty_functionField_algEquiv_of_isPullback H hX
  rw [genus_eq_of_ringEquiv (RingEquiv.refl K) e'.toRingEquiv e'.commutes,
    genus_functionField_eq_of_isPullback_of_isRegular H]
  exact genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes

include H in
/-- **A genus drop forbids a regular base change.** Let `X` be a geometrically integral proper
curve over `k` with function field `k`-isomorphic to `F`, and let `F' = F · K` for an algebraic
extension `K / k`. If `g(F' / K) < g(F / k)`, the base change `Y = X ×_k Spec K` is not a regular
scheme. In particular `X` is not geometrically regular, and so not smooth over `k`. -/
theorem not_isRegular_of_isPullback_of_genus_lt [X.IsCurveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [Algebra.IsAlgebraic k K] {F : Type*} [Field F]
    [Algebra k F] (e : F ≃ₐ[k] X.functionField) {F' : Type*} [Field F'] [Algebra K F']
    [Algebra F F'] [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F']
    (h : constantCompositum F K F' = ⊤) (hlt : genus K F' < genus k F) : ¬ IsRegular Y := by
  intro
  exact hlt.ne (genus_eq_genus_of_isPullback_of_isRegular H e h)

end AlgebraicGeometry

end TauCeti
