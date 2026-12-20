/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.BaseChange
public import TauCeti.AlgebraicGeometry.EnriquesSurface.Basic
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Descent of Enriques surfaces along field extensions

If the base change `X_K = X ×_k K` of a scheme `X` over a field `k` along a field extension `K / k`
is an Enriques surface over `K`, then `X` is an Enriques surface over `k`. Each of the defining
conditions descends separately.

* Smoothness of relative dimension two, properness and geometric integrality descend along the
  flat, surjective, quasi-compact morphism `Spec K ⟶ Spec k`.
* Differential forms commute with base change, so the canonical class of `X_K` is the pullback of
  the canonical class of `X`. Pullback along `X_K ⟶ X` preserves surface intersection numbers, so
  numerical triviality of the pulled-back class implies numerical triviality of the original one
  (`TauCeti.AlgebraicGeometry.Chow.NumericallyEquivalent.of_pullback`).
* By flat base change, `χ(𝒪_{X_K}) = χ(𝒪_X)`.

Taking `K = k`, a cartesian square over the identity of `Spec k` is an isomorphism over `k`, so
being an Enriques surface is invariant under isomorphisms of schemes over `k`.

The converse, that the base change of an Enriques surface is an Enriques surface, needs that the
pullback of a numerically trivial class is numerically trivial on `X_K`. This is a test against
classes on `X_K` that need not descend to `X`, so it does not follow from the invariance of the
pairing on pulled-back classes, and it is not proved here.

## Main declarations

* `TauCeti.AlgebraicGeometry.isEnriques_of_isPullback`: if the base change of `X` along a field
  extension, given as a cartesian square, is an Enriques surface, then so is `X`;
* `TauCeti.AlgebraicGeometry.isEnriques_iff_of_isIso`: being an Enriques surface is invariant
  under isomorphisms over `k`.

The proofs follow the descent and isomorphism-invariance proofs for K3 surfaces in
`TauCeti.AlgebraicGeometry.K3Surface.BaseChange` (`TauCeti.AlgebraicGeometry.isK3_iff_of_isPullback`
and `TauCeti.AlgebraicGeometry.isK3_comp_iff`).

## References

* S. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §4,
  pp. 12–13; [arXiv:2004.07025v3](https://arxiv.org/abs/2004.07025v3).
* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3 (flat base change).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.AlgebraicGeometry

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{u}}
  [X.Over (Spec (.of k))] [X'.Over (Spec (.of K))] {g : X' ⟶ X}

/-- **Enriques surfaces descend along field extensions.** If `X'` is the base change of a scheme
`X` over `k` along `Spec K ⟶ Spec k` for a field extension `K / k`, given as a cartesian square
with projection `g : X' ⟶ X`, and `X'` is an Enriques surface over `K`, then `X` is an Enriques
surface over `k`. The extension is arbitrary; it need not be algebraic or separable. -/
theorem isEnriques_of_isPullback
    (H : IsPullback g (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (h : IsEnriques K X') : IsEnriques k X := by
  -- Smoothness of relative dimension two, properness and geometric integrality descend along the
  -- flat, surjective, quasi-compact morphism `Spec K ⟶ Spec k`.
  have := h.smoothOfRelativeDimension
  have : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip
      h.smoothOfRelativeDimension
  have : IsProper (X ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip h.isProper
  have : GeometricallyIntegral (X ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective) H.flip inferInstance
      h.geometricallyIntegral
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  refine ⟨‹_›, ‹_›, ‹_›, NumericallyEquivalent.of_pullback H ?_, ?_⟩
  · -- The canonical class of `X'` is the pullback of the canonical class of `X`.
    rw [LineBundleClass.pullback_mk_canonicalBundle H, LineBundleClass.pullback_one]
    exact h.numericallyEquivalent_canonicalBundle_one
  · rw [← LineBundleClass.eulerCharBelow_pullback H, LineBundleClass.pullback_one]
    exact h.eulerCharBelow_one

/-- **Being an Enriques surface is invariant under isomorphisms over the base field.** For an
isomorphism `e : X' ⟶ X` of schemes over `k`, `X'` is an Enriques surface exactly when `X` is. -/
theorem isEnriques_iff_of_isIso [X'.Over (Spec (.of k))] (e : X' ⟶ X) [IsIso e]
    [e.IsOver (Spec (.of k))] : IsEnriques k X' ↔ IsEnriques k X := by
  -- A commutative square over the identity of `Spec k` whose top side is an isomorphism is
  -- cartesian, so `isEnriques_of_isPullback` applies with `K = k`, in both directions.
  have : (inv e).IsOver (Spec (.of k)) := inferInstanceAs ((asIso e).inv.IsOver _)
  exact ⟨isEnriques_of_isPullback (e.isPullback_specMap_algebraMap_self k),
    isEnriques_of_isPullback ((inv e).isPullback_specMap_algebraMap_self k)⟩

end TauCeti.AlgebraicGeometry
