/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Comparison of geometric fibres under an extension of the ground field

Let `X` be a scheme over a commutative ring `k` and `X'` a scheme over a commutative `k`-algebra
`k'`, with a morphism `g : X' ⟶ X` over `Spec k' ⟶ Spec k`. Let `K` and `K'` be commutative algebras
over `k` and `k'`, and `ι : K → K'` a homomorphism over `k → k'`. Then `g` and `ι` induce a morphism
`X'_K' ⟶ X_K` of base changes. If `X' = X ×_k k'`, then `X'_K' = X_K ×_K K'`. If moreover `ι` is
bijective, the morphism `X'_K' ⟶ X_K` is an isomorphism.

The main example is an extension `k'/k` of fields, with `ι` an embedding of algebraic closures `K`
of `k` and `K'` of `k'`; then `X_K` and `X'_K'` are the geometric fibres. If `k'` is an extension of
`k` in `K`, one can take `K' = K` and the identity for `ι`.

## Main definitions

* `TauCeti.geometricMap`: the morphism `X'_K' ⟶ X_K` induced by `g` and `ι`.

## Main results

* `TauCeti.geometricMap_id`, `TauCeti.geometricMap_comp`: functoriality.
* `TauCeti.isPullback_geometricMap`: if `X' = X ×_k k'`, then `X'_K' = X_K ×_K K'`.
* `TauCeti.isIso_geometricMap`: if `X' = X ×_k k'` and `ι` is bijective, then `X'_K' ⟶ X_K` is an
  isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti

variable {k k' K K' : Type u} [CommRing k] [CommRing k'] [Algebra k k'] [CommRing K] [Algebra k K]
  [CommRing K'] [Algebra k' K'] {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  {p' : X' ⟶ Spec (.of k')} {g : X' ⟶ X}
  (hg : g ≫ p = p' ≫ Spec.algebraMap k k') (ι : K →+* K')
  (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))

/-- **The comparison of geometric fibres** `X'_K' ⟶ X_K` induced by a morphism `g : X' ⟶ X` over
`Spec k' ⟶ Spec k` and a homomorphism `ι : K → K'` over `k → k'`, for instance an embedding of
algebraic closures of fields `k` and `k'`. -/
noncomputable def geometricMap : Limits.pullback p' (Spec.algebraMap k' K') ⟶
    Limits.pullback p (Spec.algebraMap k K) :=
  Limits.pullback.map _ _ _ _ g (Spec.map (CommRingCat.ofHom ι)) (Spec.algebraMap k k') hg.symm
    (Spec.map_comp_algebraMap_eq ι hι).symm

@[reassoc (attr := simp)]
theorem geometricMap_fst : geometricMap hg ι hι ≫ Limits.pullback.fst p (Spec.algebraMap k K) =
    Limits.pullback.fst p' (Spec.algebraMap k' K') ≫ g :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem geometricMap_snd : geometricMap hg ι hι ≫ Limits.pullback.snd p (Spec.algebraMap k K) =
    Limits.pullback.snd p' (Spec.algebraMap k' K') ≫ Spec.map (CommRingCat.ofHom ι) :=
  Limits.pullback.lift_snd _ _ _

/-- The identities of `X` and of `K` induce the identity of `X_K`. -/
@[simp]
theorem geometricMap_id (hg : 𝟙 X ≫ p = p ≫ Spec.algebraMap k k)
    (hι : (RingHom.id K).comp (algebraMap k K) = (algebraMap k K).comp (algebraMap k k)) :
    geometricMap hg (RingHom.id K) hι = 𝟙 _ :=
  Limits.pullback.hom_ext (by simp) (by simp)

/-- **Comparisons of geometric fibres compose**: for homomorphisms `k → k' → k''`, for
instance extensions of fields, and `K → K' → K''`, the composite `X''_K'' ⟶ X'_K' ⟶ X_K` is the
comparison for the composites of the morphisms of schemes and of the homomorphisms
`K → K' → K''`. -/
@[reassoc]
theorem geometricMap_comp {k'' K'' : Type u} [CommRing k''] [Algebra k' k'']
    [Algebra k k''] [CommRing K''] [Algebra k'' K''] {X'' : Scheme.{u}}
    {p'' : X'' ⟶ Spec (.of k'')} {g' : X'' ⟶ X'}
    (hg' : g' ≫ p' = p'' ≫ Spec.algebraMap k' k'') (ι' : K' →+* K'')
    (hι' : ι'.comp (algebraMap k' K') = (algebraMap k'' K'').comp (algebraMap k' k''))
    (hg'' : (g' ≫ g) ≫ p = p'' ≫ Spec.algebraMap k k'')
    (hι'' : (ι'.comp ι).comp (algebraMap k K) = (algebraMap k'' K'').comp (algebraMap k k'')) :
    geometricMap hg' ι' hι' ≫ geometricMap hg ι hι = geometricMap hg'' (ι'.comp ι) hι'' :=
  Limits.pullback.hom_ext (by simp) (by simp)

/-- If `X' = X ×_k k'`, then `X'_K' = X_K ×_K K'`. -/
theorem isPullback_geometricMap (sq : IsPullback g p' p (Spec.algebraMap k k')) :
    IsPullback (geometricMap sq.w ι hι) (Limits.pullback.snd p' (Spec.algebraMap k' K'))
      (Limits.pullback.snd p (Spec.algebraMap k K)) (Spec.map (CommRingCat.ofHom ι)) := by
  refine IsPullback.of_right ?_ (geometricMap_snd sq.w ι hι)
    (IsPullback.of_hasPullback p (Spec.algebraMap k K))
  rw [geometricMap_fst, Spec.map_comp_algebraMap_eq ι hι]
  exact (IsPullback.of_hasPullback p' (Spec.algebraMap k' K')).paste_horiz sq

/-- If `X' = X ×_k k'` and `ι : K → K'` is bijective, then `X'_K' ⟶ X_K` is an isomorphism. -/
theorem isIso_geometricMap (sq : IsPullback g p' p (Spec.algebraMap k k'))
    (hbij : Function.Bijective ι) : IsIso (geometricMap sq.w ι hι) := by
  have : IsIso (CommRingCat.ofHom ι) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (by simpa using hbij)
  exact (isPullback_geometricMap ι hι sq).isIso_fst_of_isIso

end TauCeti
