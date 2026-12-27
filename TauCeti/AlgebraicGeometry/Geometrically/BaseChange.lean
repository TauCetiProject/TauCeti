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

Let `X` be a scheme over a field `k` and `X'` a scheme over an extension `k'` of `k`, with a
morphism `g : X' ⟶ X` over `Spec k' ⟶ Spec k`. Let `K` and `K'` be extensions of `k` and `k'`, and
`ι : K → K'` an embedding over `k → k'`. Then `g` and `ι` induce a morphism `X'_K' ⟶ X_K` of base
changes. If `X' = X ×_k k'`, then `X'_K' = X_K ×_K K'`. If moreover `ι` is bijective, for instance
if `k'` is an extension of `k` in `K` and `K' = K`, the morphism `X'_K' ⟶ X_K` is an isomorphism.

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

variable {k k' K K' : Type u} [Field k] [Field k'] [Algebra k k'] [Field K] [Algebra k K] [Field K']
  [Algebra k' K'] {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of k')} {g : X' ⟶ X}
  (hg : g ≫ p = p' ≫ Spec.algebraMap k k') (ι : K →+* K')
  (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))

/-- **The comparison of geometric fibres** `X'_K' ⟶ X_K` induced by a morphism `g : X' ⟶ X` over
`Spec k' ⟶ Spec k` and an embedding `ι : K → K'` over `k → k'`. -/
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

/-- **Comparisons of geometric fibres compose**: for extensions `k''/k'/k` and embeddings
`K → K' → K''`, the composite `X''_K'' ⟶ X'_K' ⟶ X_K` is the comparison for the composites of the
morphisms and of the embeddings. -/
@[reassoc]
theorem geometricMap_comp {k'' K'' : Type u} [Field k''] [Algebra k' k''] [Algebra k k'']
    [Field K''] [Algebra k'' K''] {X'' : Scheme.{u}} {p'' : X'' ⟶ Spec (.of k'')} {g' : X'' ⟶ X'}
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
