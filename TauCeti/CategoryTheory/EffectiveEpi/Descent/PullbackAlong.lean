/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.EffectiveEpi.Descent.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.PullbackAlong

/-!
# Base change of descended morphisms

Let `p : S' ⟶ S` be a morphism in a category with pullbacks, `q : T ⟶ S` an arbitrary morphism and
`p_T : T ×_S S' ⟶ T` the base change of `p`. A descent datum `D` relative to `p` gives the descent
datum `D.pullbackAlong q` relative to `p_T`, and a morphism `h : D ⟶ E` of descent data gives
`h.pullbackAlong q`. If `f : X ×_S S' ≅ D` and `g : Y ×_S S' ≅ E` make `D` and `E` effective, then
`D.pullbackAlong q` and `E.pullbackAlong q` are effective with descended objects `X ×_S T` and
`Y ×_S T` (`TauCeti.DescentDatum.Hom.baseChangePullbackAlong`).

This file proves that descent of morphisms commutes with this base change: the morphism
`X ×_S T ⟶ Y ×_S T` descended from `h.pullbackAlong q` is the base change along `q` of the morphism
`X ⟶ Y` descended from `h` (`TauCeti.DescentDatum.Hom.descendMap_pullbackAlong`). In particular, the
unique isomorphism between two objects descended from the same descent datum base changes to the
unique isomorphism between the descended objects of the base-changed datum
(`TauCeti.DescentDatum.Hom.descendIso_baseChangePullbackAlong`), and the base change of the
descent of a morphism of canonical descent data is the descent of its base change
(`TauCeti.DescentDatum.Hom.pullback_map_descend`).

Together with the base change of descended objects, this shows that effective descent of objects
and morphisms is compatible with base change along any `q` for which the base-changed projections
are effective epimorphisms. For schemes and an fpqc morphism `p`, every base change of `p` is
an effective epimorphism, so instance search discharges the hypotheses below; a morphism of schemes
constructed by descent along `p`, such as a morphism between polarised schemes descended with their
polarisations, base changes along any `T ⟶ S` to the morphism descended from the base-changed data.

## Main results

* `TauCeti.DescentDatum.Hom.descendMap_pullbackAlong`: **base change of a descended morphism**.
* `TauCeti.DescentDatum.Hom.descendIso_baseChangePullbackAlong`: base change of the uniqueness
  isomorphism of effective descent.
* `TauCeti.DescentDatum.Hom.pullback_map_descend`: base change of the descent of a morphism of
  canonical descent data.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
* The Stacks Project, Chapter *Descent*, Section *Descent data for schemes over schemes*.
-/

public section

open CategoryTheory Limits

namespace TauCeti.DescentDatum

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' T : C} {p : S' ⟶ S} (q : T ⟶ S)
  {X Y : Over S}

section Map

variable {V W : Over S'} {D : DescentDatum p V} {E : DescentDatum p W}
  (h : Hom D E) (f : Hom (baseChange p X) D) (g : Hom (baseChange p Y) E) [IsIso g.hom]

/-- **Base change of a descended morphism.** Let `f` and `g` exhibit `X` and `Y` over `S` as
descended objects of the descent data `D` and `E`, and let `h : D ⟶ E` be a morphism of descent
data, with descended morphism `h.descendMap f g : X ⟶ Y`. For `q : T ⟶ S` such that the
base-changed projection `(X ×_S T) ×_T (T ×_S S') ⟶ X ×_S T` is an effective epimorphism
(automatic for schemes and fpqc `p`), the base change `X ×_S T ⟶ Y ×_S T` of the descended
morphism is the morphism descended from the base change `h.pullbackAlong q`, the base-changed data
being effective with descended objects `X ×_S T` and `Y ×_S T` through
`f.baseChangePullbackAlong q` and `g.baseChangePullbackAlong q`. -/
@[simp]
theorem Hom.descendMap_pullbackAlong [EffectiveEpi (pullback.fst X.hom p)]
    [EffectiveEpi (pullback.fst ((Over.pullback q).obj X).hom (pullback.fst q p))] :
    (h.pullbackAlong q).descendMap (f.baseChangePullbackAlong q) (g.baseChangePullbackAlong q) =
      (Over.pullback q).map (h.descendMap f g) := by
  refine ((h.pullbackAlong q).eq_descendMap _ _ _ ?_).symm
  rw [← Hom.baseChangePullbackAlong_comp_baseChangeHom, Hom.comp_baseChangeHom_descendMap,
    Hom.baseChangePullbackAlong_comp]

end Map

section Iso

variable {W : Over S'} {D : DescentDatum p W}
  (f : Hom (baseChange p X) D) (g : Hom (baseChange p Y) D) [IsIso f.hom] [IsIso g.hom]

/-- **Base change of the uniqueness isomorphism of effective descent.** If `f` and `g` exhibit `X`
and `Y` over `S` as descended objects of the same descent datum `D`, then for `q : T ⟶ S` such
that the base-changed projections `(X ×_S T) ×_T (T ×_S S') ⟶ X ×_S T` and
`(Y ×_S T) ×_T (T ×_S S') ⟶ Y ×_S T` are effective epimorphisms (automatic for schemes and fpqc
`p`), the base change `X ×_S T ≅ Y ×_S T` of the isomorphism `f.descendIso g : X ≅ Y` is the
isomorphism between the descended objects of `D.pullbackAlong q` given by
`f.baseChangePullbackAlong q` and `g.baseChangePullbackAlong q`. -/
@[simp]
theorem Hom.descendIso_baseChangePullbackAlong [EffectiveEpi (pullback.fst X.hom p)]
    [EffectiveEpi (pullback.fst Y.hom p)]
    [EffectiveEpi (pullback.fst ((Over.pullback q).obj X).hom (pullback.fst q p))]
    [EffectiveEpi (pullback.fst ((Over.pullback q).obj Y).hom (pullback.fst q p))] :
    (f.baseChangePullbackAlong q).descendIso (g.baseChangePullbackAlong q) =
      (Over.pullback q).mapIso (f.descendIso g) := by
  ext1
  rw [Hom.descendIso_hom_eq_descendMap, Functor.mapIso_hom, Hom.descendIso_hom_eq_descendMap,
    ← Hom.descendMap_pullbackAlong, Hom.pullbackAlong_id]

end Iso

/-- **Base change of the descent of a morphism of canonical descent data.** If the base change
`X ×_S S' ⟶ X` of `p` is an effective epimorphism, a morphism `φ` of canonical descent data
`X ×_S S' ⟶ Y ×_S S'` descends to `φ.descend : X ⟶ Y`. For `q : T ⟶ S` such that the
base-changed projection `(X ×_S T) ×_T (T ×_S S') ⟶ X ×_S T` is an effective epimorphism
(automatic for schemes and fpqc `p`), its base change `X ×_S T ⟶ Y ×_S T` is the descent of the
morphism of canonical descent data relative to `p_T` obtained by composing
`φ.baseChangePullbackAlong q` with the comparison `baseChangePullbackAlongHom q Y` of the base
change of canonical descent data with canonical descent data. -/
theorem Hom.pullback_map_descend [EffectiveEpi (pullback.fst X.hom p)]
    [EffectiveEpi (pullback.fst ((Over.pullback q).obj X).hom (pullback.fst q p))]
    (φ : Hom (baseChange p X) (baseChange p Y)) :
    (Over.pullback q).map φ.descend =
      ((baseChangePullbackAlongHom q Y).comp (φ.baseChangePullbackAlong q)).descend := by
  rw [← Hom.pullbackAlong_comp_baseChangePullbackAlongHom_inv]
  have hφ := baseChangePullbackAlongHom_naturality (p := p) q φ.descend
  rw [baseChangeHom_descend] at hφ
  conv_lhs => rw [← Hom.descend_baseChangeHom (pullback.fst q p) ((Over.pullback q).map φ.descend)]
  rw [← Hom.comp_assoc, hφ, Hom.comp_assoc, Hom.comp_inv_self, Hom.comp_id]

end TauCeti.DescentDatum
