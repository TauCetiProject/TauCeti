/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

import TauCeti.CategoryTheory.Comma.Over

/-!
# Base change of effective descent data

Let `p : S' ⟶ S` be a morphism in a category with pullbacks, `q : T ⟶ S` an arbitrary morphism,
and `p_T : T ×_S S' ⟶ T` the base change of `p`. A descent datum `D` relative to `p` on `X ⟶ S'`
gives the descent datum `D.pullbackAlong q` relative to `p_T` on `X ×_{S'} (T ×_S S')`.

This file proves that the formation of the descended object commutes with this base change. For
`Y₀` over `S`, the base change along `q` of the canonical descent datum on `Y₀ ×_S S'` is
isomorphic, as a descent datum, to the canonical descent datum on the base change
`(Y₀ ×_S T) ×_T (T ×_S S')` of `Y₀ ×_S T` along `p_T`
(`TauCeti.DescentDatum.baseChangePullbackAlongHom`). Hence if `D` is effective, with an
isomorphism of descent data `g : Y₀ ×_S S' ≅ X`, then `D.pullbackAlong q` is effective, with
descended object `Y₀ ×_S T` (`TauCeti.DescentDatum.Hom.baseChangePullbackAlong`). When base change
along `p_T` is fully faithful into descent data (for instance when `p_T` is an effective
epimorphism after any base change, as for fpqc morphisms of schemes), this determines the object
descended from `D.pullbackAlong q`, up to a unique isomorphism, as `Y₀ ×_S T`
(`TauCeti.DescentDatum.Hom.descendIso`).

The comparison is compatible with the converse construction
`TauCeti.DescentDatum.Hom.ofPullbackAlong`, which turns a morphism of descent data from a
canonical descent datum to `D.pullbackAlong q` back into a morphism of descent data relative to
`p`: applied to `g.baseChangePullbackAlong q`, it gives `g` precomposed with the base change along
`p` of the projection `Y₀ ×_S T ⟶ Y₀`
(`TauCeti.DescentDatum.Hom.ofPullbackAlong_baseChangePullbackAlong`).

This is the base-change coherence of effective descent: an object constructed by descent along
`p`, such as the scheme descended from a polarised descent datum, base changes along any
`T ⟶ S` to the object descended from the base-changed datum.

## Main definitions

* `TauCeti.DescentDatum.baseChangePullbackAlongHom`: the isomorphism of descent data from the base
  change along `q` of the canonical descent datum on `Y₀ ×_S S'` to the canonical descent datum on
  the base change of `Y₀ ×_S T` along `p_T`.
* `TauCeti.DescentDatum.Hom.baseChangePullbackAlong`: a morphism of descent data from the canonical
  datum on `Y₀ ×_S S'` to `D` gives one from the canonical datum on `(Y₀ ×_S T) ×_T (T ×_S S')` to
  `D.pullbackAlong q`; it is an isomorphism when the original one is.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
* The Stacks Project, Chapter *Descent*, Section *Descent data for schemes over schemes*.
-/

public section

open CategoryTheory Limits

namespace TauCeti.DescentDatum

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' T : C} {p : S' ⟶ S}

section Comparison

variable (q : T ⟶ S) (Y₀ : Over S)

/-- **Base change of a canonical descent datum is canonical.** The base change along `q : T ⟶ S`
of the canonical descent datum on `Y₀ ×_S S'` is isomorphic
(`TauCeti.DescentDatum.isIso_baseChangePullbackAlongHom_hom`) to the canonical descent datum on
the base change of `Y₀ ×_S T` along `T ×_S S' ⟶ T`. Its underlying map is
`CategoryTheory.Limits.pullbackSndPullbackSndIso`, which on points sends `((y, s), (t, s))` to
`((y, t), (t, s))`. -/
noncomputable def baseChangePullbackAlongHom :
    Hom ((baseChange p Y₀).pullbackAlong q)
      (baseChange (pullback.fst q p) ((Over.pullback q).obj Y₀)) :=
  Hom.toBaseChange _ (Over.homMk (pullbackSndPullbackSndIso Y₀.hom p q).hom) <| by
    have hfst := pullbackAlong_act_fst q (baseChange p Y₀)
    have hsnd := pullbackAlong_act_snd q (baseChange p Y₀)
    have hc := pullbackAlongActionComparison_snd (p := p) q ((Over.pullback p).obj Y₀)
    simp only [Over.pullback_obj_hom, Over.pullback_obj_left] at hfst hsnd hc
    refine pullback.hom_ext ?_ ?_
    · simp [reassoc_of% hfst, reassoc_of% hc]
    · simp [reassoc_of% hsnd, pullback.condition]

/-- The underlying map of `baseChangePullbackAlongHom q Y₀` is the canonical isomorphism
`(Y₀ ×_S S') ×_{S'} (T ×_S S') ≅ (Y₀ ×_S T) ×_T (T ×_S S')`. -/
@[simp]
theorem baseChangePullbackAlongHom_hom_left :
    (baseChangePullbackAlongHom (p := p) q Y₀).hom.left =
      (pullbackSndPullbackSndIso Y₀.hom p q).hom := by
  simp [baseChangePullbackAlongHom]

/-- The comparison `baseChangePullbackAlongHom q Y₀` is an isomorphism of descent data. -/
instance isIso_baseChangePullbackAlongHom_hom :
    IsIso (baseChangePullbackAlongHom (p := p) q Y₀).hom :=
  have : IsIso (baseChangePullbackAlongHom (p := p) q Y₀).hom.left := by
    rw [baseChangePullbackAlongHom_hom_left]
    infer_instance
  Over.isIso_of_isIso_left _

end Comparison

variable {Y₀ : Over S} {X : Over S'} {D : DescentDatum p X}

/-- `baseChangePullbackAlongHom q Y₀` is natural in `Y₀`: it intertwines the base change along
`q` of `baseChangeHom p u` with the base change along `T ×_S S' ⟶ T` of `u ×_S T`. -/
theorem baseChangePullbackAlongHom_naturality (q : T ⟶ S) {Y₀' : Over S} (u : Y₀' ⟶ Y₀) :
    (baseChangePullbackAlongHom q Y₀).comp ((baseChangeHom p u).pullbackAlong q) =
      (baseChangeHom (pullback.fst q p) ((Over.pullback q).map u)).comp
        (baseChangePullbackAlongHom q Y₀') := by
  refine Hom.ext (Over.OverMorphism.ext ?_)
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;> simp

/-- **Effective descent commutes with base change.** A morphism of descent data `g` from the
canonical descent datum on `Y₀ ×_S S'` to `D` gives, after base change along `q : T ⟶ S`, a
morphism from the canonical descent datum on the base change of `Y₀ ×_S T` along
`T ×_S S' ⟶ T` to `D.pullbackAlong q`. It is an isomorphism when `g` is
(`TauCeti.DescentDatum.Hom.isIso_baseChangePullbackAlong_hom`): if `D` is effective with
descended object `Y₀`, then `D.pullbackAlong q` is effective with descended object `Y₀ ×_S T`. -/
noncomputable def Hom.baseChangePullbackAlong (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    Hom (baseChange (pullback.fst q p) ((Over.pullback q).obj Y₀)) (D.pullbackAlong q) :=
  (g.pullbackAlong q).comp (baseChangePullbackAlongHom q Y₀).inv

/-- The base change of `g` along `q`, followed by the inverse of the comparison
`baseChangePullbackAlongHom q Y₀`, is `g.baseChangePullbackAlong q`. -/
@[simp]
theorem Hom.pullbackAlong_comp_baseChangePullbackAlongHom_inv (g : Hom (baseChange p Y₀) D)
    (q : T ⟶ S) :
    (g.pullbackAlong q).comp (baseChangePullbackAlongHom q Y₀).inv = g.baseChangePullbackAlong q :=
  (rfl)

/-- `Hom.pullbackAlong_comp_baseChangePullbackAlongHom_inv`, followed by a further morphism of
descent data. -/
@[simp]
theorem Hom.pullbackAlong_comp_baseChangePullbackAlongHom_inv_comp
    (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) {W : Over (pullback q p)}
    {G : DescentDatum (pullback.fst q p) W}
    (f : Hom G (baseChange (pullback.fst q p) ((Over.pullback q).obj Y₀))) :
    (g.pullbackAlong q).comp ((baseChangePullbackAlongHom q Y₀).inv.comp f) =
      (g.baseChangePullbackAlong q).comp f := by
  rw [← Hom.comp_assoc, Hom.pullbackAlong_comp_baseChangePullbackAlongHom_inv]

/-- `Hom.baseChangePullbackAlong` is the base change of `g` along `q`, after the comparison
`baseChangePullbackAlongHom`. -/
@[simp]
theorem Hom.baseChangePullbackAlong_comp_baseChangePullbackAlongHom
    (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    (g.baseChangePullbackAlong q).comp (baseChangePullbackAlongHom q Y₀) = g.pullbackAlong q := by
  rw [Hom.baseChangePullbackAlong, Hom.comp_assoc, Hom.inv_comp_self, Hom.comp_id]

/-- `Hom.baseChangePullbackAlong_comp_baseChangePullbackAlongHom`, followed by a further morphism
of descent data. -/
@[simp]
theorem Hom.baseChangePullbackAlong_comp_baseChangePullbackAlongHom_comp
    (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) {W : Over (pullback q p)}
    (G : DescentDatum (pullback.fst q p) W)
    (f : Hom G ((baseChange p Y₀).pullbackAlong q)) :
    (g.baseChangePullbackAlong q).comp ((baseChangePullbackAlongHom q Y₀).comp f) =
      (g.pullbackAlong q).comp f := by
  rw [← Hom.comp_assoc, Hom.baseChangePullbackAlong_comp_baseChangePullbackAlongHom]

/-- The base change along `q` of the identity of the canonical descent datum on `Y₀ ×_S S'` is the
inverse of the comparison `baseChangePullbackAlongHom q Y₀`. -/
@[simp]
theorem Hom.baseChangePullbackAlong_id (q : T ⟶ S) :
    (Hom.id (baseChange p Y₀)).baseChangePullbackAlong q =
      (baseChangePullbackAlongHom q Y₀).inv := by
  rw [Hom.baseChangePullbackAlong, Hom.pullbackAlong_id, Hom.id_comp]

/-- `Hom.baseChangePullbackAlong` is functorial in the target: base change along `q` of
`f.comp g` is the base change of `f` composed with `g.baseChangePullbackAlong q`. -/
@[simp]
theorem Hom.baseChangePullbackAlong_comp {Z : Over S'} {E : DescentDatum p Z} (f : Hom D E)
    (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    (f.comp g).baseChangePullbackAlong q =
      (f.pullbackAlong q).comp (g.baseChangePullbackAlong q) := by
  simp only [Hom.baseChangePullbackAlong, Hom.pullbackAlong_comp, Hom.comp_assoc]

/-- The base change along `q` of `baseChangeHom p u` is the base change of `u ×_S T`, after the
inverse of the comparison `baseChangePullbackAlongHom q Y₀`. -/
@[simp]
theorem baseChangeHom_baseChangePullbackAlong (q : T ⟶ S) {Y₀' : Over S} (u : Y₀' ⟶ Y₀) :
    (baseChangeHom p u).baseChangePullbackAlong q =
      (baseChangePullbackAlongHom q Y₀).inv.comp
        (baseChangeHom (pullback.fst q p) ((Over.pullback q).map u)) := by
  rw [Hom.baseChangePullbackAlong, ← Hom.inv_comp_self_comp (baseChangePullbackAlongHom q Y₀)
      (((baseChangeHom p u).pullbackAlong q).comp (baseChangePullbackAlongHom q Y₀').inv),
    ← Hom.comp_assoc (baseChangePullbackAlongHom q Y₀), baseChangePullbackAlongHom_naturality,
    Hom.comp_assoc, Hom.comp_inv_self, Hom.comp_id]

/-- `Hom.baseChangePullbackAlong` is natural in the descended object: precomposing `g` with
`baseChangeHom p u` corresponds to precomposing `g.baseChangePullbackAlong q` with the base change
of `u ×_S T`. -/
theorem Hom.baseChangePullbackAlong_comp_baseChangeHom (g : Hom (baseChange p Y₀) D) (q : T ⟶ S)
    {Y₀' : Over S} (u : Y₀' ⟶ Y₀) :
    (g.comp (baseChangeHom p u)).baseChangePullbackAlong q =
      (g.baseChangePullbackAlong q).comp
        (baseChangeHom (pullback.fst q p) ((Over.pullback q).map u)) := by
  simp

/-- The underlying map of `g.baseChangePullbackAlong q`, followed by the projection to `X`, is the
projection `(Y₀ ×_S T) ×_T (T ×_S S') ⟶ Y₀ ×_S S'` followed by `g`. On points it sends
`((y, t), (t, s))` to `g (y, s)`. -/
@[reassoc (attr := simp)]
theorem Hom.baseChangePullbackAlong_hom_left_fst (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    (g.baseChangePullbackAlong q).hom.left ≫ pullback.fst X.hom (pullback.snd q p) =
      pullback.lift
        (pullback.fst (pullback.snd Y₀.hom q) (pullback.fst q p) ≫ pullback.fst Y₀.hom q)
        (pullback.snd (pullback.snd Y₀.hom q) (pullback.fst q p) ≫ pullback.snd q p) (by
          simp only [Category.assoc, pullback.condition]
          rw [pullback.condition_assoc, pullback.condition]) ≫ g.hom.left := by
  rw [← cancel_epi (baseChangePullbackAlongHom q Y₀).hom.left, ← Over.comp_left_assoc,
    ← Hom.comp_hom, Hom.baseChangePullbackAlong_comp_baseChangePullbackAlongHom,
    Hom.pullbackAlong_hom]
  simp only [Over.pullback_map_left, pullback.lift_fst]
  rw [← Category.assoc]
  refine congrArg (· ≫ g.hom.left) (pullback.hom_ext ?_ ?_) <;> simp [pullback.condition]

/-- The underlying map of `g.baseChangePullbackAlong q` lies over `T ×_S S'`. -/
@[reassoc (attr := simp)]
theorem Hom.baseChangePullbackAlong_hom_left_snd (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    (g.baseChangePullbackAlong q).hom.left ≫ pullback.snd X.hom (pullback.snd q p) =
      pullback.snd _ _ :=
  Over.w (g.baseChangePullbackAlong q).hom

/-- If `g` is an isomorphism of descent data, then so is `g.baseChangePullbackAlong q`: the base
change along `q` of an effective descent datum is effective. -/
instance Hom.isIso_baseChangePullbackAlong_hom (g : Hom (baseChange p Y₀) D) [IsIso g.hom]
    (q : T ⟶ S) : IsIso (g.baseChangePullbackAlong q).hom := by
  rw [Hom.baseChangePullbackAlong, Hom.comp_hom, Hom.inv_hom]
  infer_instance

/-- If `g` is an isomorphism of descent data, then the underlying morphism of
`g.baseChangePullbackAlong q` is an isomorphism. Downstream of this module the definition of
`Hom.baseChangePullbackAlong` is not exposed, and instance search reaching this goal through
`CategoryTheory.Comma` does not find `TauCeti.DescentDatum.Hom.isIso_baseChangePullbackAlong_hom`,
so the instance is stated directly. -/
instance Hom.isIso_baseChangePullbackAlong_hom_left (g : Hom (baseChange p Y₀) D) [IsIso g.hom]
    (q : T ⟶ S) : IsIso (g.baseChangePullbackAlong q).hom.left :=
  (Over.forget _).map_isIso (g.baseChangePullbackAlong q).hom

/-- The quotient map `X ≅ Y₀ ×_S S' ⟶ Y₀` of an effective descent datum and that of its base change
along `q : T ⟶ S` form a commutative square with the projections
`X ×_{S'} (T ×_S S') ⟶ X` and `Y₀ ×_S T ⟶ Y₀`. -/
theorem Hom.pullback_fst_comp_inv_hom_left_comp_fst (g : Hom (baseChange p Y₀) D) [IsIso g.hom]
    (q : T ⟶ S) :
    pullback.fst X.hom (pullback.snd q p) ≫ CategoryTheory.inv g.hom.left ≫
        pullback.fst Y₀.hom p =
      (CategoryTheory.inv (g.baseChangePullbackAlong q).hom.left ≫
        pullback.fst ((Over.pullback q).obj Y₀).hom (pullback.fst q p)) ≫
          pullback.fst Y₀.hom q := by
  rw [← cancel_epi (g.baseChangePullbackAlong q).hom.left,
    Hom.baseChangePullbackAlong_hom_left_fst_assoc, IsIso.hom_inv_id_assoc, Category.assoc,
    IsIso.hom_inv_id_assoc]
  simp

/-- **Compatibility with `Hom.ofPullbackAlong`.** Turning `g.baseChangePullbackAlong q` back into a
morphism of descent data relative to `p` gives `g`, precomposed with the base change along `p` of
the projection `Y₀ ×_S T ⟶ Y₀`. -/
@[simp]
theorem Hom.ofPullbackAlong_baseChangePullbackAlong (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    (g.baseChangePullbackAlong q).ofPullbackAlong =
      g.comp (baseChangeHom p ((Over.mapPullbackAdj q).counit.app Y₀)) := by
  refine Hom.ext (Over.OverMorphism.ext ?_)
  simp only [Hom.ofPullbackAlong_hom_left, Hom.comp_hom, Over.comp_left, baseChangeHom_hom,
    Over.pullback_map_left, Hom.baseChangePullbackAlong_hom_left_fst]
  rw [← Category.assoc]
  refine congrArg (· ≫ g.hom.left) (pullback.hom_ext ?_ ?_) <;> simp

end TauCeti.DescentDatum
