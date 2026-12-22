/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum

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
`TauCeti.DescentDatum.Hom.ofPullbackAlong`, which turns an isomorphism from a canonical descent
datum to `D.pullbackAlong q` back into a morphism of descent data relative to `p`: applied to
`g.baseChangePullbackAlong q`, it gives `g` precomposed with the base change along `p` of the
projection `Y₀ ×_S T ⟶ Y₀` (`TauCeti.DescentDatum.Hom.ofPullbackAlong_baseChangePullbackAlong`).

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

/-- The map from `(Y₀ ×_S S') ×_{S'} (T ×_S S')`, the carrier of the base change along `q` of the
canonical descent datum on `Y₀ ×_S S'`, to `(Y₀ ×_S T) ×_T (T ×_S S')`, the carrier of the
canonical descent datum on the base change of `Y₀ ×_S T` along `T ×_S S' ⟶ T`. On points it sends
`((y, s), (t, s))` to `((y, t), (t, s))`. -/
private noncomputable def baseChangePullbackAlongLeft :
    pullback (pullback.snd Y₀.hom p) (pullback.snd q p) ⟶
      pullback (pullback.snd Y₀.hom q) (pullback.fst q p) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst Y₀.hom p) (pullback.snd _ _ ≫ pullback.fst q p)
      (by
        simp only [Category.assoc, pullback.condition]
        rw [pullback.condition_assoc]))
    (pullback.snd _ _) (by simp)

/-- The inverse of `baseChangePullbackAlongLeft`, sending `((y, t), (t, s))` to
`((y, s), (t, s))`. -/
private noncomputable def baseChangePullbackAlongLeftInv :
    pullback (pullback.snd Y₀.hom q) (pullback.fst q p) ⟶
      pullback (pullback.snd Y₀.hom p) (pullback.snd q p) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst Y₀.hom q) (pullback.snd _ _ ≫ pullback.snd q p)
      (by
        simp only [Category.assoc, pullback.condition]
        rw [pullback.condition_assoc, pullback.condition]))
    (pullback.snd _ _) (by simp)

/-- **Base change of a canonical descent datum is canonical.** The base change along `q : T ⟶ S`
of the canonical descent datum on `Y₀ ×_S S'` is isomorphic
(`TauCeti.DescentDatum.isIso_baseChangePullbackAlongHom_hom`) to the canonical descent datum on
the base change of `Y₀ ×_S T` along `T ×_S S' ⟶ T`. On points the comparison sends
`((y, s), (t, s))` to `((y, t), (t, s))`. -/
noncomputable def baseChangePullbackAlongHom :
    Hom ((baseChange p Y₀).pullbackAlong q)
      (baseChange (pullback.fst q p) ((Over.pullback q).obj Y₀)) :=
  Hom.toBaseChange _ (Over.homMk (baseChangePullbackAlongLeft q Y₀)
      (by simp [baseChangePullbackAlongLeft])) <| by
    have hfst := pullbackAlong_act_fst q (baseChange p Y₀)
    have hsnd := pullbackAlong_act_snd q (baseChange p Y₀)
    have hc := pullbackAlongActionComparison_snd (p := p) q ((Over.pullback p).obj Y₀)
    simp only [Over.pullback_obj_hom, Over.pullback_obj_left] at hfst hsnd hc
    refine pullback.hom_ext ?_ ?_
    · simp [baseChangePullbackAlongLeft, reassoc_of% hfst, reassoc_of% hc]
    · simp [baseChangePullbackAlongLeft, reassoc_of% hsnd, pullback.condition]

/-- The underlying map of `baseChangePullbackAlongHom q Y₀`, followed by the projection to
`Y₀ ×_S T` and then to `Y₀`, is the projection to `Y₀ ×_S S'` followed by the projection to
`Y₀`. -/
@[reassoc (attr := simp)]
theorem baseChangePullbackAlongHom_hom_left_fst_fst :
    (baseChangePullbackAlongHom (p := p) q Y₀).hom.left ≫
      pullback.fst (pullback.snd Y₀.hom q) (pullback.fst q p) ≫ pullback.fst Y₀.hom q =
        pullback.fst (pullback.snd Y₀.hom p) (pullback.snd q p) ≫ pullback.fst Y₀.hom p := by
  simp [baseChangePullbackAlongHom, baseChangePullbackAlongLeft]

/-- The underlying map of `baseChangePullbackAlongHom q Y₀`, followed by the projection to
`Y₀ ×_S T` and then to `T`, is the projection to `T ×_S S'` followed by the projection to `T`. -/
@[reassoc (attr := simp)]
theorem baseChangePullbackAlongHom_hom_left_fst_snd :
    (baseChangePullbackAlongHom (p := p) q Y₀).hom.left ≫
      pullback.fst (pullback.snd Y₀.hom q) (pullback.fst q p) ≫ pullback.snd Y₀.hom q =
        pullback.snd (pullback.snd Y₀.hom p) (pullback.snd q p) ≫ pullback.fst q p := by
  simp [baseChangePullbackAlongHom, baseChangePullbackAlongLeft]

/-- The underlying map of `baseChangePullbackAlongHom q Y₀` lies over `T ×_S S'`. -/
@[reassoc (attr := simp)]
theorem baseChangePullbackAlongHom_hom_left_snd :
    (baseChangePullbackAlongHom (p := p) q Y₀).hom.left ≫
      pullback.snd (pullback.snd Y₀.hom q) (pullback.fst q p) =
        pullback.snd (pullback.snd Y₀.hom p) (pullback.snd q p) := by
  simp [baseChangePullbackAlongHom, baseChangePullbackAlongLeft]

/-- The comparison `baseChangePullbackAlongHom q Y₀` is an isomorphism of descent data. -/
instance isIso_baseChangePullbackAlongHom_hom :
    IsIso (baseChangePullbackAlongHom (p := p) q Y₀).hom :=
  have : IsIso (baseChangePullbackAlongHom (p := p) q Y₀).hom.left :=
    ⟨baseChangePullbackAlongLeftInv q Y₀,
      by refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
        simp [baseChangePullbackAlongLeftInv, pullback.condition],
      by refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
        simp [baseChangePullbackAlongLeftInv, pullback.condition]⟩
  Over.isIso_of_isIso_left _

end Comparison

variable {Y₀ : Over S} {X : Over S'} {D : DescentDatum p X}

/-- **Effective descent commutes with base change.** A morphism of descent data `g` from the
canonical descent datum on `Y₀ ×_S S'` to `D` gives, after base change along `q : T ⟶ S`, a
morphism from the canonical descent datum on the base change of `Y₀ ×_S T` along
`T ×_S S' ⟶ T` to `D.pullbackAlong q`. It is an isomorphism when `g` is
(`TauCeti.DescentDatum.Hom.isIso_baseChangePullbackAlong_hom`): if `D` is effective with
descended object `Y₀`, then `D.pullbackAlong q` is effective with descended object `Y₀ ×_S T`. -/
noncomputable def Hom.baseChangePullbackAlong (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    Hom (baseChange (pullback.fst q p) ((Over.pullback q).obj Y₀)) (D.pullbackAlong q) :=
  (g.pullbackAlong q).comp (baseChangePullbackAlongHom q Y₀).inv

/-- `Hom.baseChangePullbackAlong` is the base change of `g` along `q`, after the comparison
`baseChangePullbackAlongHom`. -/
@[simp]
theorem Hom.comp_baseChangePullbackAlong (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    (g.baseChangePullbackAlong q).comp (baseChangePullbackAlongHom q Y₀) = g.pullbackAlong q := by
  rw [Hom.baseChangePullbackAlong, Hom.comp_assoc, Hom.inv_comp_self, Hom.comp_id]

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
    ← Hom.comp_hom, Hom.comp_baseChangePullbackAlong, Hom.pullbackAlong_hom]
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

/-- **Compatibility with `Hom.ofPullbackAlong`.** Turning `g.baseChangePullbackAlong q` back into a
morphism of descent data relative to `p` gives `g`, precomposed with the base change along `p` of
the projection `Y₀ ×_S T ⟶ Y₀`. -/
theorem Hom.ofPullbackAlong_baseChangePullbackAlong (g : Hom (baseChange p Y₀) D) (q : T ⟶ S) :
    (g.baseChangePullbackAlong q).ofPullbackAlong =
      g.comp (baseChangeHom p ((Over.mapPullbackAdj q).counit.app Y₀)) := by
  refine Hom.ext (Over.OverMorphism.ext ?_)
  simp only [Hom.ofPullbackAlong_hom_left, Hom.comp_hom, Over.comp_left, baseChangeHom_hom,
    Over.pullback_map_left, Hom.baseChangePullbackAlong_hom_left_fst]
  rw [← Category.assoc]
  refine congrArg (· ≫ g.hom.left) (pullback.hom_ext ?_ ?_) <;> simp

end TauCeti.DescentDatum
