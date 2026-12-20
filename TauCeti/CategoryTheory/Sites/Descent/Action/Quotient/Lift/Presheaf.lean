/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Lift.Basic

import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-!
# The presheaf of lifts along the projection to a quotient

Let a group object `G` act on `X` in a cartesian monoidal category with a topology `J`, let
`π : X ⟶ [X/G]` be the projection to the quotient, and let `a` be an object of `[X/G]` over `T`.
`Lift/Basic.lean` defines the lifts of `a` along `π` (`ModObj.actionQuotient.Lift`), the action of
the sections of `G` on them and their restriction `Lift.pullback` along a single map. This file
proves that restriction is functorial, up to the unit and composition isomorphisms of `[X/G]`,
and assembles the lifts into a presheaf of sets on the slice over `T`, with the sections of `G`
acting compatibly with restriction. This is the presheaf whose torsor property under `G`
expresses that `π` is a `G`-torsor (Stacks, Lemma 78.22.2 (04M9) for the groupoid of the
action). Its sheaf property is proved in `Lift/Sheaf.lean` (`isSheaf_liftPresheaf`,
`liftSheaf`), and its packaging as a torsor under the sheaf of points of `G` in
`Lift/Torsor.lean` (`liftTorsor`).

The functoriality rests on the coherence of the identifications `pointPullbackIso` with the
unit and composition isomorphisms of `[X/G]` (`pointPullbackIso_inv_comp_mapId` and
`pointPullbackIso_inv_comp_mapComp'`, proved next to `pointPullbackIso`).

## Main definitions and results

* `ModObj.actionQuotient.Lift.map`: transport of lifts along an isomorphism of objects of
  `[X/G]`, compatible with the action (`Lift.map_smul`) and with restriction (`Lift.pullback_map`).
* `ModObj.actionQuotient.Lift.pullback_id`, `Lift.pullback_comp`: restriction of lifts along an
  identity and along a composite.
* `ModObj.actionQuotient.liftPresheaf`: the presheaf of lifts of `a` on `Over T`, with
  `liftPresheaf_map_smul` (restriction is equivariant), `liftPresheaf_bijective_smul_prod`
  (simply transitive action) and `exists_covering_nonempty_liftPresheaf` (local nonemptiness).

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T V W : C}

namespace Lift

variable {J} {a b c : (actionQuotient G X J).obj (.mk (op T))}

/-- Transport of a lift of `a` along an isomorphism `a ≅ b`. -/
@[expose] def map (e : a ≅ b) (l : Lift J a) : Lift J b where
  x := l.x
  iso := l.iso ≪≫ e

@[simp]
theorem map_x (e : a ≅ b) (l : Lift J a) : (l.map e).x = l.x :=
  (rfl)

@[simp]
theorem map_iso (e : a ≅ b) (l : Lift J a) : (l.map e).iso = l.iso ≪≫ e :=
  (rfl)

@[simp]
theorem map_refl (l : Lift J a) : l.map (Iso.refl a) = l := by
  simp [map]

@[simp]
theorem map_map (e : a ≅ b) (e' : b ≅ c) (l : Lift J a) :
    (l.map e).map e' = l.map (e ≪≫ e') := by
  simp [map]

theorem map_congr {e e' : a ≅ b} (h : e = e') (l : Lift J a) : l.map e = l.map e' := by
  rw [h]

/-- Transporting a lift along `e` and then back along `e.symm` gives the original lift. -/
theorem map_map_symm (e : a ≅ b) (l : Lift J a) : (l.map e).map e.symm = l := by
  simp

/-- Transporting a lift along `e.symm` and then back along `e` gives the original lift. -/
theorem map_symm_map (e : a ≅ b) (l : Lift J b) : (l.map e.symm).map e = l := by
  simp

/-- Transport of lifts is equivariant. -/
@[simp]
theorem map_smul (e : a ≅ b) (g : T ⟶ G) (l : Lift J a) : (g • l).map e = g • l.map e := by
  refine ext rfl ?_
  -- `(l.map e).x` occurs in the types of the arrows, so `map_x` cannot rewrite it; restate the
  -- goal at the point `g • l.x`, with `smul_iso` and `map_iso` unfolded.
  change ((smulIso J g l.x).inv ≫ l.iso.hom) ≫ e.hom =
    𝟙 _ ≫ (smulIso J g l.x).inv ≫ l.iso.hom ≫ e.hom
  simp

/-- Restriction commutes with transport of lifts. -/
theorem pullback_map (f : V ⟶ T) (e : a ≅ b) (l : Lift J a) :
    pullback f (l.map e) =
      (pullback f l).map (((actionQuotient G X J).map f.op.toLoc).toFunctor.mapIso e) := by
  refine ext rfl ?_
  -- The `eqToHom` of `ext` is between the points of `(pullback f (l.map e)).x` and
  -- `((pullback f l).map _).x`, both `f ≫ l.x` only after unfolding, so it is restated as `𝟙`.
  change _ = 𝟙 _ ≫ _
  simp [pullback, map]

/-- Restricting a transported lift and transporting it again agrees with restricting first and
then transporting twice, as soon as the two composite isomorphisms agree. -/
theorem map_pullback_map {d d' : (actionQuotient G X J).obj (.mk (op V))} (f : V ⟶ T)
    (e₁ : a ≅ b) (e₂ : ((actionQuotient G X J).map f.op.toLoc).toFunctor.obj b ≅ d)
    (e₃ : ((actionQuotient G X J).map f.op.toLoc).toFunctor.obj a ≅ d') (e₄ : d' ≅ d)
    (h : ((actionQuotient G X J).map f.op.toLoc).toFunctor.map e₁.hom ≫ e₂.hom = e₃.hom ≫ e₄.hom)
    (l : Lift J a) :
    (pullback f (l.map e₁)).map e₂ = ((pullback f l).map e₃).map e₄ := by
  rw [pullback_map, map_map, map_map]
  exact map_congr (Iso.ext h) _

/-- Restriction of lifts along an identity is transport along the unit isomorphism of
`[X/G]`. -/
theorem pullback_id (l : Lift J a) :
    pullback (𝟙 T) l = l.map ((Cat.Hom.toNatIso
      ((actionQuotient G X J).mapId (.mk (op T)))).app a).symm := by
  let M := ((actionQuotient G X J).map (𝟙 (.mk (op T)))).toFunctor
  let N := Cat.Hom.toNatIso ((actionQuotient G X J).mapId (.mk (op T)))
  refine ext (Category.id_comp l.x) ?_
  -- `(pullback (𝟙 T) l).x` occurs in the types of the arrows, so `pullback_x` cannot rewrite it;
  -- restate the goal at the point `l.x`, with `pullback_iso` and `map_iso` unfolded.
  change (pointPullbackIso J l.x (𝟙 T)).inv ≫ M.map l.iso.hom =
    eqToHom (congrArg (point J (G := G)) (Category.id_comp l.x)) ≫ l.iso.hom ≫ N.inv.app a
  -- `pointPullbackIso_inv_comp_mapId`, stated through `N` so that `rw` finds it.
  have hid : (pointPullbackIso J l.x (𝟙 T)).inv ≫ N.hom.app _ =
      eqToHom (congrArg (point J (G := G)) (Category.id_comp l.x)) :=
    pointPullbackIso_inv_comp_mapId J l.x
  rw [← hid, ← NatIso.naturality_2 N l.iso.hom]
  exact (Category.assoc _ _ _).symm

/-- Restriction of lifts along a composite is restriction in two steps, followed by transport
along the composition isomorphism of `[X/G]`. -/
theorem pullback_comp (f : V ⟶ T) (h : W ⟶ V) (l : Lift J a) :
    pullback (h ≫ f) l = (pullback h (pullback f l)).map ((Cat.Hom.toNatIso
      ((actionQuotient G X J).mapComp' f.op.toLoc h.op.toLoc (h ≫ f).op.toLoc)).app a).symm := by
  let Mf := ((actionQuotient G X J).map f.op.toLoc).toFunctor
  let Mh := ((actionQuotient G X J).map h.op.toLoc).toFunctor
  let M := ((actionQuotient G X J).map (h ≫ f).op.toLoc).toFunctor
  let N := Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' f.op.toLoc h.op.toLoc (h ≫ f).op.toLoc)
  refine ext (Category.assoc h f l.x) ?_
  -- As in `pullback_id`: restate the goal at the point `(h ≫ f) ≫ l.x`, with `pullback_iso` and
  -- `map_iso` unfolded.
  change (pointPullbackIso J l.x (h ≫ f)).inv ≫ M.map l.iso.hom =
    eqToHom (congrArg (point J (G := G)) (Category.assoc h f l.x)) ≫
      ((pointPullbackIso J (f ≫ l.x) h).inv ≫ Mh.map ((pointPullbackIso J l.x f).inv ≫
        Mf.map l.iso.hom)) ≫ N.inv.app a
  -- `pointPullbackIso_inv_comp_mapComp'`, stated through `N` so that `rw` finds it.
  have hcomp : (pointPullbackIso J l.x (h ≫ f)).inv ≫ N.hom.app _ =
      eqToHom (congrArg (point J (G := G)) (Category.assoc h f l.x)) ≫
        (pointPullbackIso J (f ≫ l.x) h).inv ≫ Mh.map (pointPullbackIso J l.x f).inv :=
    pointPullbackIso_inv_comp_mapComp' J l.x f h
  rw [← NatIso.naturality_2 N l.iso.hom, reassoc_of% hcomp]
  simp only [Mh, Mf, Functor.map_comp, Category.assoc]
  -- The image under the composite functor `Mf ≫ Mh` is `Mh.map (Mf.map _)` by definition.
  rfl

/-- The unit law of the restriction of lifts of `(u^*) a`: restricting along the identity and
transporting back along the composition isomorphism gives the original lift. -/
theorem map_pullback_id (u : V ⟶ T) (hu : u.op.toLoc ≫ (𝟙 V).op.toLoc = u.op.toLoc)
    (l : Lift J (((actionQuotient G X J).map u.op.toLoc).toFunctor.obj a)) :
    (pullback (𝟙 V) l).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' u.op.toLoc
      (𝟙 V).op.toLoc u.op.toLoc hu)).app a).symm = l := by
  rw [pullback_id]
  refine (map_map _ _ _).trans ((map_congr ?_ l).trans (map_refl l))
  have h := (actionQuotient G X J).mapComp'_hom_app_comp_mapId'_hom_app
    (𝟙 (LocallyDiscrete.mk (op V))) rfl u.op.toLoc a
  rw [Pseudofunctor.mapId'_eq_mapId] at h
  exact Iso.ext ((Iso.inv_comp_eq_id _).2 ((Iso.hom_comp_eq_id _).1 h).symm)

/-- The composition law of the restriction of lifts of `(u₀^*) a` along `p` and then `q`, each
followed by transport along the composition isomorphism of `[X/G]`. -/
theorem map_pullback_comp {V₀ V₁ V₂ : C} (u₀ : V₀ ⟶ T) (u₁ : V₁ ⟶ T) (u₂ : V₂ ⟶ T)
    (p : V₁ ⟶ V₀) (q : V₂ ⟶ V₁) (hp : u₀.op.toLoc ≫ p.op.toLoc = u₁.op.toLoc)
    (hq : u₁.op.toLoc ≫ q.op.toLoc = u₂.op.toLoc)
    (hqp : u₀.op.toLoc ≫ (q ≫ p).op.toLoc = u₂.op.toLoc)
    (l : Lift J (((actionQuotient G X J).map u₀.op.toLoc).toFunctor.obj a)) :
    (pullback (q ≫ p) l).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' u₀.op.toLoc
      (q ≫ p).op.toLoc u₂.op.toLoc hqp)).app a).symm =
    (pullback q ((pullback p l).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp'
      u₀.op.toLoc p.op.toLoc u₁.op.toLoc hp)).app a).symm)).map ((Cat.Hom.toNatIso
        ((actionQuotient G X J).mapComp' u₁.op.toLoc q.op.toLoc u₂.op.toLoc hq)).app a).symm := by
  rw [pullback_comp, pullback_map, map_map, map_map]
  refine map_congr ?_ _
  have h := (actionQuotient G X J).mapComp'_hom_app_comp_map_mapComp'_hom_app u₀.op.toLoc
    p.op.toLoc q.op.toLoc u₁.op.toLoc (q ≫ p).op.toLoc u₂.op.toLoc hp rfl hq a
  rw [Functor.mapIso_symm, ← Iso.trans_symm, ← Iso.trans_symm]
  exact congrArg Iso.symm (Iso.ext h.symm)

end Lift

/-- The presheaf of lifts of an object `a` of `[X/G]` over `T` on the slice over `T`: its
sections over `u : U ⟶ T` are the lifts of `u^* a`, restricted by `Lift.pullback` followed by
the composition isomorphism of `[X/G]`. -/
@[expose] def liftPresheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    (Over T)ᵒᵖ ⥤ Type v where
  obj U := Lift J (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.obj a)
  map {U U'} g := ↾fun l ↦ (Lift.pullback g.unop.left l).map ((Cat.Hom.toNatIso
    ((actionQuotient G X J).mapComp' U.unop.hom.op.toLoc g.unop.left.op.toLoc
      U'.unop.hom.op.toLoc (congrArg (fun k ↦ k.op.toLoc) (Over.w g.unop)))).app a).symm
  map_id U := by
    ext l
    exact Lift.map_pullback_id _ _ l
  map_comp g g' := by
    ext l
    exact Lift.map_pullback_comp _ _ _ _ _ _ _ _ l

theorem liftPresheaf_obj (a : (actionQuotient G X J).obj (.mk (op T))) (U : (Over T)ᵒᵖ) :
    (liftPresheaf J a).obj U =
      Lift J (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.obj a) :=
  (rfl)

@[simp]
theorem liftPresheaf_map_apply (a : (actionQuotient G X J).obj (.mk (op T)))
    {U U' : (Over T)ᵒᵖ} (g : U ⟶ U') (l : (liftPresheaf J a).obj U) :
    (liftPresheaf J a).map g l = (Lift.pullback g.unop.left l).map ((Cat.Hom.toNatIso
      ((actionQuotient G X J).mapComp' U.unop.hom.op.toLoc g.unop.left.op.toLoc
        U'.unop.hom.op.toLoc (congrArg (fun k ↦ k.op.toLoc) (Over.w g.unop)))).app a).symm :=
  (rfl)

/-- The sections of `G` over `U` act on the sections of the presheaf of lifts over `U`. -/
instance instMulActionLiftPresheafObj (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : (Over T)ᵒᵖ) : MulAction (U.unop.left ⟶ G) ((liftPresheaf J a).obj U) :=
  inferInstanceAs (MulAction _ (Lift J _))

/-- Restriction in the presheaf of lifts is equivariant. -/
theorem liftPresheaf_map_smul (a : (actionQuotient G X J).obj (.mk (op T)))
    {U U' : (Over T)ᵒᵖ} (g : U ⟶ U') (s : U.unop.left ⟶ G) (l : (liftPresheaf J a).obj U) :
    (liftPresheaf J a).map g (s • l) = (g.unop.left ≫ s) • (liftPresheaf J a).map g l :=
  (congrArg (Lift.map _) (Lift.pullback_smul _ _ _)).trans (Lift.map_smul _ _ _)

/-- The sections of `G` act simply transitively on the sections of the presheaf of lifts. -/
theorem liftPresheaf_bijective_smul_prod (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : (Over T)ᵒᵖ) :
    Function.Bijective
      fun p : (U.unop.left ⟶ G) × (liftPresheaf J a).obj U ↦ (p.1 • p.2, p.2) :=
  Lift.bijective_smul_prod

/-- The presheaf of lifts is locally nonempty: over every `u : U ⟶ T` it has sections after
restriction along the arrows of a covering sieve of `U`. -/
theorem exists_covering_nonempty_liftPresheaf (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : Over T) :
    ∃ R ∈ J U.left, ∀ ⦃V : C⦄ (f : V ⟶ U.left), R f →
      Nonempty ((liftPresheaf J a).obj (op (Over.mk (f ≫ U.hom)))) := by
  obtain ⟨R, hR, h⟩ := exists_covering_nonempty_lift J
    (((actionQuotient G X J).map U.hom.op.toLoc).toFunctor.obj a)
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨l⟩ := h f hf
  exact ⟨l.map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' U.hom.op.toLoc f.op.toLoc
    (f ≫ U.hom).op.toLoc)).app a).symm⟩

end CategoryTheory.ModObj.actionQuotient
