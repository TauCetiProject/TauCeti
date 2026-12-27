/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Map
public import TauCeti.CategoryTheory.Sites.GroupoidObject.SigmaOver

/-!
# The pseudofunctor of the extension of a groupoid object from a slice

Let `G` be a groupoid object in presheaves of sets on `Over S`. Its extension `G.sigmaOver` to `C`
(`TauCeti.CategoryTheory.GroupoidObject.sigmaOver`) and the extension
`CategoryTheory.Pseudofunctor.sigmaOver` of its pseudofunctor have the same fibres: an object over
`T` is a morphism `a : T ⟶ S` with an object of `G` over `(T, a)`. This file proves that the
pseudofunctor of `G.sigmaOver` is equivalent to the extension of the pseudofunctor of `G`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.sigmaOverToPseudofunctor G`: the comparison from the
  extension of the pseudofunctor of `G` to the pseudofunctor of `G.sigmaOver`.
* `TauCeti.CategoryTheory.GroupoidObject.isEquivalence_sigmaOverToPseudofunctor_app`: it is an
  equivalence on fibres.
-/

public noncomputable section

universe w' v u

open CategoryTheory Opposite Over Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {S : C} (G : GroupoidObject.{v} (Over S))

section Comparison

variable {G}

/-- The comparisons `pullComp` of the pseudofunctor of `G` are identity arrows. -/
private lemma pullComp_hom_arr {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (z : (toPseudofunctor.{w'} G).obj (.mk (op Z))) :
    (sigmaOver.pullComp (toPseudofunctor.{w'} G) φ ψ χ h z).hom.arr =
      G.e.app _ ((sigmaOver.pull (toPseudofunctor.{w'} G) χ).obj z).as := by
  rw [sigmaOver.pullComp_hom, toPseudofunctor_mapComp', eqToIso.hom]
  exact (congrArg Fiber.Hom.arr (Cat.eqToHom_app _ _ _ z)).trans (toPseudofunctor_eqToHom_arr _)

/-- The inverses of the comparisons `pullComp` of the pseudofunctor of `G` are identity arrows. -/
private lemma pullComp_inv_arr {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (z : (toPseudofunctor.{w'} G).obj (.mk (op Z))) :
    (sigmaOver.pullComp (toPseudofunctor.{w'} G) φ ψ χ h z).inv.arr =
      G.e.app _ ((sigmaOver.pull (toPseudofunctor.{w'} G) φ).obj
        ((sigmaOver.pull (toPseudofunctor.{w'} G) ψ).obj z)).as := by
  rw [sigmaOver.pullComp_inv, toPseudofunctor_mapComp', eqToIso.inv]
  exact (congrArg Fiber.Hom.arr (Cat.eqToHom_app _ _ _ z)).trans (toPseudofunctor_eqToHom_arr _)

/-- The unit comparisons `mapId'` of the pseudofunctor of `G` are identity arrows. -/
private lemma mapId'_hom_app_arr {a : LocallyDiscrete (Over S)ᵒᵖ} (u : a ⟶ a) (hu : u = 𝟙 a)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).mapId' u hu).hom.toNatTrans.app x).arr =
      G.e.app a.as (((toPseudofunctor.{w'} G).map u).toFunctor.obj x).as := by
  subst hu
  rw [mapId'_eq_mapId]
  exact toPseudofunctor_mapId_hom_app_arr x

/-- The inverses of the comparisons `pullId` of the pseudofunctor of `G` are identity arrows. -/
private lemma pullId_inv_arr {X : Over S} (x : (toPseudofunctor.{w'} G).obj (.mk (op X)))
    (e : X ⟶ X) (h : e = 𝟙 X) :
    (sigmaOver.pullId (toPseudofunctor.{w'} G) e h x).inv.arr = G.e.app _ x.as := by
  have hhom : (sigmaOver.pullId (toPseudofunctor.{w'} G) e h x).hom.arr =
      G.e.app _ ((sigmaOver.pull (toPseudofunctor.{w'} G) e).obj x).as := by
    rw [sigmaOver.pullId_hom]
    exact mapId'_hom_app_arr _ _ x
  exact (toPseudofunctor_comp_arr_of_right _ hhom).symm.trans
    ((congrArg Fiber.Hom.arr
      (sigmaOver.pullId (toPseudofunctor.{w'} G) e h x).inv_hom_id).trans
        (toPseudofunctor_id_arr _))

/-- Transport along a vertical morphism does not change a pair. -/
private lemma mk_map_vert (P : (Over S)ᵒᵖ ⥤ Type v) {T : C} {a b : T ⟶ S} (h : a = b)
    (x : P.obj (op (Over.mk b))) :
    (⟨a, P.map (sigmaOver.vert h).op x⟩ : (sigmaPresheaf P).obj (op T)) = ⟨b, x⟩ := by
  subst h
  rw [sigmaOver.vert_rfl, op_id, Functor.map_id_apply]

/-- Pairs over the same morphism to `S` are equal if their second components are. -/
private lemma mk_congr (P : (Over S)ᵒᵖ ⥤ Type v) {T : C} {a : T ⟶ S} {x y : P.obj (op (Over.mk a))}
    (h : x = y) : (⟨a, x⟩ : (sigmaPresheaf P).obj (op T)) = ⟨a, y⟩ :=
  h ▸ rfl

/-- Pulling back along a vertical morphism `vert rfl` does not change a section. -/
private lemma map_vert_rfl (P : (Over S)ᵒᵖ ⥤ Type v) {T : C} {a : T ⟶ S}
    (x : P.obj (op (Over.mk a))) : P.map (sigmaOver.vert (rfl : a = a)).op x = x := by
  rw [sigmaOver.vert_rfl, op_id, Functor.map_id_apply]

/-- Composition in `G` respects equality of the second arrow. -/
private lemma c_congr {U : (Over S)ᵒᵖ} {r r₁ r₂ : G.R.obj U} (h : r₁ = r₂)
    (h₁ : G.t.app U r = G.s.app U r₁) (h₂ : G.t.app U r = G.s.app U r₂) :
    G.c r r₁ h₁ = G.c r r₂ h₂ := by
  subst h
  rfl

variable (G) in
/-- The comparison `sigmaOverToPseudofunctor` on fibres over `T`: it sends a morphism `a : T ⟶ S`
with an object `x` of `G` over `(T, a)` to the pair `(a, x)`. -/
def sigmaOverFiberFunctor (T : C) : sigmaOver.Obj (toPseudofunctor.{w'} G) T ⥤
    Fiber.{w'} G.sigmaOver (op T) where
  obj X := ⟨⟨X.base, X.fiber.as⟩⟩
  map {X Y} f :=
    { arr := ⟨X.base, (sigmaOver.Hom.fiber f).arr⟩
      s_arr := (sigmaPresheafMap_app_apply G.s (op T) _).trans
        (mk_congr G.X (sigmaOver.Hom.fiber f).s_arr)
      t_arr := (sigmaPresheafMap_app_apply G.t (op T) _).trans
        ((mk_congr G.X ((sigmaOver.Hom.fiber f).t_arr.trans
          (toPseudofunctor_map_obj_as _ Y.fiber))).trans
          (mk_map_vert G.X (sigmaOver.Hom.base_eq f) _)) }
  map_id X := Fiber.hom_ext ((mk_congr G.R (pullId_inv_arr X.fiber _ _)).trans
    (sigmaPresheafMap_app_apply G.e (op T) ⟨X.base, X.fiber.as⟩).symm)
  map_comp {X Y Z} f g := by
    obtain ⟨a, x⟩ := X
    obtain ⟨b, y⟩ := Y
    obtain ⟨c, z⟩ := Z
    obtain ⟨h₁, f⟩ := f
    obtain ⟨h₂, g⟩ := g
    dsimp only at h₁ h₂ f g
    subst h₁ h₂
    have hf : G.t.app _ f.arr = y.as :=
      f.t_arr.trans ((toPseudofunctor_map_obj_as _ y).trans (map_vert_rfl G.X y.as))
    refine Fiber.hom_ext ((mk_congr G.R ?_).trans
      (sigmaOver_c_mk G a f.arr g.arr (hf.trans g.s_arr.symm)).symm)
    exact (toPseudofunctor_comp_arr f _).trans (c_congr
      ((toPseudofunctor_comp_arr_of_right _ (pullComp_inv_arr _ _ _ _ _)).trans
        ((toPseudofunctor_map_map_arr _ g).trans (map_vert_rfl G.R g.arr))) _ _)

/-- The underlying section of an object under `sigmaOverFiberFunctor`. -/
@[simp]
lemma sigmaOverFiberFunctor_obj_as {T : C} (X : sigmaOver.Obj (toPseudofunctor.{w'} G) T) :
    ((sigmaOverFiberFunctor G T).obj X).as = ⟨X.base, X.fiber.as⟩ :=
  (rfl)

/-- The underlying arrow of a morphism under `sigmaOverFiberFunctor`. -/
@[simp]
lemma sigmaOverFiberFunctor_map_arr {T : C} {X Y : sigmaOver.Obj (toPseudofunctor.{w'} G) T}
    (f : X ⟶ Y) : ((sigmaOverFiberFunctor G T).map f).arr =
      ⟨X.base, (sigmaOver.Hom.fiber f).arr⟩ :=
  (rfl)

/-- The comparison on fibres is an equivalence. -/
instance isEquivalence_sigmaOverFiberFunctor (T : C) :
    (sigmaOverFiberFunctor.{w'} G T).IsEquivalence where
  faithful := ⟨fun {X Y} f g h ↦ sigmaOver.hom_ext (Fiber.hom_ext
    (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Fiber.Hom.arr h)).2))⟩
  full := ⟨fun {X Y} r ↦ by
    obtain ⟨a, ⟨x⟩⟩ := X
    obtain ⟨b, ⟨y⟩⟩ := Y
    obtain ⟨⟨c, r⟩, hs, ht⟩ := r
    have hs' := (sigmaPresheafMap_app_apply G.s (op T) ⟨c, r⟩).symm.trans hs
    have ht' := (sigmaPresheafMap_app_apply G.t (op T) ⟨c, r⟩).symm.trans ht
    obtain rfl : c = a := congrArg Sigma.fst hs'
    obtain rfl : c = b := congrArg Sigma.fst ht'
    exact ⟨⟨rfl, ⟨r, eq_of_heq (Sigma.mk.inj_iff.1 hs').2,
      (eq_of_heq (Sigma.mk.inj_iff.1 (ht'.trans (mk_map_vert G.X rfl y).symm)).2).trans
        (toPseudofunctor_map_obj_as (G := G) (sigmaOver.vert (rfl : c = c)).op.toLoc ⟨y⟩).symm⟩⟩,
      Fiber.hom_ext rfl⟩⟩
  essSurj := ⟨fun x ↦ ⟨⟨x.as.1, ⟨x.as.2⟩⟩, ⟨Iso.refl _⟩⟩⟩

/-- The comparison on fibres commutes with restriction of morphisms. -/
private lemma sigmaOverFiberFunctor_map_map_arr {T T' : C} (g : T' ⟶ T)
    {X Y : sigmaOver.Obj (toPseudofunctor.{w'} G) T} (f : X ⟶ Y) :
    ((sigmaOverFiberFunctor G T').map ((sigmaOver.map _ g).map f)).arr =
      G.sigmaOver.R.map g.op ((sigmaOverFiberFunctor G T).map f).arr := by
  refine (mk_congr G.R ?_).trans
    (sigmaPresheaf_map g.op X.base (sigmaOver.Hom.fiber f).arr).symm
  have h : ((sigmaOver.pullComp (toPseudofunctor.{w'} G) (sigmaOver.lift g X.base)
      (sigmaOver.vert (sigmaOver.Hom.base_eq f)) (Over.homMk g (by simp [sigmaOver.Hom.base_eq f]))
        (by ext; simp) Y.fiber).inv ≫
      (sigmaOver.pullComp (toPseudofunctor.{w'} G)
        (sigmaOver.vert (congrArg (g ≫ ·) (sigmaOver.Hom.base_eq f))) (sigmaOver.lift g Y.base)
        (Over.homMk g (by simp [sigmaOver.Hom.base_eq f])) (by ext; simp) Y.fiber).hom).arr =
      G.e.app _ ((sigmaOver.pull (toPseudofunctor.{w'} G) (sigmaOver.lift g X.base)).obj
        ((sigmaOver.pull (toPseudofunctor.{w'} G)
          (sigmaOver.vert (sigmaOver.Hom.base_eq f))).obj Y.fiber)).as :=
    (toPseudofunctor_comp_arr_of_right _ (pullComp_hom_arr _ _ _ _ _)).trans
      (pullComp_inv_arr _ _ _ _ _)
  exact (toPseudofunctor_comp_arr_of_right _ h).trans
    (toPseudofunctor_map_map_arr _ (sigmaOver.Hom.fiber f))

/-- The comparison on fibres sends the unit comparisons to identity arrows. -/
private lemma sigmaOverFiberFunctor_map_mapId_arr {T : C}
    (X : sigmaOver.Obj (toPseudofunctor.{w'} G) T) :
    ((sigmaOverFiberFunctor G T).map ((sigmaOver.mapId _ T).hom.app X)).arr =
      G.sigmaOver.e.app (op T)
        ((sigmaOverFiberFunctor G T).obj ((sigmaOver.map _ (𝟙 T)).obj X)).as :=
  (mk_congr G.R ((congrArg Fiber.Hom.arr (sigmaOver.mapId_hom_app_fiber T X)).trans
    (toPseudofunctor_id_arr _))).trans (sigmaPresheafMap_app_apply G.e (op T)
      ((sigmaOverFiberFunctor G T).obj ((sigmaOver.map _ (𝟙 T)).obj X)).as).symm

/-- The comparison on fibres sends the composition comparisons to identity arrows. -/
private lemma sigmaOverFiberFunctor_map_mapComp_arr {T T' T'' : C} (f : T' ⟶ T) (g : T'' ⟶ T')
    (fg : T'' ⟶ T) (h : g ≫ f = fg) (X : sigmaOver.Obj (toPseudofunctor.{w'} G) T) :
    ((sigmaOverFiberFunctor G T'').map ((sigmaOver.mapComp _ f g fg h).hom.app X)).arr =
      G.sigmaOver.e.app (op T'')
        ((sigmaOverFiberFunctor G T'').obj ((sigmaOver.map _ fg).obj X)).as :=
  (mk_congr G.R ((congrArg Fiber.Hom.arr (sigmaOver.mapComp_hom_app_fiber f g fg h X)).trans
    ((toPseudofunctor_comp_arr_of_right _ (pullComp_hom_arr _ _ _ _ _)).trans
      (pullComp_hom_arr _ _ _ _ _)))).trans (sigmaPresheafMap_app_apply G.e (op T'')
        ((sigmaOverFiberFunctor G T'').obj ((sigmaOver.map _ fg).obj X)).as).symm

end Comparison

/-- **The pseudofunctor of the extension of a groupoid object.** The comparison from the extension
to `C` of the pseudofunctor of `G` to the pseudofunctor of the extension `G.sigmaOver`. It is an
equivalence on fibres, and commutes strictly with restriction. -/
def sigmaOverToPseudofunctor :
    Pseudofunctor.sigmaOver (toPseudofunctor.{w'} G) ⟶ toPseudofunctor.{w'} G.sigmaOver :=
  strongTransMk (fun T ↦ sigmaOverFiberFunctor G T.as.unop)
    (fun _ _ f M ↦ (mk_congr G.X (toPseudofunctor_map_obj_as _ M.fiber)).trans
      (sigmaPresheaf_map f.as M.base M.fiber.as).symm)
    (fun _ _ f M N φ ↦ by exact sigmaOverFiberFunctor_map_map_arr f.as.unop φ)
    (fun T M ↦ by exact sigmaOverFiberFunctor_map_mapId_arr M)
    (fun _ _ _ f g M ↦ by exact sigmaOverFiberFunctor_map_mapComp_arr f.as.unop g.as.unop _ _ M)

/-- The components of the comparison are the functors `sigmaOverFiberFunctor G`. -/
@[simp]
lemma sigmaOverToPseudofunctor_app_toFunctor (T : LocallyDiscrete Cᵒᵖ) :
    ((sigmaOverToPseudofunctor.{w'} G).app T).toFunctor = sigmaOverFiberFunctor G T.as.unop :=
  (rfl)

/-- The comparison between the two extensions is an equivalence on fibres. -/
instance isEquivalence_sigmaOverToPseudofunctor_app (T : LocallyDiscrete Cᵒᵖ) :
    ((sigmaOverToPseudofunctor.{w'} G).app T).toFunctor.IsEquivalence := by
  rw [sigmaOverToPseudofunctor_app_toFunctor]
  exact isEquivalence_sigmaOverFiberFunctor T.as.unop

end TauCeti.CategoryTheory.GroupoidObject
