/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup.Functoriality
public import TauCeti.CategoryTheory.Sites.Descent.PullHomMapObj
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Basic

/-!
# Pullback of representations along a morphism of the base

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, `p : S' ⟶ S` a morphism of `C`, `G` a
presheaf of groups on `Over S` and `G'` a presheaf of groups on `Over S'`. A homomorphism `φ` from
`G'` to the restriction `(Over.map p).op ⋙ G` of `G` makes the pullback `p^* V` of a representation
`V` of `G` a representation of `G'`, functorially in `V`. For `φ = 𝟙 _` this is the restriction of
`V` along `p`. For `p = 𝟙 S` it changes the group, with the object `(𝟙 S)^* V`, which is isomorphic
to `V`.

For a group scheme `G` over a base `S₀` acting on a quasi-coherent module `V` on `S₀`, this gives
the action of the base change of `G` to an `S₀`-scheme `S` on the pullback of `V` to `S`. That
representation can then be twisted by a cocycle on a family over `S`
(`CategoryTheory.PresheafOfGroups.OneCocycle.twist`). Pulling back further along `S' ⟶ S` agrees,
up to the composition isomorphism of `F`, with pulling back along the composite `S' ⟶ S₀`
(`CategoryTheory.Pseudofunctor.Representation.pullbackCompIso`).

## Main declarations

* `CategoryTheory.Pseudofunctor.Representation.pullback p φ`: the pullback of representations, with
  its action `pullback_obj_action_hom`.
* `CategoryTheory.Pseudofunctor.Representation.pullbackCompIso`: compatibility of the pullback with
  composition, for morphisms with `p₁ ≫ p = p₂`.

* `CategoryTheory.Pseudofunctor.Representation.pullHom_pullHomMapObj_comp_action_hom`:
  transport of an action identity for a local morphism.

## References

* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, 2.7(6) and 10.1, for
  the representation of the base change of a group on the base change of a module.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

universe v v' u u'

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S S' : C}

namespace Representation

variable {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}} {G' : (Over S')ᵒᵖ ⥤ GrpCat.{v'}} (p : S' ⟶ S)
  (φ : G' ⟶ (Over.map p).op ⋙ G)

/-- The formula `pullback_obj_action_hom`, stated before the functor `pullback` is defined. -/
private lemma mk_action_hom (V : F.Representation G) {Y : C} (q : Y ⟶ S')
    (g : G'.obj (op (Over.mk q))) :
    (action (G := G') ⟨(F.map p.op.toLoc).toFunctor.obj V.obj,
      φ ≫ Functor.whiskerLeft (Over.map p).op V.ρ ≫
        (F.overMapCompAutomorphismPresheafIso V.obj p).hom⟩ q g).hom =
      (F.overMapCompPresheafHomIso V.obj V.obj p).hom.app (op (Over.mk q))
        (V.action (q ≫ p) (φ.app (op (Over.mk q)) g)).hom := by
  rw [action_def, action_def, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    GrpCat.comp_apply, GrpCat.comp_apply, overMapCompPresheafHomIso_hom_app]
  -- The remaining step evaluates `overMapCompAutomorphismPresheafIso` on the left. `rw` does not
  -- find its component lemma there, because two expressions in the goal match it only by
  -- definition: the object of the representation on the left, which is `p^* V`, and
  -- `(Over.map p).obj (Over.mk q)`, at which `V.ρ` is evaluated and which is `Over.mk (q ≫ p)`.
  exact F.overMapCompAutomorphismPresheafIso_hom_app_hom V.obj p (op (Over.mk q)) _

/-- **Pullback of representations.** For `p : S' ⟶ S` and a homomorphism `φ` from `G'` to the
restriction of `G` to `Over S'`, the functor sending a representation `V` of `G` to `p^* V`, on
which a section `g` of `G'` over `q : Y ⟶ S'` acts as the section `φ g` of `G` over `q ≫ p`
(`pullback_obj_action_hom`). -/
-- The action formula and the comparison of pullbacks use the object of the representation
-- as the underlying pullback, also in statements outside this module.
@[expose]
def pullback : F.Representation G ⥤ F.Representation G' where
  obj V :=
    { obj := (F.map p.op.toLoc).toFunctor.obj V.obj
      ρ := φ ≫ Functor.whiskerLeft (Over.map p).op V.ρ ≫
        (F.overMapCompAutomorphismPresheafIso V.obj p).hom }
  map {V W} ψ :=
    { hom := (F.map p.op.toLoc).toFunctor.map ψ.hom
      comm Y q g := by
        rw [mk_action_hom, mk_action_hom]
        rw [overMapCompPresheafHomIso_hom_app_mk, overMapCompPresheafHomIso_hom_app_mk]
        rw [Category.assoc, Category.assoc, ← compIso_hom_naturality, compIso_inv_naturality_assoc,
          ψ.comm_assoc] }

/-- The object of `p^* V` is the pullback of the object of `V`. -/
-- The proof is a bare `rfl` so that `simp` also rewrites the objects in the types of morphisms.
@[simp]
lemma pullback_obj_obj (V : F.Representation G) :
    ((pullback p φ).obj V).obj = (F.map p.op.toLoc).toFunctor.obj V.obj := rfl

/-- The pullback of a morphism of representations is the pullback of the underlying morphism. -/
@[simp]
lemma pullback_map_hom {V W : F.Representation G} (ψ : V ⟶ W) :
    ((pullback p φ).map ψ).hom = (F.map p.op.toLoc).toFunctor.map ψ.hom := (rfl)

/-- Pullback along a base map and a compatible group map preserves zero morphisms when the
fibres have zero morphisms and the transition functors preserve them. -/
instance [∀ X, Limits.HasZeroMorphisms (F.obj X)]
    [∀ ⦃X Y : LocallyDiscrete Cᵒᵖ⦄ (f : X ⟶ Y), (F.map f).toFunctor.PreservesZeroMorphisms] :
    (pullback (F := F) p φ).PreservesZeroMorphisms where
  map_zero _ _ := hom_ext <| by
    simp only [pullback_map_hom, zero_hom]
    -- The underlying objects agree by definition (`pullback_obj_obj`).
    exact (F.map p.op.toLoc).toFunctor.map_zero _ _

/-- A section `g` of `G'` over `q : Y ⟶ S'` acts on `q^* p^* V` as the section `φ g` of `G` acts on
`(q ≫ p)^* V`. -/
@[simp]
lemma pullback_obj_action_hom (V : F.Representation G) {Y : C} (q : Y ⟶ S')
    (g : G'.obj (op (Over.mk q))) :
    (((pullback p φ).obj V).action q g).hom =
      (F.overMapCompPresheafHomIso V.obj V.obj p).hom.app (op (Over.mk q))
        (V.action (q ≫ p) (φ.app (op (Over.mk q)) g)).hom :=
  mk_action_hom p φ V q g

section Comp

variable {S'' : C} {G'' : (Over S'')ᵒᵖ ⥤ GrpCat.{v'}} (p₁ : S'' ⟶ S')
  (φ₁ : G'' ⟶ (Over.map p₁).op ⋙ G') {p₂ : S'' ⟶ S} (hp : p₁ ≫ p = p₂)
  (φ₂ : G'' ⟶ (Over.map p₂).op ⋙ G)
  (h : ∀ ⦃T : Over S''⦄ (g : G''.obj (op T)), φ.app (op ((Over.map p₁).obj T)) (φ₁.app (op T) g) =
    G.map ((Over.mapCompOfHom (Over.homMk p₁ hp : Over.mk p₂ ⟶ Over.mk p)).inv.app T).op
      (φ₂.app (op T) g))

include h in
/-- For `p₁ ≫ p = p₂`, the composition isomorphism of `F` commutes with the actions of `G''` on
`p₂^* V` and `p₁^* p^* V`. -/
private lemma action_hom_comp_map_compIso_hom (V : F.Representation G) ⦃Y : C⦄ (q : Y ⟶ S'')
    (g : G''.obj (op (Over.mk q))) :
    (((pullback p₂ φ₂).obj V).action q g).hom ≫ (F.map q.op.toLoc).toFunctor.map
        (F.compIso p.op p₁.op p₂.op (by rw [← op_comp, hp]) V.obj).hom =
      (F.map q.op.toLoc).toFunctor.map
          (F.compIso p.op p₁.op p₂.op (by rw [← op_comp, hp]) V.obj).hom ≫
        (((pullback p φ ⋙ pullback p₁ φ₁).obj V).action q g).hom := by
  let c : Over.mk p₂ ⟶ Over.mk p := Over.homMk p₁ hp
  let x := φ.app (op ((Over.map p₁).obj (Over.mk q))) (φ₁.app (op (Over.mk q)) g)
  let k := (Over.mapCompOfHom c).hom.app (Over.mk q)
  have hx : G.map k.op x = φ₂.app (op (Over.mk q)) g := by
    dsimp only [x, k]
    rw [h, ← GrpCat.comp_apply, ← G.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, G.map_id,
      GrpCat.id_apply]
  have ha := V.pullHom_action_hom k.left ((q ≫ p₁) ≫ p) (q ≫ p₂) (Over.w k) x
  rw [Over.homMk_eta k, hx] at ha
  have hc := F.overMapCompPresheafHomIso_hom_comp_apply V.obj V.obj c (op (Over.mk q))
    (V.action ((q ≫ p₁) ≫ p) x).hom
  rw [presheafHom_map, TypeCat.ofHom_apply] at hc
  dsimp only [c, Over.homMk_left, Over.mk_hom, unop_op, Functor.op_obj, Over.map_obj_hom,
    Quiver.Hom.unop_op] at hc
  dsimp only [Functor.comp_obj]
  rw [pullback_obj_action_hom, pullback_obj_action_hom, pullback_obj_action_hom, ← ha]
  dsimp only [pullback_obj_obj]
  rw [← hc, Category.assoc, Category.assoc, Iso.inv_hom_id_map, Category.comp_id]
  -- The two sides differ only in the object over which `x` is a section: it is
  -- `(Over.map p₁).obj (Over.mk q)` on the left and `Over.mk (q ≫ p₁)` on the right, which agree
  -- by definition.
  rfl

-- In the next definition and its two evaluations, `isoMk` names the endpoints as the objects of
-- `(pullback p₂ φ₂).obj V` and `(pullback p φ ⋙ pullback p₁ φ₁).obj V`, and `compIso` names them as
-- pullbacks of `V.obj`. They agree by definition (`pullback_obj_obj`). `rw` does not identify them
-- when it matches the argument of `isoMk`, so `isoMk_hom_hom` and `isoMk_inv_hom` are applied as
-- terms.
/-- The component of `pullbackCompIso` at `V`. -/
private def pullbackCompIsoApp (V : F.Representation G) :
    (pullback p₂ φ₂).obj V ≅ (pullback p φ ⋙ pullback p₁ φ₁).obj V :=
  isoMk (F.compIso p.op p₁.op p₂.op (by rw [← op_comp, hp]) V.obj)
    (action_hom_comp_map_compIso_hom p φ p₁ φ₁ hp φ₂ h V)

private lemma pullbackCompIsoApp_hom_hom (V : F.Representation G) :
    (pullbackCompIsoApp p φ p₁ φ₁ hp φ₂ h V).hom.hom =
      (F.compIso p.op p₁.op p₂.op (by rw [← op_comp, hp]) V.obj).hom :=
  isoMk_hom_hom _ _

private lemma pullbackCompIsoApp_inv_hom (V : F.Representation G) :
    (pullbackCompIsoApp p φ p₁ φ₁ hp φ₂ h V).inv.hom =
      (F.compIso p.op p₁.op p₂.op (by rw [← op_comp, hp]) V.obj).inv :=
  isoMk_inv_hom _ _

/-- **Pullback along a composite.** For `p₁ ≫ p = p₂`, the pullback along `p₂` is the pullback along
`p` followed by the pullback along `p₁`, by the composition isomorphism of `F`. The homomorphism
`φ₂` from `G''` to the restriction of `G` along `p₂` is the composite of `φ₁` and `φ`, up to the
identification `Over.mapCompOfHom` of `Over.map p₂` with `Over.map p₁ ⋙ Over.map p`. -/
def pullbackCompIso :
    (pullback p₂ φ₂ : F.Representation G ⥤ _) ≅ pullback p φ ⋙ pullback p₁ φ₁ :=
  NatIso.ofComponents (pullbackCompIsoApp p φ p₁ φ₁ hp φ₂ h) fun ψ ↦ hom_ext (by
    rw [comp_hom, comp_hom, pullbackCompIsoApp_hom_hom, pullbackCompIsoApp_hom_hom,
      Functor.comp_map, pullback_map_hom, pullback_map_hom, pullback_map_hom]
    dsimp only [Functor.comp_obj, pullback_obj_obj]
    rw [F.compIso_hom_naturality])

/-- The components of `pullbackCompIso` are the composition isomorphisms `p₂^* V ≅ p₁^* p^* V` of
`F`. -/
@[simp]
lemma pullbackCompIso_hom_app_hom (V : F.Representation G) :
    ((pullbackCompIso p φ p₁ φ₁ hp φ₂ h).hom.app V).hom =
      (F.compIso p.op p₁.op p₂.op (by rw [← op_comp, hp]) V.obj).hom := by
  simp only [pullbackCompIso, NatIso.ofComponents_hom_app]
  exact pullbackCompIsoApp_hom_hom p φ p₁ φ₁ hp φ₂ h V

/-- The components of the inverse of `pullbackCompIso` are the inverses of the composition
isomorphisms of `F`. -/
@[simp]
lemma pullbackCompIso_inv_app_hom (V : F.Representation G) :
    ((pullbackCompIso p φ p₁ φ₁ hp φ₂ h).inv.app V).hom =
      (F.compIso p.op p₁.op p₂.op (by rw [← op_comp, hp]) V.obj).inv := by
  simp only [pullbackCompIso, NatIso.ofComponents_inv_app]
  exact pullbackCompIsoApp_inv_hom p φ p₁ φ₁ hp φ₂ h V

end Comp

section

variable {P : Over S} {Q : Over S'} (t : (Over.map p).obj Q ⟶ P)
  {M : F.obj (.mk (op S))}

/-- Let `g` be a section of `G'` and `x₁`, `x₂` points
of `Q`. If the pullbacks of `a` at the images of `x₁` and `x₂` in `P` differ by the action of `φ g`
on `V`, then the restrictions of `pullHomMapObj` along `x₁` and `x₂` differ by the action of `g` on
`p^* V`. -/
lemma pullHom_pullHomMapObj_comp_action_hom (V : F.Representation G)
    (a : (F.map P.hom.op.toLoc).toFunctor.obj M ⟶ (F.map P.hom.op.toLoc).toFunctor.obj V.obj)
    {T : C} (q : T ⟶ S') (x₁ x₂ : Over.mk q ⟶ Q) (g : G'.obj (op (Over.mk q)))
    (ha : pullHom a ((Over.map p).map x₁ ≫ t).left (q ≫ p) (q ≫ p)
          (Over.w ((Over.map p).map x₁ ≫ t)) (Over.w ((Over.map p).map x₁ ≫ t)) ≫
            (V.action (q ≫ p) (φ.app (op (Over.mk q)) g)).hom =
        pullHom a ((Over.map p).map x₂ ≫ t).left (q ≫ p) (q ≫ p)
          (Over.w ((Over.map p).map x₂ ≫ t)) (Over.w ((Over.map p).map x₂ ≫ t))) :
    pullHom (pullHomMapObj p a t.left Q.hom Q.hom (Over.w t) (Over.w t))
        x₁.left q q (Over.w x₁) (Over.w x₁) ≫
        (((pullback p φ).obj V).action q g).hom =
      pullHom (pullHomMapObj p a t.left Q.hom Q.hom (Over.w t) (Over.w t))
        x₂.left q q (Over.w x₂) (Over.w x₂) := by
  rw [pullback_obj_action_hom, pullHom_pullHomMapObj_overMap p t a x₁,
    pullHom_pullHomMapObj_overMap p t a x₂, ← ha]
  exact (overMapCompPresheafHomIso_hom_app_comp p (op (Over.mk q)) _ _).symm

end

end Representation

end CategoryTheory.Pseudofunctor
