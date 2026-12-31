/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Transporting a pseudofunctor along equivalences of its fibres

Let `F : LocallyDiscrete B₀ ⥤ᵖ Cat` be a pseudofunctor and, for every `b : B₀`, let
`e b : F(b) ≌ P b` be an equivalence with a category `P b`, whose objects and morphisms may live
in other universes than those of the fibres of `F`. Then `b ↦ P b` is again a pseudofunctor
`F.transport e` (`CategoryTheory.Pseudofunctor.transport`): its pullback functor along `f : b ⟶ b'`
is `(e b).inverse ⋙ F(f) ⋙ (e b').functor`, and its unit and composition isomorphisms are those of
`F`, conjugated by the equivalences `e b`, with the counit of `e b`, respectively the unit of
`e b'`, to remove the composite `(e b').functor ⋙ (e b').inverse` in the middle.

This gives a pseudofunctor with prescribed fibres when a pseudofunctor with equivalent fibres is
known, for instance one with fibres in smaller universes. That `F.transport e` is a stack exactly
when `F` is, is `CategoryTheory.Pseudofunctor.isStack_transport_iff`, in
`TauCeti.CategoryTheory.Sites.Descent.Transport`.

## Main declarations

* `CategoryTheory.Pseudofunctor.transport`: the pseudofunctor with fibres `P b`.
* `CategoryTheory.Pseudofunctor.transport_obj`: its fibres.
* `CategoryTheory.Pseudofunctor.transport_map_toFunctor`,
  `CategoryTheory.Pseudofunctor.transport_mapId_hom_toNatTrans_app`,
  `CategoryTheory.Pseudofunctor.transport_mapId'_hom_toNatTrans_app` and
  `CategoryTheory.Pseudofunctor.transport_mapComp'_hom_toNatTrans_app`: its pullback functors and
  its unit and composition isomorphisms.
* `CategoryTheory.Pseudofunctor.transportMapObjIso`: the pullback of the image of an object under a
  fibre equivalence, with its compatibility with the composition isomorphisms
  (`CategoryTheory.Pseudofunctor.mapComp'_hom_app_comp_map_transportMapObjIso_hom`).
* `CategoryTheory.Pseudofunctor.toPseudofunctor_comp_transport_mapId'`,
  `CategoryTheory.Pseudofunctor.toPseudofunctor_comp_transport_mapComp'` and
  `CategoryTheory.Pseudofunctor.toPseudofunctor_comp_transport_isoMapOfCommSq`: transport
  commutes with pullback along a functor.
* `CategoryTheory.Pseudofunctor.StrongTrans.transportMapIso`: for a strong transformation
  `η : F ⟶ G` whose components are equivalences, the functors of the transport of `F` along them
  are isomorphic to those of `G`, compatibly with the unit and composition isomorphisms
  (`CategoryTheory.Pseudofunctor.StrongTrans.transportMapIso_hom_app_comp_mapId'_hom_app`,
  `CategoryTheory.Pseudofunctor.StrongTrans.transportMapIso_hom_app_comp_mapComp'_hom_app`).
-/

public section

universe v'' v' u'' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B₀ : Type u} [Category.{v} B₀] (F : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'})
  {P : B₀ → Type u''} [∀ b, Category.{v''} (P b)] (e : ∀ b, F.obj (.mk b) ≌ P b)

namespace transport

/-- The pullback functor of `F.transport e` along `f`: the pullback functor of `F`, conjugated by
the equivalences `e`. -/
abbrev map {b b' : B₀} (f : b ⟶ b') : P b ⥤ P b' :=
  (e b).inverse ⋙ (F.map f.toLoc).toFunctor ⋙ (e b').functor

/-- The unit isomorphism of `F.transport e`: the image under `e b` of the unit isomorphism of `F`,
followed by the counit of `e b`. -/
@[expose] def mapIdIso (b : B₀) : map F e (𝟙 b) ≅ 𝟭 (P b) :=
  NatIso.ofComponents (fun x ↦ (e b).functor.mapIso
      ((Cat.Hom.toNatIso (F.mapId' (𝟙 b).toLoc rfl)).app ((e b).inverse.obj x)) ≪≫
      (e b).counitIso.app x) fun φ ↦ by
    simp [← Functor.map_comp_assoc]

/-- The composition isomorphism of `F.transport e`, at a factorization `f ≫ g = fg`: the image
under `e b₂` of the composition isomorphism of `F`, followed by the pullback along `g` of the unit
of `e b₁`. -/
@[expose] def mapCompIso {b₀ b₁ b₂ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂)
    (h : f ≫ g = fg) : map F e fg ≅ map F e f ⋙ map F e g :=
  NatIso.ofComponents (fun x ↦ (e b₂).functor.mapIso
      ((Cat.Hom.toNatIso (F.mapComp' f.toLoc g.toLoc fg.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, h]))).app ((e b₀).inverse.obj x) ≪≫
        (F.map g.toLoc).toFunctor.mapIso ((e b₁).unitIso.app _))) fun φ ↦ by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Cat.Hom.toNatIso_hom, ← Functor.map_comp, mapComp'_hom_naturality_assoc]
    simp [← Functor.map_comp]

lemma mapIdIso_hom_app (b : B₀) (x : P b) :
    (mapIdIso F e b).hom.app x = (e b).functor.map
      ((F.mapId' (𝟙 b).toLoc rfl).hom.toNatTrans.app ((e b).inverse.obj x)) ≫
        (e b).counit.app x :=
  rfl

lemma mapCompIso_hom_app {b₀ b₁ b₂ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂)
    (h : f ≫ g = fg) (x : P b₀) :
    (mapCompIso F e f g fg h).hom.app x = (e b₂).functor.map
      ((F.mapComp' f.toLoc g.toLoc fg.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, h])).hom.toNatTrans.app ((e b₀).inverse.obj x) ≫
        (F.map g.toLoc).toFunctor.map ((e b₁).unit.app _)) :=
  rfl

end transport

open transport in
/-- **Transport of a pseudofunctor along equivalences of its fibres.** For equivalences
`e b : F(b) ≌ P b`, the pseudofunctor with fibres `P b`, whose pullback functor along `f : b ⟶ b'`
is `(e b).inverse ⋙ F(f) ⋙ (e b').functor` and whose unit and composition isomorphisms are those of
`F` conjugated by the equivalences `e`. -/
@[expose] def transport : LocallyDiscrete B₀ ⥤ᵖ Cat.{v'', u''} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun b ↦ Cat.of (P b)) (fun f ↦ map F e f)
    (fun b ↦ mapIdIso F e b) (fun f g fg h ↦ mapCompIso F e f g fg h)
    (fun f g h fg gh fgh hfg hgh hfgh x ↦ by
      -- Inside the image under `e b₃`, the unit of `e b₂` passes the composition isomorphism of
      -- `F` along `f` and `g`, and the associativity of `F` applies.
      simp only [mapCompIso_hom_app, Functor.comp_map, ← Functor.map_comp]
      congr 1
      rw [Category.assoc, ← Functor.map_comp, Equivalence.unit_naturality]
      simp only [Functor.map_comp, Category.assoc,
        mapComp'_hom_app_comp_map_mapComp'_hom_app_assoc F f.toLoc g.toLoc h.toLoc fg.toLoc
          gh.toLoc fgh.toLoc (by rw [← Quiver.Hom.comp_toLoc, hfg])
          (by rw [← Quiver.Hom.comp_toLoc, hgh]) (by rw [← Quiver.Hom.comp_toLoc, hfgh])]
      exact congrArg _ (mapComp'_hom_naturality_assoc F _ _ _ _ _ _).symm)
    (fun f x ↦ by
      -- The unit of `e b₀` and the counit of `e b₀` cancel by a triangle identity, and the unit
      -- law of `F` applies.
      simp only [mapCompIso_hom_app, mapIdIso_hom_app, Functor.comp_map, ← Functor.map_comp]
      rw [Category.assoc, ← Functor.map_comp (F.map f.toLoc).toFunctor,
        Functor.map_comp (e _).inverse, Equivalence.unit_naturality_assoc]
      simp only [Cat.Hom.id_toFunctor, Functor.id_obj, Equivalence.unit_inverse_comp,
        Category.comp_id]
      -- The unit isomorphism of `F` is taken at `(𝟙 b₀).toLoc`, which is `𝟙 (.mk b₀)` only by
      -- unfolding, so the unit law of `F` is applied as a term.
      exact (congrArg (e _).functor.map
        (mapComp'_hom_app_comp_map_mapId'_hom_app F _ rfl _ _)).trans (Functor.map_id _ _))
    (fun f x ↦ by
      -- The unit and the counit of `e b₁` cancel by a triangle identity, and the unit law of `F`
      -- applies.
      rw [mapCompIso_hom_app, mapIdIso_hom_app, ← Category.assoc, ← Functor.map_comp,
        Category.assoc]
      -- As above, the unit isomorphism of `F` is taken at `(𝟙 b₁).toLoc`, so the naturality and
      -- the unit law of `F` are applied as terms.
      exact (congrArg (fun φ ↦ (e _).functor.map φ ≫ _)
        ((congrArg (_ ≫ ·) (mapId'_hom_naturality F _ rfl _)).trans
          (mapComp'_hom_app_comp_mapId'_hom_app_assoc F _ rfl _ _ _))).trans
        ((e _).functor_unit_comp _))

/-- The equivalence `e b.as` between the fibre of `F` over `b` and the fibre of `F.transport e`
over `b`. -/
abbrev transport.equivalence (b : LocallyDiscrete B₀) : F.obj b ≌ (F.transport e).obj b :=
  e b.as

variable {F e}

/-- The fibre of `F.transport e` over `b` is `P b`. -/
@[simp]
lemma transport_obj (b : LocallyDiscrete B₀) : (F.transport e).obj b = Cat.of (P b.as) :=
  rfl

/-- The pullback functors of `F.transport e` are those of `F`, conjugated by the equivalences
`transport.equivalence`. -/
@[simp]
lemma transport_map_toFunctor {b b' : LocallyDiscrete B₀} (f : b ⟶ b') :
    ((F.transport e).map f).toFunctor = (transport.equivalence F e b).inverse ⋙
      (F.map f).toFunctor ⋙ (transport.equivalence F e b').functor :=
  rfl

/-- The unit isomorphisms of `F.transport e` are those of `F` conjugated by the equivalences
`transport.equivalence`, followed by the counit. -/
@[simp]
lemma transport_mapId_hom_toNatTrans_app (b : LocallyDiscrete B₀) (x : (F.transport e).obj b) :
    ((F.transport e).mapId b).hom.toNatTrans.app x =
      (transport.equivalence F e b).functor.map ((F.mapId b).hom.toNatTrans.app
        ((transport.equivalence F e b).inverse.obj x)) ≫
        (transport.equivalence F e b).counit.app x := by
  rw [← F.mapId'_eq_mapId]
  rfl

/-- The unit isomorphisms of `F.transport e`, at an arrow equal to an identity, are those of `F`
conjugated by the equivalences `transport.equivalence`, followed by the counit. -/
@[simp]
lemma transport_mapId'_hom_toNatTrans_app {b : LocallyDiscrete B₀} (f : b ⟶ b) (hf : f = 𝟙 b)
    (x : (F.transport e).obj b) :
    ((F.transport e).mapId' f hf).hom.toNatTrans.app x =
      (transport.equivalence F e b).functor.map ((F.mapId' f hf).hom.toNatTrans.app
        ((transport.equivalence F e b).inverse.obj x)) ≫
        (transport.equivalence F e b).counit.app x := by
  subst hf
  rw [mapId'_eq_mapId, mapId'_eq_mapId, transport_mapId_hom_toNatTrans_app]

/-- The composition isomorphisms of `F.transport e`, at arbitrary factorizations, are those of `F`
conjugated by the equivalences `transport.equivalence`, followed by the unit of the middle
equivalence. -/
@[simp]
lemma transport_mapComp'_hom_toNatTrans_app {b₀ b₁ b₂ : LocallyDiscrete B₀} (f : b₀ ⟶ b₁)
    (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂) (h : f ≫ g = fg) (x : (F.transport e).obj b₀) :
    ((F.transport e).mapComp' f g fg h).hom.toNatTrans.app x =
      (transport.equivalence F e b₂).functor.map ((F.mapComp' f g fg h).hom.toNatTrans.app
        ((transport.equivalence F e b₀).inverse.obj x) ≫
        (F.map g).toFunctor.map ((transport.equivalence F e b₁).unit.app _)) := by
  subst h
  conv_lhs => rw [mapComp'_eq_mapComp]
  exact transport.mapCompIso_hom_app F e f.as g.as _ rfl x

/-! ### Pullback of objects in the image of the fibre equivalences -/

section TransportMapObjIso

variable {b₀ b₁ b₂ : LocallyDiscrete B₀}

/-- An isomorphism `ρ` from the pullback along `f` of an object `x₀` in a fibre of `F` to `x₁` gives
an isomorphism from the pullback along `f` of the image of `x₀` in the fibre of `F.transport e` to
the image of `x₁`: the unit of the fibre equivalence at the source of `f`, followed by `ρ`. -/
-- The body is exposed so that an isomorphism defined as an instance of this one can be shown to be
-- equal to it in another module.
@[expose] def transportMapObjIso (f : b₀ ⟶ b₁) {x₀ : F.obj b₀} {x₁ : F.obj b₁}
    (ρ : (F.map f).toFunctor.obj x₀ ≅ x₁) :
    ((F.transport e).map f).toFunctor.obj ((transport.equivalence F e b₀).functor.obj x₀) ≅
      (transport.equivalence F e b₁).functor.obj x₁ :=
  (transport.equivalence F e b₁).functor.mapIso
    ((F.map f).toFunctor.mapIso ((transport.equivalence F e b₀).unitIso.app x₀).symm ≪≫ ρ)

@[simp]
lemma transportMapObjIso_hom (f : b₀ ⟶ b₁) {x₀ : F.obj b₀} {x₁ : F.obj b₁}
    (ρ : (F.map f).toFunctor.obj x₀ ≅ x₁) :
    (transportMapObjIso (e := e) f ρ).hom = (transport.equivalence F e b₁).functor.map
      ((F.map f).toFunctor.map ((transport.equivalence F e b₀).unitInv.app x₀) ≫ ρ.hom) :=
  (rfl)

@[simp]
lemma transportMapObjIso_inv (f : b₀ ⟶ b₁) {x₀ : F.obj b₀} {x₁ : F.obj b₁}
    (ρ : (F.map f).toFunctor.obj x₀ ≅ x₁) :
    (transportMapObjIso (e := e) f ρ).inv = (transport.equivalence F e b₁).functor.map
      (ρ.inv ≫ (F.map f).toFunctor.map ((transport.equivalence F e b₀).unit.app x₀)) :=
  (rfl)

/-- Isomorphisms `transportMapObjIso` are compatible with the composition isomorphisms of
`F.transport e` if the isomorphisms that they are built from are compatible with those of `F`. -/
lemma mapComp'_hom_app_comp_map_transportMapObjIso_hom (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂)
    (h : f ≫ g = fg) {x₀ : F.obj b₀} {x₁ : F.obj b₁} {x₂ : F.obj b₂}
    (ρ : (F.map f).toFunctor.obj x₀ ≅ x₁) (σ : (F.map g).toFunctor.obj x₁ ≅ x₂)
    (τ : (F.map fg).toFunctor.obj x₀ ≅ x₂)
    (hτ : (F.mapComp' f g fg h).hom.toNatTrans.app x₀ ≫
      (F.map g).toFunctor.map ρ.hom ≫ σ.hom = τ.hom) :
    ((F.transport e).mapComp' f g fg h).hom.toNatTrans.app
        ((transport.equivalence F e b₀).functor.obj x₀) ≫
      ((F.transport e).map g).toFunctor.map (transportMapObjIso (e := e) f ρ).hom ≫
        (transportMapObjIso (e := e) g σ).hom = (transportMapObjIso (e := e) fg τ).hom := by
  -- The statement for arbitrary functors and equivalences in place of those of `F`.
  have key {C₁ C₂ C₃ D₁ D₂ D₃ : Type _} [Category C₁] [Category C₂] [Category C₃] [Category D₁]
      [Category D₂] [Category D₃] (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) (E₃ : C₃ ≌ D₃) (R : C₁ ⥤ C₂)
      (S : C₂ ⥤ C₃) (Q : C₁ ⥤ C₃) (γ : Q ⟶ R ⋙ S) {a : C₁} {b : C₂} {c : C₃} (ρ : R.obj a ⟶ b)
      (σ : S.obj b ⟶ c) (τ : Q.obj a ⟶ c) (hτ : γ.app a ≫ S.map ρ ≫ σ = τ) :
      E₃.functor.map (γ.app (E₁.inverse.obj (E₁.functor.obj a)) ≫ S.map (E₂.unit.app _)) ≫
          (E₂.inverse ⋙ S ⋙ E₃.functor).map (E₂.functor.map (R.map (E₁.unitInv.app a) ≫ ρ)) ≫
          E₃.functor.map (S.map (E₂.unitInv.app b) ≫ σ) =
        E₃.functor.map (Q.map (E₁.unitInv.app a) ≫ τ) := by
    subst hτ
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]
  rw [transport_mapComp'_hom_toNatTrans_app]
  -- The pullback functors of `F.transport e` and the isomorphisms `transportMapObjIso` are the
  -- composites in `key` by definition.
  exact key _ _ _ _ _ _ (F.mapComp' f g fg h).hom.toNatTrans ρ.hom σ.hom τ.hom hτ

end TransportMapObjIso

/-! ### Transport and pullback along a functor -/

section Comp

variable {C₀ : Type*} [Category* C₀] (K : C₀ ⥤ B₀) (F e)

/-- Transport commutes with pullback along a functor `K`: the unit isomorphisms of the transport of
the pullback of `F` are those of `F.transport e` at the images under `K`. -/
lemma toPseudofunctor_comp_transport_mapId' {b : C₀} (f : b ⟶ b) (hf : f = 𝟙 b) :
    ((K.toPseudofunctor.comp F).transport (fun b ↦ e (K.obj b))).mapId' f.toLoc
        (congrArg Quiver.Hom.toLoc hf) =
      (F.transport e).mapId' (K.map f).toLoc
        (congrArg Quiver.Hom.toLoc ((congrArg K.map hf).trans (K.map_id b))) := by
  ext x
  -- The fibres of the two pseudofunctors agree by definition, so the lemmas are applied as terms.
  refine (transport_mapId'_hom_toNatTrans_app (F := K.toPseudofunctor.comp F)
    (e := fun b ↦ e (K.obj b)) f.toLoc _ x).trans (Eq.trans ?_
      (transport_mapId'_hom_toNatTrans_app (e := e) (K.map f).toLoc _ x).symm)
  exact congrArg (fun t ↦ (e (K.obj b)).functor.map
      (t.hom.toNatTrans.app ((e (K.obj b)).inverse.obj x)) ≫ _)
    (K.toPseudofunctor.comp_mapId'_eq_mapId' F f.toLoc (congrArg Quiver.Hom.toLoc hf))

/-- Transport commutes with pullback along a functor `K`: the composition isomorphisms of the
transport of the pullback of `F` are those of `F.transport e` at the images under `K`. -/
lemma toPseudofunctor_comp_transport_mapComp' {b₀ b₁ b₂ : C₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂)
    (fg : b₀ ⟶ b₂) (h : f ≫ g = fg) :
    ((K.toPseudofunctor.comp F).transport (fun b ↦ e (K.obj b))).mapComp' f.toLoc g.toLoc fg.toLoc
        (congrArg Quiver.Hom.toLoc h) =
      (F.transport e).mapComp' (K.map f).toLoc (K.map g).toLoc (K.map fg).toLoc
        (congrArg Quiver.Hom.toLoc ((K.map_comp f g).symm.trans (congrArg K.map h))) := by
  ext x
  -- As above, the lemmas are applied as terms.
  refine (transport_mapComp'_hom_toNatTrans_app (F := K.toPseudofunctor.comp F)
    (e := fun b ↦ e (K.obj b)) f.toLoc g.toLoc fg.toLoc _ x).trans (Eq.trans ?_
      (transport_mapComp'_hom_toNatTrans_app (e := e) (K.map f).toLoc (K.map g).toLoc
        (K.map fg).toLoc _ x).symm)
  exact congrArg (fun t ↦ (e (K.obj b₂)).functor.map
      (t.hom.toNatTrans.app ((e (K.obj b₀)).inverse.obj x) ≫ _))
    (K.toPseudofunctor.comp_mapComp'_eq_mapComp' F f.toLoc g.toLoc fg.toLoc
      (congrArg Quiver.Hom.toLoc h))

/-- Transport commutes with pullback along a functor `K`: the isomorphisms which the transport of
the pullback of `F` attaches to commutative squares are those of `F.transport e` at the images under
`K`. -/
lemma toPseudofunctor_comp_transport_isoMapOfCommSq {X₁ X₂ Y₁ Y₂ : C₀} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l r b) :
    ((K.toPseudofunctor.comp F).transport (fun b ↦ e (K.obj b))).isoMapOfCommSq sq.toLoc =
      (F.transport e).isoMapOfCommSq (sq.map K).toLoc := by
  -- As above, the equations are composed as terms.
  refine (isoMapOfCommSq_eq _ sq.toLoc (t ≫ r).toLoc rfl).trans (Eq.trans ?_
    ((F.transport e).isoMapOfCommSq_eq (sq.map K).toLoc (K.map (t ≫ r)).toLoc
      (congrArg Quiver.Hom.toLoc (K.map_comp t r).symm)).symm)
  exact congrArg₂ (fun α β ↦ α.symm ≪≫ β)
    (toPseudofunctor_comp_transport_mapComp' F e K t r _ rfl)
    (toPseudofunctor_comp_transport_mapComp' F e K l b _ sq.w.symm)

end Comp

/-! ### Transport along the components of a strong transformation -/

section StrongTrans

open scoped Pseudofunctor.StrongTrans

variable {F G : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'}} (η : F ⟶ G)
  [∀ b, (η.app b).toFunctor.IsEquivalence]

/-- The equivalences of fibres given by a strong transformation whose components are equivalences of
categories. -/
noncomputable abbrev StrongTrans.appEquivalence (b : B₀) :
    CategoryTheory.Equivalence (F.obj (.mk b)) (G.obj (.mk b)) :=
  (η.app (.mk b)).toFunctor.asEquivalence

/-- If the components of `η : F ⟶ G` are equivalences, the functors of the transport of `F` along
them are isomorphic to those of `G`. -/
noncomputable def StrongTrans.transportMapIso {b b' : LocallyDiscrete B₀} (f : b ⟶ b') :
    ((F.transport (StrongTrans.appEquivalence η)).map f).toFunctor ≅ (G.map f).toFunctor :=
  Functor.isoWhiskerLeft (StrongTrans.appEquivalence η b.as).inverse
      (Cat.Hom.toNatIso (η.naturality f)) ≪≫
    (StrongTrans.appEquivalence η b.as).invFunIdAssoc (G.map f).toFunctor

@[simp]
lemma StrongTrans.transportMapIso_hom_app {b b' : LocallyDiscrete B₀} (f : b ⟶ b') (x : G.obj b) :
    (StrongTrans.transportMapIso η f).hom.app x =
      (η.naturality f).hom.toNatTrans.app ((StrongTrans.appEquivalence η b.as).inverse.obj x) ≫
        (G.map f).toFunctor.map ((StrongTrans.appEquivalence η b.as).counit.app x) := by
  rw [StrongTrans.transportMapIso]
  -- The first factor is a whiskering of the naturality isomorphism, with these components by
  -- definition.
  exact congrArg (_ ≫ ·) (Equivalence.invFunIdAssoc_hom_app ..)

@[simp]
lemma StrongTrans.transportMapIso_inv_app {b b' : LocallyDiscrete B₀} (f : b ⟶ b') (x : G.obj b) :
    (StrongTrans.transportMapIso η f).inv.app x =
      (G.map f).toFunctor.map ((StrongTrans.appEquivalence η b.as).counitInv.app x) ≫
        (η.naturality f).inv.toNatTrans.app
          ((StrongTrans.appEquivalence η b.as).inverse.obj x) := by
  rw [StrongTrans.transportMapIso]
  -- The last factor is a whiskering of the naturality isomorphism, with these components by
  -- definition.
  exact congrArg (· ≫ _) (Equivalence.invFunIdAssoc_inv_app ..)

/-- The isomorphisms `transportMapIso` are compatible with the unit isomorphisms of the transport of
`F` and of `G`. -/
@[reassoc]
lemma StrongTrans.transportMapIso_hom_app_comp_mapId'_hom_app {b : LocallyDiscrete B₀} (f : b ⟶ b)
    (hf : f = 𝟙 b) (x : G.obj b) :
    (StrongTrans.transportMapIso η f).hom.app x ≫ (G.mapId' f hf).hom.toNatTrans.app x =
      ((F.transport (StrongTrans.appEquivalence η)).mapId' f hf).hom.toNatTrans.app x := by
  have hn := StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app η f hf
    ((StrongTrans.appEquivalence η b.as).inverse.obj x)
  have hε := (G.mapId' f hf).hom.toNatTrans.naturality
    ((StrongTrans.appEquivalence η b.as).counit.app x)
  -- The equations are composed as terms, because the objects in them are written through `F`,
  -- through its transport and through `G`, and agree only after unfolding.
  refine (congrArg (· ≫ _) (StrongTrans.transportMapIso_hom_app η f x)).trans (Eq.trans ?_
    (transport_mapId'_hom_toNatTrans_app (e := StrongTrans.appEquivalence η) f hf
      x).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hε).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn)

/-- The isomorphisms `transportMapIso` are compatible with the composition isomorphisms of the
transport of `F` and of `G`. -/
@[reassoc]
lemma StrongTrans.transportMapIso_hom_app_comp_mapComp'_hom_app {b₀ b₁ b₂ : LocallyDiscrete B₀}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂) (h : f ≫ g = fg) (x : G.obj b₀) :
    (StrongTrans.transportMapIso η fg).hom.app x ≫ (G.mapComp' f g fg h).hom.toNatTrans.app x =
      ((F.transport (StrongTrans.appEquivalence η)).mapComp' f g fg h).hom.toNatTrans.app x ≫
        (StrongTrans.transportMapIso η g).hom.app
            (((F.transport (StrongTrans.appEquivalence η)).map f).toFunctor.obj x) ≫
          (G.map g).toFunctor.map ((StrongTrans.transportMapIso η f).hom.app x) := by
  -- The cancellation of the unit and the counit of the fibre equivalence at `b₁`.
  have cancel {𝒞 𝒟 : Type u'} [Category.{v'} 𝒞] [Category.{v'} 𝒟] (G : 𝒞 ⥤ 𝒟) {c₀ c₁ c₂ c₃ : 𝒞}
      {d₀ d₁ d₂ d₃ : 𝒟} {n : d₀ ⟶ d₁} {e : d₁ ⟶ d₂} {k : d₂ ⟶ G.obj c₃} {k' : d₁ ⟶ G.obj c₂}
      {a : d₀ ⟶ d₃} {m' : d₃ ⟶ G.obj c₁} {r : c₁ ⟶ c₂} {s : c₂ ⟶ c₃} {d₄ : 𝒟} {b : d₃ ⟶ d₄}
      {m : d₄ ⟶ G.obj c₀} {w : c₁ ⟶ c₀} {t : c₀ ⟶ c₁} (hk : e ≫ k = k' ≫ G.map s)
      (hn : n ≫ k' = a ≫ m' ≫ G.map r) (hm : b ≫ m = m' ≫ G.map w) (hw : w ≫ t = 𝟙 c₁) :
      (n ≫ e) ≫ k = (a ≫ b) ≫ (m ≫ G.map t) ≫ G.map (r ≫ s) := by
    simp only [Category.assoc, hk, reassoc_of% hn, reassoc_of% hm, G.map_comp]
    rw [← G.map_comp_assoc w t, hw, G.map_id, Category.id_comp]
  let x' := (StrongTrans.appEquivalence η b₀.as).inverse.obj x
  let y := (F.map f).toFunctor.obj x'
  have hn : (η.naturality fg).hom.toNatTrans.app x' ≫
        (G.mapComp' f g fg h).hom.toNatTrans.app ((η.app b₀).toFunctor.obj x') =
      (η.app b₂).toFunctor.map ((F.mapComp' f g fg h).hom.toNatTrans.app x') ≫
        (η.naturality g).hom.toNatTrans.app y ≫
          (G.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app x') := by
    simp [StrongTrans.naturality_comp'_hom_app η f g fg h x', y]
  -- As above, the equations are composed as terms.
  refine (congrArg (· ≫ _) (StrongTrans.transportMapIso_hom_app η fg x)).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) ((transport_mapComp'_hom_toNatTrans_app
        (e := StrongTrans.appEquivalence η) f g fg h x).trans (Functor.map_comp _ _ _))
      (congrArg₂ (· ≫ ·) (StrongTrans.transportMapIso_hom_app η g _)
        (congrArg (G.map g).toFunctor.map (StrongTrans.transportMapIso_hom_app η f x)))).symm)
  exact cancel (G.map g).toFunctor
    ((G.mapComp' f g fg h).hom.toNatTrans.naturality
      ((StrongTrans.appEquivalence η b₀.as).counit.app x)) hn
    ((η.naturality g).hom.toNatTrans.naturality ((StrongTrans.appEquivalence η b₁.as).unit.app y))
    ((StrongTrans.appEquivalence η b₁.as).functor_unit_comp y)

end StrongTrans

end CategoryTheory.Pseudofunctor
