/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Inserter.Basic
public import TauCeti.CategoryTheory.Inserter.Basic

/-!
# The universal property of inserters

For functors `F G : K ⥤ L`, a functor `X ⥤ Inserter F G` is the same as a functor `H : X ⥤ K`
together with a natural transformation `H ⋙ F ⟶ H ⋙ G`. The functor corresponding to `(H, η)` is
`Inserter.lift F G H η`. The correspondence is the equivalence of categories
`Inserter.functorEquiv F G`, which also describes the natural transformations between functors into
the inserter.

Likewise a functor `X ⥤ IsoInserter F G` is the same as a functor `H : X ⥤ K` together with a
natural isomorphism `η : H ⋙ F ≅ H ⋙ G`. The functor corresponding to `(H, η)` is
`Inserter.IsoInserter.lift H η`, and natural isomorphisms between functors into the iso-inserter are
given by `Inserter.IsoInserter.natIsoMk`.
-/

public section

namespace CategoryTheory.Inserter

open CategoryTheory

variable {X K L : Type*} [Category* X] [Category* K] [Category* L]

/-- Lift a functor and a natural transformation to a functor into the inserter. -/
@[expose]
def lift (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) : X ⥤ Inserter F G where
  obj x := { obj := H.obj x, hom := η.app x }
  map f := { hom := H.map f, comm := η.naturality f }
  map_id x := hom_ext (H.map_id x)
  map_comp f g := hom_ext (H.map_comp f g)

@[simp]
theorem lift_obj_obj (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) (x : X) :
    ((lift F G H η).obj x).obj = H.obj x :=
  rfl

@[simp]
theorem lift_obj_hom (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) (x : X) :
    ((lift F G H η).obj x).hom = η.app x :=
  rfl

@[simp]
theorem lift_map_hom (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G)
    {x y : X} (f : x ⟶ y) :
    ((lift F G H η).map f).hom = H.map f :=
  rfl

/-- The underlying functor of a lift is the given functor. -/
@[simp]
theorem lift_comp_proj (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) :
    lift F G H η ⋙ proj F G = H :=
  rfl

/-- The structure transformation of a lift is the given natural transformation. -/
@[simp]
theorem whiskerLeft_lift_τ (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) :
    Functor.whiskerLeft (lift F G H η) (τ F G) = η :=
  rfl

/-- A functor into the inserter is the lift of its underlying functor and its structure
transformation. -/
@[simp]
theorem lift_comp_proj_whiskerLeft_τ (F G : K ⥤ L) (J : X ⥤ Inserter F G) :
    lift F G (J ⋙ proj F G) (Functor.whiskerLeft J (τ F G)) = J :=
  rfl

/-- The universal property of the inserter. A functor `J : X ⥤ Inserter F G` corresponds to the
pair of a functor `H : X ⥤ K` and a natural transformation `η : H ⋙ F ⟶ H ⋙ G`, that is, to an
object of the inserter of the two functors `(X ⥤ K) ⥤ (X ⥤ L)` given by composition with `F` and
with `G`. A natural transformation `J ⟶ J'` corresponds to a natural transformation `H ⟶ H'` that is
compatible with the structure transformations. -/
@[expose]
def functorEquiv (F G : K ⥤ L) :
    (X ⥤ Inserter F G) ≌
      Inserter ((Functor.whiskeringRight X K L).obj F) ((Functor.whiskeringRight X K L).obj G) where
  functor :=
    { obj J := { obj := J ⋙ proj F G, hom := Functor.whiskerLeft J (τ F G) }
      map α := { hom := Functor.whiskerRight α (proj F G) } }
  inverse :=
    { obj P := lift F G P.obj P.hom
      map f :=
        { app x := { hom := f.hom.app x, comm := NatTrans.congr_app f.comm x }
          naturality _ _ g := hom_ext (f.hom.naturality g) } }
  unitIso := NatIso.ofComponents (fun J ↦ NatIso.ofComponents (fun x ↦ mkIso (Iso.refl _)))
  -- Going from pairs to functors and back gives the same pair, so the counit is the identity. The
  -- two sides agree by unfolding `lift`, `proj` and `τ`, so the proofs state the goals on
  -- components.
  counitIso := NatIso.ofComponents
    (fun P ↦ mkIso (Iso.refl P.obj) (by
      ext x
      exact (by simp : F.map (𝟙 (P.obj.obj x)) ≫ P.hom.app x =
        P.hom.app x ≫ G.map (𝟙 (P.obj.obj x)))))
    (fun f ↦ hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
  functor_unitIso_comp J := hom_ext (by
    ext x
    exact Category.comp_id (𝟙 (J.obj x).obj))

variable (F G : K ⥤ L)

/-- The underlying functor of the pair corresponding to `J` is `J ⋙ proj F G`. -/
@[simp]
theorem functorEquiv_functor_obj_obj (J : X ⥤ Inserter F G) :
    ((functorEquiv F G).functor.obj J).obj = J ⋙ proj F G :=
  rfl

/-- The natural transformation of the pair corresponding to `J` is the structure transformation of
the inserter, restricted along `J`. -/
@[simp]
theorem functorEquiv_functor_obj_hom (J : X ⥤ Inserter F G) :
    ((functorEquiv F G).functor.obj J).hom = Functor.whiskerLeft J (τ F G) :=
  rfl

@[simp]
theorem functorEquiv_functor_map_hom {J J' : X ⥤ Inserter F G} (α : J ⟶ J') :
    ((functorEquiv F G).functor.map α).hom = Functor.whiskerRight α (proj F G) :=
  rfl

/-- The functor corresponding to a pair is its lift. -/
@[simp]
theorem functorEquiv_inverse_obj
    (P : Inserter ((Functor.whiskeringRight X K L).obj F) ((Functor.whiskeringRight X K L).obj G)) :
    (functorEquiv F G).inverse.obj P = lift F G P.obj P.hom :=
  rfl

@[simp]
theorem functorEquiv_inverse_map_app_hom
    {P Q : Inserter ((Functor.whiskeringRight X K L).obj F) ((Functor.whiskeringRight X K L).obj G)}
    (f : P ⟶ Q) (x : X) :
    (((functorEquiv F G).inverse.map f).app x).hom = f.hom.app x :=
  rfl

/-- The unit of `functorEquiv F G` is the identity on underlying objects. -/
@[simp]
theorem functorEquiv_unitIso_hom_app_app_hom (J : X ⥤ Inserter F G) (x : X) :
    (((functorEquiv F G).unitIso.hom.app J).app x).hom = 𝟙 (J.obj x).obj :=
  rfl

@[simp]
theorem functorEquiv_unitIso_inv_app_app_hom (J : X ⥤ Inserter F G) (x : X) :
    (((functorEquiv F G).unitIso.inv.app J).app x).hom = 𝟙 (J.obj x).obj :=
  rfl

/-- The counit of `functorEquiv F G` is the identity on underlying functors. -/
@[simp]
theorem functorEquiv_counitIso_hom_app_hom
    (P : Inserter ((Functor.whiskeringRight X K L).obj F) ((Functor.whiskeringRight X K L).obj G)) :
    ((functorEquiv F G).counitIso.hom.app P).hom = 𝟙 P.obj :=
  rfl

@[simp]
theorem functorEquiv_counitIso_inv_app_hom
    (P : Inserter ((Functor.whiskeringRight X K L).obj F) ((Functor.whiskeringRight X K L).obj G)) :
    ((functorEquiv F G).counitIso.inv.app P).hom = 𝟙 P.obj :=
  rfl

namespace IsoInserter

variable {F G : K ⥤ L}

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The functor into the iso-inserter given by a functor `H : X ⥤ K` and a natural isomorphism
`H ⋙ F ≅ H ⋙ G`. -/
@[expose, simps! obj_obj_obj obj_obj_hom map_hom_hom]
def lift (H : X ⥤ K) (η : H ⋙ F ≅ H ⋙ G) : X ⥤ IsoInserter F G :=
  ObjectProperty.lift _ (Inserter.lift F G H η.hom) fun x ↦ inferInstanceAs (IsIso (η.hom.app x))

/-- The underlying functor of a lift is the given functor. -/
@[simp]
theorem lift_comp_forget (H : X ⥤ K) (η : H ⋙ F ≅ H ⋙ G) : lift H η ⋙ forget F G = H :=
  rfl

/-- The structure isomorphism of a lift is the given natural isomorphism. -/
@[simp]
theorem isoWhiskerLeft_lift_structureIso (H : X ⥤ K) (η : H ⋙ F ≅ H ⋙ G) :
    Functor.isoWhiskerLeft (lift H η) (structureIso F G) = η :=
  Iso.ext rfl

/-- A functor into the iso-inserter is the lift of its underlying functor and its structure
isomorphism. -/
@[simp]
theorem lift_comp_forget_isoWhiskerLeft_structureIso (J : X ⥤ IsoInserter F G) :
    lift (J ⋙ forget F G) (Functor.isoWhiskerLeft J (structureIso F G)) = J :=
  rfl

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- A natural isomorphism between the underlying functors of two functors into the iso-inserter is a
natural isomorphism of the functors if it is compatible with the structure arrows. -/
@[expose, simps! hom_app_hom_hom inv_app_hom_hom]
def natIsoMk {J J' : X ⥤ IsoInserter F G} (e : J ⋙ forget F G ≅ J' ⋙ forget F G)
    (h : ∀ x, F.map (e.hom.app x) ≫ (J'.obj x).obj.hom =
      (J.obj x).obj.hom ≫ G.map (e.hom.app x)) : J ≅ J' :=
  NatIso.ofComponents (fun x ↦ isoMk (e.app x) (h x)) fun f ↦ hom_ext (e.hom.naturality f)

end IsoInserter

end CategoryTheory.Inserter
