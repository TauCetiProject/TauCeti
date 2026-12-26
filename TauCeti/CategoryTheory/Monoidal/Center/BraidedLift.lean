/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
public import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# The two central functors of a braided category

For a braided monoidal category `C`, Mathlib's `CategoryTheory.Center.ofBraided C` lifts an object
`X` to the Drinfeld centre with the half-braiding `β_ X U : X ⊗ U ≅ U ⊗ X`, and is monoidal with
identity tensorator and unit. This file proves that it is braided: the braiding of the centre
between two lifted objects is the lift of the braiding of `C`.

The inverse of a braiding is again a braiding (Mathlib's `reverseBraiding`), and using it in place
of the braiding of `C` gives a second functor `CategoryTheory.Center.ofBraidedRev C`, with the
same underlying objects and morphisms; it is braided for the reverse braiding of `C`. The images
of the two functors centralize each other: the braidings of the centre between
`(ofBraided C).obj X` and `(ofBraidedRev C).obj Y`, in either order, are mutually inverse.

Finally, `ofBraided C` is the only such lift up to isomorphism: a lax braided functor
`G : C ⥤ Center C` together with a monoidal isomorphism `e : G ⋙ forget C ≅ 𝟭 C` is isomorphic to
`ofBraided C`, monoidally, by an isomorphism lifting `e`. The braiding axiom of `G` and naturality
of the half-braidings force the half-braiding of `G.obj X` to be the braiding of `C` transported
along `e`.

## Main declarations

* `CategoryTheory.Center.instBraidedOfBraided`: `ofBraided C` is a braided functor;
* `CategoryTheory.Center.ofBraidedRev`: the lift to the centre with the reverse braiding, with
  `CategoryTheory.Center.instBraidedOfBraidedRev` giving its braided-functor structure and
  `CategoryTheory.Center.ofBraidedRev_braided` its explicit braiding equation;
* `CategoryTheory.Center.braidedCentralizer_ofBraided_ofBraidedRev`: the images of
  `ofBraided C` and `ofBraidedRev C` centralize each other in the existing centralizer API;
* `CategoryTheory.Center.whiskerRight_hom_app_comp_braiding`: for `G` and `e` as above, the
  components of `e` commute with the half-braidings of `G` and the braiding of `C`;
* `CategoryTheory.Center.isoOfBraided`: the monoidal isomorphism `G ≅ ofBraided C` lifting `e`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §XIII.4,
  pp. 330–333: Definition XIII.4.1 (the centre), Theorem XIII.4.2 (its braiding is given by the
  half-braidings) and Corollary XIII.4.4 (a braided category has a braided tensor functor to its
  centre which is a section of the forgetful functor). Kassel works with strict tensor
  categories and strict functors, and states uniqueness of the lift on the nose (Proposition
  XIII.4.3, whose proof derives it from preservation of the braidings); here the categories are
  not strict, and uniqueness holds up to a monoidal isomorphism lifting a given identification
  with the identity functor. §XIII.1, p. 315: the inverse of a braiding is a braiding.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable (C)

/-- The lift `ofBraided C : C ⥤ Center C` is a braided functor: the braiding of the centre between
two lifted objects has underlying morphism the braiding of `C`. -/
instance instBraidedOfBraided : (ofBraided C).Braided where
  braided X Y := by
    ext
    simp only [comp_f, braiding_hom_f', ofBraided_μ_f]
    -- `ofBraided` stores the source braiding as its half-braiding and maps it unchanged.
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    simp

/-- The lift of `C` to its centre with the reverse braiding: `X` with the half-braiding
`(β_ U X)⁻¹ : X ⊗ U ≅ U ⊗ X`. It is `ofBraided C` for the braiding `reverseBraiding C`. -/
@[expose] def ofBraidedRev : C ⥤ Center C :=
  @ofBraided C _ _ (reverseBraiding C)

instance : (ofBraidedRev C).Monoidal :=
  @instMonoidalOfBraided C _ _ (reverseBraiding C)

/-- The reverse lift is a braided functor from `C` equipped with its reverse braiding. -/
instance instBraidedOfBraidedRev :
    @Functor.Braided C _ _ (reverseBraiding C) (Center C) _ _ _ (ofBraidedRev C) :=
  @instBraidedOfBraided C _ _ (reverseBraiding C)

variable {C}

@[simp]
lemma ofBraidedRev_obj_fst (X : C) : ((ofBraidedRev C).obj X).1 = X :=
  rfl

@[simp]
lemma ofBraidedRev_obj_snd_β (X U : C) : ((ofBraidedRev C).obj X).2.β U = (β_ U X).symm :=
  rfl

@[simp]
lemma ofBraidedRev_map_f {X Y : C} (f : X ⟶ Y) : ((ofBraidedRev C).map f).f = f :=
  rfl

variable (C) in
@[simp]
lemma ofBraidedRev_ε_f : (Functor.LaxMonoidal.ε (ofBraidedRev C)).f = 𝟙 _ :=
  rfl

variable (C) in
@[simp]
lemma ofBraidedRev_η_f : (Functor.OplaxMonoidal.η (ofBraidedRev C)).f = 𝟙 _ :=
  rfl

@[simp]
lemma ofBraidedRev_μ_f (X Y : C) : (Functor.LaxMonoidal.μ (ofBraidedRev C) X Y).f = 𝟙 _ :=
  rfl

@[simp]
lemma ofBraidedRev_δ_f (X Y : C) : (Functor.OplaxMonoidal.δ (ofBraidedRev C) X Y).f = 𝟙 _ :=
  rfl

/-- The lift `ofBraidedRev C` is braided for the reverse braiding `(β_ Y X)⁻¹` of `C`: the
braiding of the centre between two lifted objects has underlying morphism `(β_ Y X)⁻¹`. -/
@[reassoc]
theorem ofBraidedRev_braided (X Y : C) :
    Functor.LaxMonoidal.μ (ofBraidedRev C) X Y ≫ (ofBraidedRev C).map (β_ Y X).inv =
      (β_ ((ofBraidedRev C).obj X) ((ofBraidedRev C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (ofBraidedRev C) Y X := by
  ext
  simp only [comp_f, braiding_hom_f', ofBraidedRev_μ_f, ofBraidedRev_map_f,
    ofBraidedRev_obj_snd_β, Iso.symm_hom]
  -- The identity morphisms and the right-hand braiding still use the underlying
  -- objects of the reverse lift. These are definitionally the source objects.
  change 𝟙 _ ≫ (β_ Y X).inv = (β_ Y X).inv ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- The images of the usual and reverse lifts centralize each other. The opposite order follows
from `TauCeti.braidedCentralizer_comm`; its double-braiding equation follows by unfolding
`TauCeti.braidedCentralizer_iff`. -/
theorem braidedCentralizer_ofBraided_ofBraidedRev (X Y : C) :
    TauCeti.braidedCentralizer ((ofBraidedRev C).obj Y) ((ofBraided C).obj X) := by
  rw [TauCeti.braidedCentralizer_iff]
  ext
  simp only [comp_f, id_f, braiding_hom_f', ofBraidedRev_obj_snd_β]
  -- The usual lift stores `β_ X Y`, while the reverse lift stores its inverse.
  change (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 _
  exact (β_ X Y).hom_inv_id

section Uniqueness

/-! ### Uniqueness of the lift

A lax braided functor `G : C ⥤ Center C` whose composite with the forgetful functor is identified
with the identity functor by a monoidal isomorphism `e` is isomorphic to `ofBraided C`, by an
isomorphism lifting `e`. Indeed, for the half-braiding `b` of `G.obj X`, naturality of `b` at the
components of `e` and the braiding axiom of `G` force `b` at `U` to be the braiding `β_ X U`
transported along `e`. -/

variable {G : C ⥤ Center C} [G.LaxBraided] (e : G ⋙ forget C ≅ 𝟭 C)

/-- The component of `e` at `X`, retyped as an isomorphism out of the underlying object of
`G.obj X`. This is definitionally `e.app X`; the name is needed because `rw` and `simp only`
cannot match the source `(G ⋙ forget C).obj X` against `(G.obj X).1`. -/
private def forgetIsoApp (X : C) : (G.obj X).1 ≅ X :=
  e.app X

omit [BraidedCategory C] [G.LaxBraided] in
private theorem map_f_comp_forgetIsoApp {X Y : C} (f : X ⟶ Y) :
    (G.map f).f ≫ (forgetIsoApp e Y).hom = (forgetIsoApp e X).hom ≫ f :=
  -- The composite with `forget C` has underlying morphism `(G.map f).f`.
  e.hom.naturality f

private theorem μ_f_comp_forgetIsoApp [NatTrans.IsMonoidal e.hom] (X Y : C) :
    (Functor.LaxMonoidal.μ G X Y).f ≫ (forgetIsoApp e (X ⊗ Y)).hom =
      (forgetIsoApp e X).hom ⊗ₘ (forgetIsoApp e Y).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  simp only [Functor.LaxMonoidal.comp_μ, forget_μ, Functor.LaxMonoidal.id_μ, Category.comp_id,
    forget_map] at h
  change (Functor.LaxMonoidal.μ G X Y).f ≫ e.hom.app (X ⊗ Y) =
    e.hom.app X ⊗ₘ e.hom.app Y
  -- `h` uses `(G ⋙ forget C).obj` and starts with the identity tensorator of `𝟭 C`;
  -- `forgetIsoApp` retypes the same component as a morphism out of `(G.obj _).1`.
  exact (congrArg (· ≫ e.hom.app (X ⊗ Y))
    (Category.id_comp (Functor.LaxMonoidal.μ G X Y).f)).symm.trans h

private theorem tensorHom_comp_braiding_eq [NatTrans.IsMonoidal e.hom] (X U : C) :
    ((forgetIsoApp e X).hom ⊗ₘ (forgetIsoApp e U).hom) ≫ (β_ X U).hom =
      ((G.obj X).2.β (G.obj U).1).hom ≫ ((forgetIsoApp e U).hom ⊗ₘ (forgetIsoApp e X).hom) := by
  have h := congrArg (fun g ↦ g.f ≫ (forgetIsoApp e (U ⊗ X)).hom)
    (Functor.LaxBraided.braided (F := G) X U)
  simp only [comp_f, Category.assoc, braiding_hom_f', map_f_comp_forgetIsoApp] at h
  have hleft := (congrArg (· ≫ (β_ X U).hom)
    (μ_f_comp_forgetIsoApp e X U).symm).trans (Category.assoc _ _ _)
  have hright := (Category.assoc _ _ _).trans <|
    congrArg (((G.obj X).2.β (G.obj U).1).hom ≫ ·) (μ_f_comp_forgetIsoApp e U X)
  -- The endpoints of `hleft`, `h`, and `hright` agree only through the definitional equality
  -- between `(G ⋙ forget C).obj` and `(G.obj _).1`; naming the three equations keeps that
  -- wrapper crossing visible, whereas a `calc` chain cannot elaborate its transitivity.
  exact hleft.trans <| h.trans hright

/-- The component `e.hom.app X` commutes with the half-braiding of `G.obj X` and the braiding of
`C`: the half-braiding of `G.obj X` is the braiding of `C` transported along `e`. -/
theorem whiskerRight_hom_app_comp_braiding [NatTrans.IsMonoidal e.hom] (X U : C) :
    e.hom.app X ▷ U ≫ (β_ X U).hom = ((G.obj X).2.β U).hom ≫ U ◁ e.hom.app X :=
  -- The following public statement converts `forgetIsoApp` back to the definitionally equal
  -- `e.hom.app`; the shared half-braiding lemma handles the substantive transport.
  (G.obj X).2.whiskerRight_comp_eq_of_tensorHom (forgetIsoApp e X).hom (forgetIsoApp e U) _
    (tensorHom_comp_braiding_eq e X U)

/-- A lax braided functor `G : C ⥤ Center C` with a monoidal isomorphism `e : G ⋙ forget C ≅ 𝟭 C`
is isomorphic to `ofBraided C`, by an isomorphism whose components lift those of `e`. -/
def isoOfBraided [NatTrans.IsMonoidal e.hom] : G ≅ ofBraided C :=
  NatIso.ofComponents
    (fun X ↦ mkIso (e.app X) (whiskerRight_hom_app_comp_braiding e X))
    (fun f ↦ by
      ext
      simp only [comp_f]
      -- The underlying hom of `mkIso (e.app _)` is the component retyped by
      -- `forgetIsoApp`, and the underlying map of `(ofBraided C).map f` is `f`.
      exact map_f_comp_forgetIsoApp e f)

@[simp]
lemma isoOfBraided_hom_app_f [NatTrans.IsMonoidal e.hom] (X : C) :
    ((isoOfBraided e).hom.app X).f = e.hom.app X :=
  by
    simp only [isoOfBraided, NatIso.ofComponents_hom_app]
    -- The hom of `e.app X` is definitionally `e.hom.app X`.
    exact mkIso_hom_f _ _

@[simp]
lemma isoOfBraided_inv_app_f [NatTrans.IsMonoidal e.hom] (X : C) :
    ((isoOfBraided e).inv.app X).f = e.inv.app X :=
  by
    simp only [isoOfBraided, NatIso.ofComponents_inv_app]
    -- The inverse of `e.app X` is definitionally `e.inv.app X`.
    exact mkIso_inv_f _ _

instance [NatTrans.IsMonoidal e.hom] : NatTrans.IsMonoidal (isoOfBraided e).hom where
  unit := by
    ext
    have h := NatTrans.IsMonoidal.unit (τ := e.hom)
    simp only [Functor.LaxMonoidal.comp_ε, forget_ε, Functor.LaxMonoidal.id_ε, forget_map] at h
    change (Functor.LaxMonoidal.ε G).f ≫ e.hom.app (𝟙_ C) = 𝟙 _
    -- As in the tensor calculation above, remove the identity tensorator while crossing the
    -- definitionally equal `(G ⋙ forget C).obj` and `(G.obj _).1` presentations.
    exact (congrArg (· ≫ e.hom.app (𝟙_ C))
      (Category.id_comp (Functor.LaxMonoidal.ε G).f)).symm.trans h
  tensor X Y := by
    ext
    simp only [comp_f, isoOfBraided_hom_app_f, tensor_f, ofBraided_μ_f]
    -- `forgetIsoApp` retypes the components of `e` on the underlying objects. The
    -- trailing identity is the tensorator of `ofBraided C` after forgetting.
    exact (μ_f_comp_forgetIsoApp e X Y).trans (Category.comp_id _).symm

end Uniqueness

end CategoryTheory.Center

end
