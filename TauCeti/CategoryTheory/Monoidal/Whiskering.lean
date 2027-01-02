/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CatCommSq
public import TauCeti.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Whiskering monoidal natural automorphisms

For a lax monoidal functor `F`, the group `Aut (LaxMonoidalFunctor.of F)` is the group of monoidal
natural automorphisms of `F`. This file records how these groups change along composition of
lax monoidal functors.

* Whiskering on the right with a lax monoidal functor `G` is a group homomorphism
  `Aut (LaxMonoidalFunctor.of F) →* Aut (LaxMonoidalFunctor.of (F ⋙ G))`
  (`CategoryTheory.Functor.whiskerRightAut`), and whiskering on the left with a lax
  monoidal functor `F` is a group homomorphism
  `Aut (LaxMonoidalFunctor.of G) →* Aut (LaxMonoidalFunctor.of (F ⋙ G))`
  (`CategoryTheory.Functor.whiskerLeftAut`), the automorphism-group map of
  `CategoryTheory.Functor.precomposeLaxMonoidal F`.
* Whiskering on the left with a lax monoidal functor `F` such that `F.precomposeLaxMonoidal` is
  fully faithful is an isomorphism of groups
  (`CategoryTheory.Functor.whiskerLeftAutEquiv`), stated for the bundled functor
  `LaxMonoidalFunctor.of (F ⋙ G)` so that its components are those of the composite. This applies
  to strong monoidal equivalences (`CategoryTheory.Functor.isEquivalence_precomposeLaxMonoidal`),
  and to full functors `F` whose tensorators are split monomorphisms such that every object of the
  target is a retract of an object `F.obj X`
  (`CategoryTheory.Functor.full_precomposeLaxMonoidal_of_retractClosure_eq_top` and
  `CategoryTheory.Functor.faithful_precomposeLaxMonoidal_of_retractClosure_eq_top`).
* Whiskering on the right with a fully faithful lax monoidal functor whose tensorators are
  epimorphisms, for instance a fully faithful strong monoidal functor, is an isomorphism of groups
  (`CategoryTheory.Functor.whiskerRightAutEquiv`).

A monoidal natural isomorphism `e : F ≅ G` between lax monoidal functors is an isomorphism
`LaxMonoidalFunctor.isoMk e` of the bundled functors, so conjugation by it identifies their
monoidal automorphism groups (Mathlib's `CategoryTheory.Aut.autMulEquivOfIso`). Whiskerings of
monoidal natural isomorphisms, and their transports `CategoryTheory.Iso.inverseCompIso` along the
inverse of a monoidal equivalence, are monoidal, as instances. Hence squares of lax monoidal
functors which commute up to monoidal isomorphisms can be pasted
(`CategoryTheory.CatCommSq.isMonoidal_vComp_iso_hom`).

These operations transport tensor automorphisms of fibre functors: base change of the value
algebra of a fibre functor is right whiskering, and changing the source category along a monoidal
equivalence is left whiskering.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

namespace LaxMonoidalFunctor

/-- Right whiskering of a monoidal natural isomorphism is monoidal. -/
instance {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (H : D ⥤ E) [H.LaxMonoidal]
    (u : F ≅ G) [NatTrans.IsMonoidal u.hom] :
    NatTrans.IsMonoidal (Functor.isoWhiskerRight u H).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight u.hom H))

/-- Left whiskering of a monoidal natural isomorphism is monoidal. -/
instance {G H : D ⥤ E} [G.LaxMonoidal] [H.LaxMonoidal] (F : C ⥤ D) [F.LaxMonoidal] (u : G ≅ H)
    [NatTrans.IsMonoidal u.hom] :
    NatTrans.IsMonoidal (Functor.isoWhiskerLeft F u).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft F u.hom))

/-- The vertical composite of two squares of lax monoidal functors which commute up to monoidal
isomorphisms commutes up to a monoidal isomorphism. -/
theorem _root_.CategoryTheory.CatCommSq.isMonoidal_vComp_iso_hom {A₁ A₂ A₃ D₁ D₂ D₃ : Type*}
    [Category* A₁] [Category* A₂] [Category* A₃] [Category* D₁] [Category* D₂] [Category* D₃]
    [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory A₃]
    [MonoidalCategory D₁] [MonoidalCategory D₂] [MonoidalCategory D₃]
    {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} {Q₃ : A₃ ⥤ D₃}
    [Q₁.LaxMonoidal] [Q₂.LaxMonoidal] [Q₃.LaxMonoidal]
    {F₁ : A₁ ⥤ A₂} {F₂ : A₂ ⥤ A₃} {L₁ : D₁ ⥤ D₂} {L₂ : D₂ ⥤ D₃}
    [F₁.LaxMonoidal] [F₂.LaxMonoidal] [L₁.LaxMonoidal] [L₂.LaxMonoidal]
    (h₁ : Q₁ ⋙ L₁ ≅ F₁ ⋙ Q₂) [NatTrans.IsMonoidal h₁.hom]
    (h₂ : Q₂ ⋙ L₂ ≅ F₂ ⋙ Q₃) [NatTrans.IsMonoidal h₂.hom] :
    NatTrans.IsMonoidal (CatCommSq.vComp' ⟨h₁⟩ ⟨h₂⟩).iso.hom :=
  -- This is the definition of the vertical composite of squares.
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight h₁ L₂ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F₁ h₂ ≪≫
      (Functor.associator _ _ _).symm).hom)

/-- Transporting a monoidal natural isomorphism `F ≅ e.functor ⋙ H` along the inverse of a monoidal
equivalence `e` gives a monoidal natural isomorphism `e.inverse ⋙ F ≅ H`. -/
instance {e : C ≌ D} [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] {F : C ⥤ E}
    {H : D ⥤ E} [F.LaxMonoidal] [H.LaxMonoidal] (u : F ≅ e.functor ⋙ H)
    [NatTrans.IsMonoidal u.hom] : NatTrans.IsMonoidal (Iso.inverseCompIso u).hom := by
  unfold Iso.inverseCompIso
  infer_instance

end LaxMonoidalFunctor

namespace Functor

open LaxMonoidalFunctor

/-- Whiskering monoidal natural automorphisms of `F` on the right with a lax monoidal functor
`G`. -/
def whiskerRightAut (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E) [G.LaxMonoidal] :
    Aut (LaxMonoidalFunctor.of F) →* Aut (LaxMonoidalFunctor.of (F ⋙ G)) where
  -- Instance search does not see through the objects of `LaxMonoidalFunctor.of (F ⋙ G)`, so
  -- the monoidality witness is passed explicitly.
  toFun u := Aut.of (@isoMk _ _ _ _ _ _ (of (F ⋙ G)) (of (F ⋙ G))
    (Functor.isoWhiskerRight (forgetAut F u).asIso G)
    (inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight (forgetAut F u).asIso.hom G))))
  map_one' := by
    ext X
    simp only [map_one, Aut.one_asIso, Functor.isoWhiskerRight_refl, Iso.refl_hom, id_hom,
      NatTrans.id_app]
    -- Normalize the bundling constructors across the `of` wrapper.
    dsimp only [isoMk, homMk, of]
    simp only [Iso.refl_hom, NatTrans.id_app]
  map_mul' u v := by
    ext X
    simp only [map_mul, Aut.mul_asIso, Functor.isoWhiskerRight_trans, Iso.trans_hom, comp_hom,
      NatTrans.comp_app]
    -- Normalize the bundling constructors across the `of` wrapper.
    dsimp only [isoMk, homMk, of]
    simp only [Iso.trans_hom, NatTrans.comp_app]

/-- The components of a right whiskered monoidal natural automorphism. -/
@[simp]
theorem whiskerRightAut_apply_asIso_hom_hom_app (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E)
    [G.LaxMonoidal] (u : Aut (LaxMonoidalFunctor.of F)) (X : C) :
    (whiskerRightAut F G u).asIso.hom.hom.app X = G.map (u.asIso.hom.hom.app X) := by
  rw [← forgetAut_apply_asIso_hom F u]
  simp only [whiskerRightAut, MonoidHom.coe_mk, OneHom.coe_mk]
  -- Normalize the bundling constructors across the `of` wrapper.
  dsimp only [isoMk, homMk, of]
  simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]

/-- Right whiskering with a fully faithful lax monoidal functor whose tensorators at the values of
`F` are epimorphisms is bijective on monoidal natural automorphisms. -/
private theorem whiskerRightAut_bijective (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E)
    [G.LaxMonoidal] [G.Full] [G.Faithful]
    [∀ X Y : C, Epi (Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y))] :
    Function.Bijective (whiskerRightAut F G) := by
  refine ⟨fun u v h ↦ ?_, fun v ↦ ?_⟩
  · ext X
    apply G.map_injective
    rw [← whiskerRightAut_apply_asIso_hom_hom_app, h, whiskerRightAut_apply_asIso_hom_hom_app]
  · let e : F ≅ F :=
      ((Functor.FullyFaithful.ofFullyFaithful G).whiskeringRight C).preimageIso
        (forgetAut (F ⋙ G) v).asIso
    have he : Functor.whiskerRight e.hom G = (forgetAut (F ⋙ G) v).asIso.hom :=
      ((Functor.FullyFaithful.ofFullyFaithful G).whiskeringRight C).map_preimage _
    have : NatTrans.IsMonoidal (Functor.whiskerRight e.hom G) := by
      rw [he]; infer_instance
    have : NatTrans.IsMonoidal e.hom := .of_whiskerRight e.hom G
    refine ⟨Aut.of (@isoMk _ _ _ _ _ _ (of F) (of F) e this), ?_⟩
    ext X
    rw [whiskerRightAut_apply_asIso_hom_hom_app, ← forgetAut_apply_asIso_hom (F ⋙ G) v, ← he]
    -- Normalize the bundling constructors across the `of` wrapper.
    dsimp only [isoMk, homMk, of]
    rw [Functor.whiskerRight_app]

/-- Whiskering on the right with a fully faithful lax monoidal functor `G` identifies the monoidal
natural automorphisms of `F` with those of `F ⋙ G`, provided that the tensorators of `G` at the
values of `F` are epimorphisms. This holds in particular when `G` is strong monoidal. -/
noncomputable def whiskerRightAutEquiv (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E)
    [G.LaxMonoidal] [G.Full] [G.Faithful]
    [∀ X Y : C, Epi (Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y))] :
    Aut (LaxMonoidalFunctor.of F) ≃* Aut (LaxMonoidalFunctor.of (F ⋙ G)) :=
  MulEquiv.ofBijective (whiskerRightAut F G) (whiskerRightAut_bijective F G)

/-- `whiskerRightAutEquiv F G` is right whiskering with `G`. -/
@[simp]
theorem whiskerRightAutEquiv_apply (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E)
    [G.LaxMonoidal] [G.Full] [G.Faithful]
    [∀ X Y : C, Epi (Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y))]
    (u : Aut (LaxMonoidalFunctor.of F)) :
    whiskerRightAutEquiv F G u = whiskerRightAut F G u := by
  rw [whiskerRightAutEquiv, MulEquiv.ofBijective_apply]

/-- `G` sends the components of the inverse image of a monoidal natural automorphism under
`whiskerRightAutEquiv F G` to the components of that automorphism. -/
@[simp]
theorem map_whiskerRightAutEquiv_symm_apply_asIso_hom_hom_app (F : C ⥤ D) [F.LaxMonoidal]
    (G : D ⥤ E) [G.LaxMonoidal] [G.Full] [G.Faithful]
    [∀ X Y : C, Epi (Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y))]
    (u : Aut (LaxMonoidalFunctor.of (F ⋙ G))) (X : C) :
    G.map (((whiskerRightAutEquiv F G).symm u).asIso.hom.hom.app X) = u.asIso.hom.hom.app X := by
  rw [← whiskerRightAut_apply_asIso_hom_hom_app, ← whiskerRightAutEquiv_apply,
    MulEquiv.apply_symm_apply]

/-- Whiskering monoidal natural automorphisms of `G` on the left with a lax monoidal functor
`F`. This is `Functor.mapAut` for `F.precomposeLaxMonoidal`, typed through
`LaxMonoidalFunctor.of (F ⋙ G)`. -/
def whiskerLeftAut (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E) [G.LaxMonoidal] :
    Aut (LaxMonoidalFunctor.of G) →* Aut (LaxMonoidalFunctor.of (F ⋙ G)) :=
  F.precomposeLaxMonoidal.mapAut (LaxMonoidalFunctor.of G)

/-- The components of a left whiskered monoidal natural automorphism. -/
@[simp]
theorem whiskerLeftAut_apply_asIso_hom_hom_app (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E)
    [G.LaxMonoidal] (u : Aut (LaxMonoidalFunctor.of G)) (X : C) :
    (whiskerLeftAut F G u).asIso.hom.hom.app X = u.asIso.hom.hom.app (F.obj X) := by
  -- The automorphism is stated in `Aut (F.precomposeLaxMonoidal.obj (of G))`, which is
  -- `Aut (of (F ⋙ G))` by definition, but `rw` does not see it.
  have h : (F.precomposeLaxMonoidal.mapAut (of G) u).asIso.hom.hom.app X =
      u.asIso.hom.hom.app (F.obj X) := by
    rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, precomposeLaxMonoidal_map_hom_app]
  exact h

section FullyFaithful

variable (F : C ⥤ D) [F.LaxMonoidal]
  [(F.precomposeLaxMonoidal (E := E)).Full] [(F.precomposeLaxMonoidal (E := E)).Faithful]

/-- Whiskering on the left with a lax monoidal functor `F` identifies the monoidal natural
automorphisms of `G` with those of `F ⋙ G`, provided that precomposition by `F` is fully faithful on
lax monoidal functors. This holds in particular when `F` is a strong monoidal equivalence of
categories (`Functor.isEquivalence_precomposeLaxMonoidal`). -/
noncomputable def whiskerLeftAutEquiv (G : D ⥤ E) [G.LaxMonoidal] :
    Aut (LaxMonoidalFunctor.of G) ≃* Aut (LaxMonoidalFunctor.of (F ⋙ G)) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (F.precomposeLaxMonoidal (E := E))).autMulEquivOfFullyFaithful (LaxMonoidalFunctor.of G)

/-- `whiskerLeftAutEquiv F G` is left whiskering with `F`. -/
@[simp]
theorem whiskerLeftAutEquiv_apply (G : D ⥤ E) [G.LaxMonoidal]
    (u : Aut (LaxMonoidalFunctor.of G)) :
    whiskerLeftAutEquiv F G u = whiskerLeftAut F G u := by
  -- The two sides have type `Aut (F.precomposeLaxMonoidal.obj (of G))` after unfolding their
  -- definitions. This is `Aut (of (F ⋙ G))` by definition, but `rw` does not see it.
  exact (FullyFaithful.ofFullyFaithful
    (F.precomposeLaxMonoidal (E := E))).autMulEquivOfFullyFaithful_apply (of G) u

/-- The component at `F.obj X` of the inverse image of a monoidal natural automorphism under
`whiskerLeftAutEquiv F G` is its component at `X`. -/
@[simp]
theorem whiskerLeftAutEquiv_symm_apply_asIso_hom_hom_app (G : D ⥤ E) [G.LaxMonoidal]
    (u : Aut (LaxMonoidalFunctor.of (F ⋙ G))) (X : C) :
    ((whiskerLeftAutEquiv F G).symm u).asIso.hom.hom.app (F.obj X) = u.asIso.hom.hom.app X := by
  rw [← whiskerLeftAut_apply_asIso_hom_hom_app, ← whiskerLeftAutEquiv_apply,
    MulEquiv.apply_symm_apply]

end FullyFaithful

end Functor

end CategoryTheory
