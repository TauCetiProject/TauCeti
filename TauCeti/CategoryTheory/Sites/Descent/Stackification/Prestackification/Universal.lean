/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Stackification.Prestackification

/-!
# The universal property of the Hom-sheafification

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, `J` a Grothendieck topology on `C`, and
`toPrestackification J F : F ⟶ prestackification J F` the comparison of `F` with its
Hom-sheafification. For every prestack `G`, precomposition with this comparison is an equivalence
from the category of strong transformations `prestackification J F ⟶ G` and their modifications to
the category of strong transformations `F ⟶ G` and their modifications
(`prestackificationUniversal`): the Hom-sheafification is the associated prestack of `F`.

The extension `prestackificationLift J ψ` of `ψ : F ⟶ G` is `ψ` on objects. The comparison is
locally fully faithful, so a morphism of the Hom-sheafification is locally given by morphisms of
`F`, and its image is glued in the prestack `G` from the images of these under `ψ`
(`StrongTrans.liftHom`). If `ψ` itself is locally fully faithful, then the components of its
extension are fully faithful (`fullyFaithfulPrestackificationLift`).

## Main declarations

* `TauCeti.Stack.Prestackification.prestackificationLift` and
  `TauCeti.Stack.Prestackification.toPrestackificationCompLiftIso`: the extension of a strong
  transformation into a prestack.
* `TauCeti.Stack.Prestackification.prestackificationUniversal`: the universal property.

## References

* [Stacks Project, Section 02ZM](https://stacks.math.columbia.edu/tag/02ZM)
* [Stacks Project, Lemma 02ZN](https://stacks.math.columbia.edu/tag/02ZN)
-/

public section

noncomputable section

universe v' u' v u

open CategoryTheory Opposite Bicategory Pseudofunctor Pseudofunctor.StrongTrans

namespace TauCeti.Stack.Prestackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]
  {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} [G.IsPrestack J]

/-- The functor between the fibres over `U` underlying `prestackificationLift J ψ`: it is `ψ` on
objects, and sends a morphism of the Hom-sheafification, which is locally given by morphisms of
`F`, to the morphism glued from the images of these under `ψ`. -/
-- The body is exposed so that the functor is `ψ` on objects by definition.
@[expose] def Fiber.lift (ψ : F ⟶ G) (U : C) : Fiber J F U ⥤ G.obj (.mk (op U)) where
  obj M := (ψ.app (.mk (op U))).toFunctor.obj M.obj
  map {M N} z := (toPrestackification J F).liftHom J ψ (M := M.obj) (N := N.obj) z
  map_id M := liftHom_id (toPrestackification J F) J ψ (M := M.obj)
  map_comp {M N P} z z' := liftHom_comp (toPrestackification J F) J ψ (M := M.obj) (N := N.obj)
    (Q := P.obj) z z'

@[simp]
lemma Fiber.lift_obj (ψ : F ⟶ G) {U : C} (M : Fiber J F U) :
    (Fiber.lift J ψ U).obj M = (ψ.app (.mk (op U))).toFunctor.obj M.obj := (rfl)

lemma Fiber.lift_map (ψ : F ⟶ G) {U : C} {M N : F.obj (.mk (op U))}
    (z : Fiber.mk (J := J) M ⟶ Fiber.mk N) :
    (Fiber.lift J ψ U).map z = (toPrestackification J F).liftHom J ψ z := (rfl)

/-- On the images of morphisms of `F`, the functor `Fiber.lift J ψ U` is `ψ`. -/
-- A pre-lemma (`simp↓`), so that it applies before `toFiber_map` rewrites the argument: the simp
-- normal form of the argument, `Fiber.homMk (F.presheafHomObjHomEquiv y)`, has its implicit
-- arguments and the type arguments of the coercion rewritten too, which no fixed left side matches.
@[simp↓]
lemma Fiber.lift_map_toFiber_map (ψ : F ⟶ G) {U : C} {M N : F.obj (.mk (op U))} (y : M ⟶ N) :
    (Fiber.lift J ψ U).map ((toFiber J F U).map y) = (ψ.app (.mk (op U))).toFunctor.map y :=
  liftHom_map (toPrestackification J F) J ψ y

/-- The functors `Fiber.lift J ψ` commute with the pullback functors, through the naturality
isomorphisms of `ψ`. -/
def Fiber.liftNatIso (ψ : F ⟶ G) {U V : C} (q : V ⟶ U) :
    Fiber.pullback J F q ⋙ Fiber.lift J ψ V ≅ Fiber.lift J ψ U ⋙ (G.map q.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun M ↦ (Cat.Hom.toNatIso (ψ.naturality q.op.toLoc)).app M.obj)
    fun {M N} z ↦ by
      have h := (liftHom_naturality (toPrestackification J F) J ψ (M := M.obj) (N := N.obj) q
        z).trans (Category.assoc _ _ _).symm
      -- The naturality isomorphisms of `toPrestackification` are identities.
      rw [naturalityObjIso_hom, naturalityObjIso_inv,
        toPrestackification_naturality_hom_toNatTrans_app,
        toPrestackification_naturality_inv_toNatTrans_app] at h
      have e := (Iso.eq_comp_inv _).1 ((congrArg ((toPrestackification J F).liftHom J ψ)
        ((Category.id_comp _).trans (Category.comp_id _))).symm.trans h)
      rw [naturalityObjIso_hom, naturalityObjIso_hom] at e
      exact e

@[simp]
lemma Fiber.liftNatIso_hom_app (ψ : F ⟶ G) {U V : C} (q : V ⟶ U) (M : Fiber J F U) :
    (Fiber.liftNatIso J ψ q).hom.app M = (ψ.naturality q.op.toLoc).hom.toNatTrans.app M.obj := (rfl)

@[simp]
lemma Fiber.liftNatIso_inv_app (ψ : F ⟶ G) {U V : C} (q : V ⟶ U) (M : Fiber J F U) :
    (Fiber.liftNatIso J ψ q).inv.app M = (ψ.naturality q.op.toLoc).inv.toNatTrans.app M.obj := (rfl)

private def liftComparison (ψ : F ⟶ G) (a : LocallyDiscrete Cᵒᵖ) :
    (essSurjExtension J F).toObj a.as ⋙ Fiber.lift J ψ a.as.unop ≅ (ψ.app a).toFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun p ↦ by
    exact (Category.comp_id _).trans
      ((Fiber.lift_map_toFiber_map J ψ p).trans (Category.id_comp _).symm)

private lemma liftComparison_naturality (ψ : F ⟶ G) {a b : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (x : F.obj a) :
    (liftComparison J ψ b).hom.app ((F.map f).toFunctor.obj x) ≫
        (ψ.naturality f).hom.toNatTrans.app x =
      (Fiber.lift J ψ b.as.unop).map (((essSurjExtension J F).toObjIso f.as).hom.app x) ≫
        (Fiber.liftNatIso J ψ f.as.unop).hom.app (Fiber.mk x) ≫
          (G.map f).toFunctor.map ((liftComparison J ψ a).hom.app x) := by
  rw [essSurjExtension_toObjIso_hom_app]
  -- The comparison components are identities, and the naturality component is that of `ψ`.
  change 𝟙 _ ≫ (ψ.naturality f).hom.toNatTrans.app x =
    (Fiber.lift J ψ b.as.unop).map (𝟙 (Fiber.mk ((F.map f).toFunctor.obj x))) ≫
      (ψ.naturality f).hom.toNatTrans.app x ≫ (G.map f).toFunctor.map (𝟙 _)
  have h₁ := (Fiber.lift J ψ b.as.unop).map_id (Fiber.mk ((F.map f).toFunctor.obj x))
  have h₂ := (G.map f).toFunctor.map_id ((ψ.app a).toFunctor.obj x)
  -- The identity endpoints use the lifted fibre functor and the composite `ψ.app a ≫ G.map f`.
  erw [h₁, h₂, Category.id_comp, Category.id_comp, Category.comp_id]

/-- The extension along `toPrestackification J F` of a strong transformation `ψ : F ⟶ G` into a
prestack. It is `ψ` on objects, with the naturality isomorphisms of `ψ`, and its value on a morphism
of the Hom-sheafification is glued from the images under `ψ` of local morphisms of `F`. -/
-- The body is exposed so that the components are `Fiber.lift` by definition.
@[expose] def prestackificationLift (ψ : F ⟶ G) : prestackification J F ⟶ G :=
  (essSurjExtension J F).lift (fun a ↦ Fiber.lift J ψ a.as.unop)
    (fun {_ _} f ↦ Fiber.liftNatIso J ψ f.as.unop)
    (by exact ⟨ψ, liftComparison J ψ, fun {_ _} f x ↦ liftComparison_naturality J ψ f x⟩)

/-- The components of `prestackificationLift J ψ` are the functors `Fiber.lift J ψ`. -/
@[simp]
lemma prestackificationLift_app_toFunctor (ψ : F ⟶ G) (a : LocallyDiscrete Cᵒᵖ) :
    ((prestackificationLift J ψ).app a).toFunctor = Fiber.lift J ψ a.as.unop :=
  EssSurjExtension.lift_app_toFunctor ..

/-- The naturality isomorphisms of `prestackificationLift J ψ` are those of `ψ`. -/
@[simp]
lemma prestackificationLift_naturality_hom_toNatTrans_app (ψ : F ⟶ G) {a b : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (M : Fiber J F a.as.unop) :
    ((prestackificationLift J ψ).naturality f).hom.toNatTrans.app M =
      (ψ.naturality f).hom.toNatTrans.app M.obj :=
  EssSurjExtension.lift_naturality_hom_toNatTrans_app ..

/-- The inverse naturality isomorphisms of `prestackificationLift J ψ` are those of `ψ`. -/
@[simp]
lemma prestackificationLift_naturality_inv_toNatTrans_app (ψ : F ⟶ G) {a b : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (M : Fiber J F a.as.unop) :
    ((prestackificationLift J ψ).naturality f).inv.toNatTrans.app M =
      (ψ.naturality f).inv.toNatTrans.app M.obj :=
  EssSurjExtension.lift_naturality_inv_toNatTrans_app ..

/-- The extension `prestackificationLift J ψ` restricts to `ψ` along `toPrestackification J F`,
through identities on objects. -/
def toPrestackificationCompLiftIso (ψ : F ⟶ G) :
    toPrestackification J F ≫ prestackificationLift J ψ ≅ ψ :=
  (essSurjExtension J F).strongTransCompLiftIso ψ (fun a ↦ Fiber.lift J ψ a.as.unop)
    (fun {_ _} f ↦ Fiber.liftNatIso J ψ f.as.unop)
    (by exact liftComparison J ψ) (by exact fun {_ _} f x ↦ liftComparison_naturality J ψ f x)

@[simp]
lemma toPrestackificationCompLiftIso_hom_as_app_toNatTrans_app (ψ : F ⟶ G)
    (a : LocallyDiscrete Cᵒᵖ) (M : F.obj a) :
    ((toPrestackificationCompLiftIso J ψ).hom.as.app a).toNatTrans.app M = 𝟙 _ :=
  EssSurjExtension.strongTransCompLiftIso_hom_app ..

@[simp]
lemma toPrestackificationCompLiftIso_inv_as_app_toNatTrans_app (ψ : F ⟶ G)
    (a : LocallyDiscrete Cᵒᵖ) (M : F.obj a) :
    ((toPrestackificationCompLiftIso J ψ).inv.as.app a).toNatTrans.app M = 𝟙 _ :=
  EssSurjExtension.strongTransCompLiftIso_inv_app ..

variable (F G) in
/-- Precomposition with the comparison of `F` with its Hom-sheafification is an equivalence on
strong transformations into a prestack. -/
instance isEquivalence_precomp_toPrestackification :
    (precomp G (toPrestackification J F)).IsEquivalence where
  faithful := faithful_precomp G _ J
  full := full_precomp G _ J
  essSurj := ⟨fun ψ ↦ ⟨prestackificationLift J ψ, ⟨toPrestackificationCompLiftIso J ψ⟩⟩⟩

variable (F G) in
/-- **The universal property of the Hom-sheafification**: for a prestack `G`, precomposition with
`toPrestackification J F` is an equivalence from the category of strong transformations
`prestackification J F ⟶ G` and their modifications to the category of strong transformations
`F ⟶ G` and their modifications. -/
def prestackificationUniversal : (prestackification J F ⟶ G) ≌ (F ⟶ G) :=
  (precomp G (toPrestackification J F)).asEquivalence

@[simp]
lemma prestackificationUniversal_functor :
    (prestackificationUniversal J F G).functor = precomp G (toPrestackification J F) := (rfl)

/-- The inverse of `prestackificationUniversal` sends `ψ : F ⟶ G` to its extension
`prestackificationLift J ψ`, up to an invertible modification. -/
def prestackificationUniversalInverseObjIso (ψ : F ⟶ G) :
    (prestackificationUniversal J F G).inverse.obj ψ ≅ prestackificationLift J ψ :=
  (prestackificationUniversal J F G).fullyFaithfulFunctor.preimageIso
    ((prestackificationUniversal J F G).counitIso.app ψ ≪≫
      (toPrestackificationCompLiftIso J ψ).symm)

/-- If `ψ : F ⟶ G` is locally fully faithful, the components of its extension to the
Hom-sheafification are fully faithful. -/
def fullyFaithfulPrestackificationLift (ψ : F ⟶ G) [ψ.IsLocallyFull J] [ψ.IsLocallyFaithful J]
    (U : C) : ((prestackificationLift J ψ).app (.mk (op U))).toFunctor.FullyFaithful where
  preimage {M N} t :=
    ψ.liftHom J (toPrestackification J F) (M := Fiber.obj M) (N := Fiber.obj N) t
  map_preimage {M N} t :=
    ψ.liftHom_liftHom J (toPrestackification J F) (M := Fiber.obj M) (N := Fiber.obj N) t
  preimage_map {M N} z :=
    (toPrestackification J F).liftHom_liftHom J ψ (M := Fiber.obj M) (N := Fiber.obj N) z

/-- If `ψ : F ⟶ G` is locally essentially surjective, so is its extension to the
Hom-sheafification, which is `ψ` on objects. -/
instance isLocallyEssSurj_prestackificationLift (ψ : F ⟶ G) [ψ.IsLocallyEssSurj J] :
    (prestackificationLift J ψ).IsLocallyEssSurj J where
  exists_covering_lift A := IsLocallyEssSurj.exists_covering_lift (η := ψ) (J := J) A

end TauCeti.Stack.Prestackification
