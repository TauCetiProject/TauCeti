/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Braided.Prod.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
/-!
# Exchange of separated actors in a monoidal product

Unitors exchange the objects (𝟙, d) and (c, 𝟙) without a braiding on either factor.
The natural exchange has unit identities and two tensor hexagons using the canonical
product sections. Its tensorator conjugate under any monoidal functor satisfies the
corresponding hexagons, independently of actions or rigid categories.
-/
public section
namespace CategoryTheory
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Prod

/-- Product actor exchange is natural in both actors, with the native tensor order. -/
def productActorExchangeNatIso :
    (tensorUnitLeft C).prod (tensorUnitRight D) ≅
      (tensorUnitRight C).prod (tensorUnitLeft D) :=
  (NatIso.prod (leftUnitorNatIso C) (rightUnitorNatIso D)) ≪≫
    (NatIso.prod (rightUnitorNatIso C) (leftUnitorNatIso D)).symm

/-- The two separated product actors exchange through the natural unitor comparison. -/
def productActorExchange (c : C) (d : D) :
    ((𝟙_ C, d) : C × D) ⊗ (c, 𝟙_ D) ≅ (c, 𝟙_ D) ⊗ (𝟙_ C, d) :=
  productActorExchangeNatIso.app (c, d)

/-- The natural exchange at a pair is the product of the two unitor comparisons. -/
@[simp] theorem productActorExchangeNatIso_app (c : C) (d : D) :
    (productActorExchangeNatIso (C := C) (D := D)).app (c, d) =
      (Iso.prod (λ_ c) (ρ_ d)) ≪≫ (Iso.prod (ρ_ c) (λ_ d)).symm := by
  rfl

/-- The characteristic forward components of actor exchange. -/
@[simp] theorem productActorExchange_hom (c : C) (d : D) :
    (productActorExchange c d).hom =
      Prod.mkHom ((λ_ c).hom ≫ (ρ_ c).inv) ((ρ_ d).hom ≫ (λ_ d).inv) := by
  rfl

/-- The characteristic inverse components of actor exchange. -/
@[simp] theorem productActorExchange_inv (c : C) (d : D) :
    (productActorExchange c d).inv =
      Prod.mkHom ((ρ_ c).hom ≫ (λ_ c).inv) ((λ_ d).hom ≫ (ρ_ d).inv) := by
  rfl

/-- The forward natural transformation has the characteristic unitor components. -/
@[simp] theorem productActorExchangeNatIso_hom_app (c : C) (d : D) :
    (productActorExchangeNatIso (C := C) (D := D)).hom.app (c, d) =
      Prod.mkHom ((λ_ c).hom ≫ (ρ_ c).inv) ((ρ_ d).hom ≫ (λ_ d).inv) := by
  rfl

/-- The inverse natural transformation has the characteristic unitor components. -/
@[simp] theorem productActorExchangeNatIso_inv_app (c : C) (d : D) :
    (productActorExchangeNatIso (C := C) (D := D)).inv.app (c, d) =
      Prod.mkHom ((ρ_ c).hom ≫ (λ_ c).inv) ((λ_ d).hom ≫ (ρ_ d).inv) := by
  rfl

/-- Actor exchange is natural in both product coordinates, in the actual tensor order. -/
theorem productActorExchange_naturality
    {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d') :
    ((Prod.mkHom (𝟙 (𝟙_ C)) g) ⊗ₘ (Prod.mkHom f (𝟙 (𝟙_ D)))) ≫
        (productActorExchange c' d').hom =
      (productActorExchange c d).hom ≫
        ((Prod.mkHom f (𝟙 (𝟙_ D))) ⊗ₘ (Prod.mkHom (𝟙 (𝟙_ C)) g)) := by
  have h := (productActorExchangeNatIso (C := C) (D := D)).hom.naturality
    (Prod.mkHom f g)
  simpa only [Functor.prod_map, tensorUnitLeft, tensorUnitRight, tensorLeft, tensorRight,
    curriedTensor_obj_map, Functor.flip_obj_map, curriedTensor_map_app,
    prodMonoidal_tensorHom, id_tensorHom, tensorHom_id, productActorExchange, Iso.app_hom] using h

/-- Exchange with a right unit is the canonical unitor comparison. -/
@[simp] theorem productActorExchange_unitRight (c : C) :
    productActorExchange c (𝟙_ D) =
      (λ_ ((c, 𝟙_ D) : C × D)) ≪≫ (ρ_ ((c, 𝟙_ D) : C × D)).symm := by
  unfold productActorExchange
  rw [productActorExchangeNatIso_app]
  -- The product unitors on the right are defined componentwise. This conversion
  -- exposes their two Iso.prod components so unitors_equal in D applies.
  change (Iso.prod (λ_ c) (ρ_ (𝟙_ D))) ≪≫ (Iso.prod (ρ_ c) (λ_ (𝟙_ D))).symm =
    (Iso.prod (λ_ c) (λ_ (𝟙_ D))) ≪≫ (Iso.prod (ρ_ c) (ρ_ (𝟙_ D))).symm
  rw [show λ_ (𝟙_ D) = ρ_ (𝟙_ D) from Iso.ext unitors_equal]

/-- Exchange with a left unit is the canonical unitor comparison. -/
@[simp] theorem productActorExchange_unitLeft (d : D) :
    productActorExchange (𝟙_ C) d =
      (ρ_ ((𝟙_ C, d) : C × D)) ≪≫ (λ_ ((𝟙_ C, d) : C × D)).symm := by
  unfold productActorExchange
  rw [productActorExchangeNatIso_app]
  -- The product unitors on the right are defined componentwise. This conversion
  -- exposes their two Iso.prod components so unitors_equal in C applies.
  change (Iso.prod (λ_ (𝟙_ C)) (ρ_ d)) ≪≫ (Iso.prod (ρ_ (𝟙_ C)) (λ_ d)).symm =
    (Iso.prod (ρ_ (𝟙_ C)) (ρ_ d)) ≪≫ (Iso.prod (λ_ (𝟙_ C)) (λ_ d)).symm
  rw [show λ_ (𝟙_ C) = ρ_ (𝟙_ C) from Iso.ext unitors_equal]

/-- The full separated C-actor hexagon, including the D-unit tensor constraint. -/
theorem productActorExchange_tensorC (c c' : C) (d : D) :
    productActorExchange (c ⊗ c') d =
    tensorIso (Iso.refl ((𝟙_ C, d) : C × D))
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c').symm ≪≫
      (α_ ((𝟙_ C, d) : C × D) (c, 𝟙_ D) (c', 𝟙_ D)).symm ≪≫
      tensorIso (productActorExchange c d) (Iso.refl ((c', 𝟙_ D) : C × D)) ≪≫
      α_ ((c, 𝟙_ D) : C × D) (𝟙_ C, d) (c', 𝟙_ D) ≪≫
      tensorIso (Iso.refl ((c, 𝟙_ D) : C × D)) (productActorExchange c' d) ≪≫
      (α_ ((c, 𝟙_ D) : C × D) (c', 𝟙_ D) (𝟙_ C, d)).symm ≪≫
      tensorIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c')
        (Iso.refl ((𝟙_ C, d) : C × D)) := by
  apply Iso.ext
  apply Prod.hom_ext <;>
    dsimp [productActorExchange, productActorExchangeNatIso,
      Functor.Monoidal.μIso, tensorIso, Iso.prod,
      leftUnitorNatIso, rightUnitorNatIso] <;>
    simp only [Prod.sectL_μ, Prod.sectL_δ] <;> monoidal

/-- The full separated D-actor hexagon, including the C-unit tensor constraint. -/
theorem productActorExchange_tensorD (c : C) (d d' : D) :
    productActorExchange c (d ⊗ d') =
    tensorIso (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d').symm
      (Iso.refl ((c, 𝟙_ D) : C × D)) ≪≫
      α_ ((𝟙_ C, d) : C × D) (𝟙_ C, d') (c, 𝟙_ D) ≪≫
      tensorIso (Iso.refl ((𝟙_ C, d) : C × D)) (productActorExchange c d') ≪≫
      (α_ ((𝟙_ C, d) : C × D) (c, 𝟙_ D) (𝟙_ C, d')).symm ≪≫
      tensorIso (productActorExchange c d) (Iso.refl ((𝟙_ C, d') : C × D)) ≪≫
      α_ ((c, 𝟙_ D) : C × D) (𝟙_ C, d) (𝟙_ C, d') ≪≫
      tensorIso (Iso.refl ((c, 𝟙_ D) : C × D))
        (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d') := by
  apply Iso.ext
  apply Prod.hom_ext <;>
    dsimp [productActorExchange, productActorExchangeNatIso,
      Functor.Monoidal.μIso, tensorIso, Iso.prod,
      leftUnitorNatIso, rightUnitorNatIso] <;>
    monoidal

end Prod

namespace Functor

open CategoryTheory.Prod

/-- Tensorator conjugation transports actor exchange along any monoidal functor. -/
def mappedActorExchange {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c : C) (d : D) :
    F.obj (𝟙_ C, d) ⊗ F.obj (c, 𝟙_ D) ≅ F.obj (c, 𝟙_ D) ⊗ F.obj (𝟙_ C, d) :=
  Functor.Monoidal.μIso F (𝟙_ C, d) (c, 𝟙_ D) ≪≫
    F.mapIso (productActorExchange c d) ≪≫
    (Functor.Monoidal.μIso F (c, 𝟙_ D) (𝟙_ C, d)).symm

/-- The forward mapped exchange is tensorator conjugation of the actor map. -/
@[simp] theorem mappedActorExchange_hom {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c : C) (d : D) :
    (mappedActorExchange F c d).hom =
      Functor.LaxMonoidal.μ F (𝟙_ C, d) (c, 𝟙_ D) ≫
        F.map (productActorExchange c d).hom ≫
        Functor.OplaxMonoidal.δ F (c, 𝟙_ D) (𝟙_ C, d) := by
  rfl

/-- The inverse mapped exchange uses the reversed tensorator conjugation. -/
@[simp] theorem mappedActorExchange_inv {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c : C) (d : D) :
    (mappedActorExchange F c d).inv =
      Functor.LaxMonoidal.μ F (c, 𝟙_ D) (𝟙_ C, d) ≫
        F.map (productActorExchange c d).inv ≫
        Functor.OplaxMonoidal.δ F (𝟙_ C, d) (c, 𝟙_ D) := by
  simp only [mappedActorExchange, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc]

-- The two source hexagons have different tensorator pastings. Their mapped hom
-- equalities share one normalization after whiskered inverse cancellation.
private theorem mappedActorExchange_tensor_pastings
    {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c c' : C) (d d' : D) :
    (mappedActorExchange F (c ⊗ c') d ≪≫
      tensorIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm
        (Iso.refl (F.obj (𝟙_ C, d))) =
    tensorIso (Iso.refl (F.obj (𝟙_ C, d)))
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm ≪≫
      (α_ (F.obj (𝟙_ C, d)) (F.obj (c, 𝟙_ D)) (F.obj (c', 𝟙_ D))).symm ≪≫
      tensorIso (mappedActorExchange F c d) (Iso.refl (F.obj (c', 𝟙_ D))) ≪≫
      α_ (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d)) (F.obj (c', 𝟙_ D)) ≪≫
      tensorIso (Iso.refl (F.obj (c, 𝟙_ D))) (mappedActorExchange F c' d) ≪≫
      (α_ (F.obj (c, 𝟙_ D)) (F.obj (c', 𝟙_ D)) (F.obj (𝟙_ C, d))).symm) ∧
    (mappedActorExchange F c (d ⊗ d') ≪≫
      tensorIso (Iso.refl (F.obj (c, 𝟙_ D)))
        (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm =
    tensorIso (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm
      (Iso.refl (F.obj (c, 𝟙_ D))) ≪≫
      α_ (F.obj (𝟙_ C, d)) (F.obj (𝟙_ C, d')) (F.obj (c, 𝟙_ D)) ≪≫
      tensorIso (Iso.refl (F.obj (𝟙_ C, d))) (mappedActorExchange F c d') ≪≫
      (α_ (F.obj (𝟙_ C, d)) (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d'))).symm ≪≫
      tensorIso (mappedActorExchange F c d) (Iso.refl (F.obj (𝟙_ C, d'))) ≪≫
      α_ (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d)) (F.obj (𝟙_ C, d'))) := by
  constructor <;> apply Iso.ext
  case' left =>
    have h := congrArg (fun I =>
      Functor.Monoidal.μIso F (𝟙_ C, d) (c ⊗ c', 𝟙_ D) ≪≫ F.mapIso I ≪≫
        (Functor.Monoidal.μIso F (c ⊗ c', 𝟙_ D) (𝟙_ C, d)).symm ≪≫
        tensorIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm
          (Iso.refl (F.obj (𝟙_ C, d))))
      (productActorExchange_tensorC c c' d)
    have hHom := congrArg Iso.hom h
    have hCancel := MonoidalCategory.inv_hom_whiskerRight_assoc
      (F.mapIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c').symm) (F.obj (𝟙_ C, d))
      (Functor.OplaxMonoidal.δ F (c, 𝟙_ D) (c', 𝟙_ D) ▷ F.obj (𝟙_ C, d))
    simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at hCancel
  case' right =>
    have h := congrArg (fun I =>
      Functor.Monoidal.μIso F (𝟙_ C, d ⊗ d') (c, 𝟙_ D) ≪≫ F.mapIso I ≪≫
        (Functor.Monoidal.μIso F (c, 𝟙_ D) (𝟙_ C, d ⊗ d')).symm ≪≫
        tensorIso (Iso.refl (F.obj (c, 𝟙_ D)))
          (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm)
      (productActorExchange_tensorD c d d')
    have hHom := congrArg Iso.hom h
    have hCancel := MonoidalCategory.whiskerLeft_inv_hom_assoc
      (F.obj (c, 𝟙_ D)) (F.mapIso (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d').symm)
      (F.obj (c, 𝟙_ D) ◁ Functor.OplaxMonoidal.δ F (𝟙_ C, d) (𝟙_ C, d'))
    simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at hCancel
  all_goals
    simpa only [mappedActorExchange, Functor.OplaxMonoidal.comp_δ,
      Functor.LaxMonoidal.comp_μ, Prod.sectL_obj, Prod.sectR_obj,
      Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.Monoidal.μIso_hom,
      Functor.Monoidal.μIso_inv, MonoidalCategory.tensorIso_hom, Iso.refl_hom, Functor.map_comp,
      Functor.map_id, Functor.Monoidal.map_tensor, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.δ_μ_assoc,
      Functor.Monoidal.μ_δ, Functor.Monoidal.δ_μ,
      Functor.Monoidal.whiskerLeft_μ_δ, Functor.Monoidal.whiskerLeft_δ_μ,
      Functor.Monoidal.whiskerRight_μ_δ, Functor.Monoidal.whiskerRight_δ_μ,
      Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
      Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc,
      MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, hCancel,
      Category.id_comp, Category.comp_id] using hHom

/-- The mapped C-hexagon, with every associator and section tensorator retained. -/
theorem productActorExchange_mapped_tensorC
    {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c c' : C) (d : D) :
    mappedActorExchange F (c ⊗ c') d ≪≫
      tensorIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm
        (Iso.refl (F.obj (𝟙_ C, d))) =
    tensorIso (Iso.refl (F.obj (𝟙_ C, d)))
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm ≪≫
      (α_ (F.obj (𝟙_ C, d)) (F.obj (c, 𝟙_ D)) (F.obj (c', 𝟙_ D))).symm ≪≫
      tensorIso (mappedActorExchange F c d) (Iso.refl (F.obj (c', 𝟙_ D))) ≪≫
      α_ (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d)) (F.obj (c', 𝟙_ D)) ≪≫
      tensorIso (Iso.refl (F.obj (c, 𝟙_ D))) (mappedActorExchange F c' d) ≪≫
      (α_ (F.obj (c, 𝟙_ D)) (F.obj (c', 𝟙_ D)) (F.obj (𝟙_ C, d))).symm := by
  exact (mappedActorExchange_tensor_pastings F c c' d d).1

/-- The mapped D-hexagon, with the opposite separated tensor order. -/
theorem productActorExchange_mapped_tensorD
    {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c : C) (d d' : D) :
    mappedActorExchange F c (d ⊗ d') ≪≫
      tensorIso (Iso.refl (F.obj (c, 𝟙_ D)))
        (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm =
    tensorIso (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm
      (Iso.refl (F.obj (c, 𝟙_ D))) ≪≫
      α_ (F.obj (𝟙_ C, d)) (F.obj (𝟙_ C, d')) (F.obj (c, 𝟙_ D)) ≪≫
      tensorIso (Iso.refl (F.obj (𝟙_ C, d))) (mappedActorExchange F c d') ≪≫
      (α_ (F.obj (𝟙_ C, d)) (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d'))).symm ≪≫
      tensorIso (mappedActorExchange F c d) (Iso.refl (F.obj (𝟙_ C, d'))) ≪≫
      α_ (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d)) (F.obj (𝟙_ C, d')) := by
  exact (mappedActorExchange_tensor_pastings F c c d d').2

end Functor

end CategoryTheory
