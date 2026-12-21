/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.CompatibleGluing
public import TauCeti.AlgebraicGeometry.Scheme.Opens

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Uniqueness of line-bundle descent on geometric pushouts

Let `W → X`, `W → Y`, `X → Z` and `Y → Z` form a commutative square of schemes for which
the induced rings of sections form a pullback on each open of `Z`. Geometric pushouts satisfy
this condition. Two invertible sheaves on `Z` whose pullbacks to `X` and `Y` are identified
compatibly with the gluing on `W` are isomorphic
(`CategoryTheory.CommSq.nonempty_iso_of_pullback_iso` and
`CategoryTheory.CommSq.nonempty_iso_of_isCompatibleGluing`).

Global units exactness for scheme pushouts is proved in
`TauCeti.AlgebraicGeometry.Limits.Pushout`. Local unit lifting along a closed immersion over a
finite morphism is proved in `TauCeti.AlgebraicGeometry.Morphisms.Finite.UnitLifting`.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), Théorème 2.2.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–3.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.Scheme.Modules Descent

section CocycleComparison

variable {Z : Scheme.{u}}

/-- Each chart of the descent data of an invertible sheaf is invertible. -/
private lemma isInvertible_descentData_chart {κ : Type*} {U : κ → Z.Opens}
    (L : Z.Modules) [SheafOfModules.isInvertible Z L] (a : κ) :
    SheafOfModules.isInvertible (U a).toScheme
      (((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L, inferInstance⟩)).obj a).obj :=
  SheafOfModules.isInvertible_pullback (U a).ι L

/-- An isomorphism between the pullbacks of two invertible sheaves induces a comparison
isomorphism from the pulled-back descent data to its cocycle twist. -/
private def descentDataComparisonIso {κ : Type*} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) {L₁ L₂ : Z.Modules}
    [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (α : (pullback q).obj L₁ ≅ (pullback q).obj L₂)
    (σQ : ∀ a, ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)).obj a ≅
      ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a)
    :
    let fZ a := (U a).ι; let fS a := (q ⁻¹ᵁ U a).ι; let w a := morphismRestrict_ι q (U a)
    let D₂ := (qcohPseudofunctor.toDescentData fZ).obj
      ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)
    let c := UnitCocycle.ofIso ((qcohPseudofunctor.toDescentData fZ).obj
      ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)) D₂ σQ
        (isInvertible_descentData_chart L₂)
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
        (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).obj D₂ ≅
      (c.pull (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).twist
        ((Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
          (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).obj D₂) :=
  let fZ a := (U a).ι; let fS a := (q ⁻¹ᵁ U a).ι; let w a := morphismRestrict_ι q (U a)
  let Q₁ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩
  let Q₂ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj Q₁
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj Q₂
  let αQ : (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₁ ≅
      (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₂ := ObjectProperty.isoMk _ α
  ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).app Q₂) ≪≫
    ((qcohPseudofunctor.toDescentData fS).mapIso αQ).symm ≪≫
    ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).app Q₁).symm ≪≫
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).mapIso
      (UnitCocycle.isoTwistOfIso D₁ D₂ σQ (isInvertible_descentData_chart L₂)) ≪≫
    (UnitCocycle.ofIso D₁ D₂ σQ (isInvertible_descentData_chart L₂)).pullFunctorObjTwistIso
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w D₂

/-- Component formula for `descentDataComparisonIso`. -/
private lemma descentDataComparisonIso_hom_app {κ : Type*} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) {L₁ L₂ : Z.Modules}
    [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (α : (pullback q).obj L₁ ≅ (pullback q).obj L₂)
    (σQ : ∀ a, ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)).obj a ≅
      ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a)
    (a : κ) :
    ((descentDataComparisonIso q α σQ).hom.hom a).hom =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι q (U a)))).hom.app L₂ ≫
        (pullback (q ⁻¹ᵁ U a).ι).map α.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι q (U a)))).inv.app L₁ ≫
        (pullback (q ∣_ U a)).map (σQ a).hom.hom := by
  let Q₁ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩
  let Q₂ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩
  have h1 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom
    (fun a ↦ (U a).ι) (fun a ↦ (q ⁻¹ᵁ U a).ι) q (fun a ↦ q ∣_ U a)
    (fun a ↦ morphismRestrict_ι q (U a)) Q₂ a
  have h2 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom
    (fun a ↦ (U a).ι) (fun a ↦ (q ⁻¹ᵁ U a).ι) q (fun a ↦ q ∣_ U a)
    (fun a ↦ morphismRestrict_ι q (U a)) Q₁ a
  have h3 := UnitCocycle.isoTwistOfIso_hom_hom
    ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj Q₁)
    ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj Q₂) σQ
    (isInvertible_descentData_chart L₂) a
  simp only [descentDataComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.DescentData.comp_hom, UnitCocycle.pullFunctorObjTwistIso_hom_hom]
  -- The underlying modules of Q₁ and Q₂ reduce to L₁ and L₂ through the inclusion functor.
  erw [← h1, ← h2, Category.comp_id]
  congr 3
  apply InducedCategory.hom_ext
  erw [InducedCategory.comp_hom]
  refine congrArg (_ ≫ ·) ?_
  exact congrArg (fun k ↦ (pullback (q ∣_ U a)).map k.hom) h3

/-- A transition equation for pullbacks of chart units gives the corresponding equation after
restricting the original chart units and cocycle to the pulled-back intersection. -/
private lemma appTop_overlap_eq_of_restriction {κ : Type*} {U : κ → Z.Opens}
    (c : UnitCocycle fun a ↦ (U a).ι) {S : Scheme.{u}} (q : S ⟶ Z)
    {uZ : ∀ a, Γ((U a).toScheme, ⊤)ˣ} {u : ∀ a, Γ((q ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    (hspec : ∀ a, (q ∣_ U a).appTop (uZ a).val = (u a).val)
    (hov : ∀ a b,
      (S.homOfLE (inf_le_left : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U a)).appTop (u a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ q ∣_ U a) (fun a ↦ morphismRestrict_ι q (U a))).valInf a b =
      (S.homOfLE (inf_le_right : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U b)).appTop (u b).val)
    (a b : κ) :
    (q ∣_ (U a ⊓ U b)).appTop
      ((Z.homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).appTop (uZ a).val * c.valInf a b) =
    (q ∣_ (U a ⊓ U b)).appTop
      ((Z.homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).appTop (uZ b).val) := by
  rw [map_mul, appTop_morphismRestrict_homOfLE_apply, appTop_morphismRestrict_homOfLE_apply,
    hspec a, hspec b, ← c.pull_valInf_eq_appTop q a b]
  exact hov a b

end CocycleComparison

section GluingUniqueness

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Diagram chase comparing the pulled-back endomorphisms around the restricted square. -/
private lemma pullbackCompIsoOfCommSq_restrict_comp_eq
    (h : CommSq i j f g) {L₁ L₂ : Z.Modules}
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom)
    (V : Z.Opens) (σ : (pullback V.ι).obj L₁ ≅ (pullback V.ι).obj L₂) :
    (pullback (i ∣_ f ⁻¹ᵁ V)).map
        ((pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f V))).hom.app L₂ ≫
      (pullback (f ⁻¹ᵁ V).ι).map αX.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f V))).inv.app L₁ ≫
      (pullback (f ∣_ V)).map σ.hom) ≫
        (pullbackCompIsoOfCommSq (h.restrict V)).hom.app ((pullback V.ι).obj L₂) =
      (pullbackCompIsoOfCommSq (h.restrict V)).hom.app ((pullback V.ι).obj L₂) ≫
        (pullback (j.resLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V)
          (h.preimage_preimage_eq V).le)).map
        ((pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g V))).hom.app L₂ ≫
      (pullback (g ⁻¹ᵁ V).ι).map αY.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g V))).inv.app L₁ ≫
      (pullback (g ∣_ V)).map σ.hom) := by
  let jU := j.resLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V) (h.preimage_preimage_eq V).le
  let sqF := CommSq.mk (morphismRestrict_ι f V).symm
  let sqG := CommSq.mk (morphismRestrict_ι g V).symm
  let sqI := CommSq.mk (morphismRestrict_ι i (f ⁻¹ᵁ V)).symm
  let sqJ := CommSq.mk (Scheme.Hom.resLE_comp_ι j (h.preimage_preimage_eq V).le).symm
  have hαinv : (pullback i).map αX.inv ≫ (pullbackCompIsoOfCommSq h).hom.app L₁ =
      (pullbackCompIsoOfCommSq h).hom.app L₂ ≫ (pullback j).map αY.inv := by
    exact (CommSq.horiz_inv (f := (pullback i).mapIso αX)
      (i := (pullback j).mapIso αY) ⟨hα⟩).w
  -- Compare the two paths around the restriction cube for each bundle.
  have hc₁ := pullbackCompIsoOfCommSq_cube_comm h (h.restrict V)
    sqF sqG sqI sqJ L₁
  have hc₂ := reassoc_of% (pullbackCompIsoOfCommSq_cube_comm h
    (h.restrict V) sqF sqG sqI sqJ L₂)
  have hnatσ := (pullbackCompIsoOfCommSq (h.restrict V)).hom.naturality σ.hom
  have hnatX := reassoc_of% ((pullbackCompIsoOfCommSq sqI).inv.naturality αX.inv)
  have hnatY := (pullbackCompIsoOfCommSq sqJ).hom.naturality αY.inv
  simp only [Functor.comp_map] at hnatσ hnatX hnatY
  rw [← pullbackCompIsoOfCommSq_inv_app_eq_flip sqF L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqF.flip L₁,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqG L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqG.flip L₁,
    show sqF.flip.flip = sqF from rfl, show sqG.flip.flip = sqG from rfl]
  simp only [Functor.map_comp, Category.assoc]
  -- Move the chart isomorphism across the square and cancel it.
  rw [hnatσ, ← cancel_mono ((pullback jU).map ((pullback (g ∣_ V)).map σ.inv)),
    ← cancel_mono ((pullback jU).map ((pullbackCompIsoOfCommSq sqG).inv.app L₁))]
  simp only [Category.assoc, jU]
  have hσ := Iso.hom_inv_id_map_assoc σ (pullback (g ∣_ V) ⋙ pullback jU)
    ((pullback jU).map ((pullbackCompIsoOfCommSq sqG).inv.app L₁))
  dsimp only [Functor.comp_map, Functor.comp_obj, jU] at hσ
  rw [hσ, Iso.hom_inv_id_app_map]
  dsimp only [Functor.comp_obj]
  -- Apply cube coherence, then transport the inverse compatibility along i and j.
  rw [Category.comp_id, hc₁, hc₂, Iso.hom_inv_id_app_map_assoc, hnatX,
    ← Functor.map_comp_assoc, hαinv, Functor.map_comp_assoc, hnatY]

/-- Compatibility of the chart units extracted in `nonempty_iso_of_isCompatibleGluing`. -/
private lemma units_agree_of_isCompatibleGluing {κ : Type*} {U : κ → Z.Opens}
    (h : CommSq i j f g) {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₂]
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom)
    (a : κ) (σ : (pullback (U a).ι).obj L₁ ≅ (pullback (U a).ι).obj L₂)
    {uX : Γ((f ⁻¹ᵁ U a).toScheme, ⊤)ˣ} {uY : Γ((g ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    (huX : globalSectionsSmul ((pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂)) uX.val =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).hom.app L₂ ≫
        (pullback (f ⁻¹ᵁ U a).ι).map αX.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).inv.app L₁ ≫
        (pullback (f ∣_ U a)).map σ.hom)
    (huY : globalSectionsSmul ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)) uY.val =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).hom.app L₂ ≫
        (pullback (g ⁻¹ᵁ U a).ι).map αY.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).inv.app L₁ ≫
        (pullback (g ∣_ U a)).map σ.hom) :
    (i ∣_ f ⁻¹ᵁ U a).appTop uX.val =
      (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.preimage_preimage_eq (U a)).le).appTop
        uY.val := by
  let jU := j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.preimage_preimage_eq (U a)).le
  have hcomp_eq := pullbackCompIsoOfCommSq_restrict_comp_eq h αX αY hα (U a) σ
  rw [← huX, ← huY] at hcomp_eq
  -- The restricted source of the first map reduces to the preimage along the composite.
  erw [pullback_map_globalSectionsSmul, pullback_map_globalSectionsSmul,
    globalSectionsSmul_naturality] at hcomp_eq
  have : SheafOfModules.isInvertible (i ⁻¹ᵁ f ⁻¹ᵁ U a).toScheme
      ((pullback jU).obj ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂))) :=
    @SheafOfModules.isInvertible_pullback _ _ jU _
      (@SheafOfModules.isInvertible_pullback _ _ (g ∣_ U a) _
        (@SheafOfModules.isInvertible_pullback _ _ (U a).ι L₂ inferInstance))
  exact globalSectionsSmul_injective
    ((pullback jU).obj ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)))
    ((cancel_epi ((pullbackCompIsoOfCommSq (h.restrict (U a))).hom.app
      ((pullback (U a).ι).obj L₂))).mp hcomp_eq)

private lemma isPullback_appTop_restrict (h : CommSq i j f g) (U : Z.Opens)
    (hp : IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le)) :
    IsPullback (f ∣_ U).appTop (g ∣_ U).appTop (i ∣_ f ⁻¹ᵁ U).appTop
      (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le).appTop := by
  have hs := (h.isPullback_app_restrict_iff U (V := ⊤) (by simp)).mpr hp
  simp only [Scheme.Hom.preimage_top] at hs
  convert hs using 1
  exact (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le).app_eq_appLE

/-- Units on `Z` whose restrictions to `X` and `Y` satisfy the pulled-back cocycle overlap
equations satisfy the cocycle overlap equation on `Z`. -/
private lemma cocycle_overlap_of_pullback {κ : Type*} {U : κ → Z.Opens}
    (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
    (c : UnitCocycle fun a ↦ (U a).ι)
    {uX : ∀ a, Γ((f ⁻¹ᵁ U a).toScheme, ⊤)ˣ} {uY : ∀ a, Γ((g ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    {uZ : ∀ a, Γ((U a).toScheme, ⊤)ˣ}
    (hspec : ∀ a, (f ∣_ U a).appTop (uZ a).val = (uX a).val ∧
      (g ∣_ U a).appTop (uZ a).val = (uY a).val)
    (hovX : ∀ a b,
      (X.homOfLE (inf_le_left : f ⁻¹ᵁ U a ⊓ f ⁻¹ᵁ U b ≤ f ⁻¹ᵁ U a)).appTop (uX a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (f ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ f ∣_ U a) (fun a ↦ morphismRestrict_ι f (U a))).valInf a b =
      (X.homOfLE (inf_le_right : f ⁻¹ᵁ U a ⊓ f ⁻¹ᵁ U b ≤ f ⁻¹ᵁ U b)).appTop (uX b).val)
    (hovY : ∀ a b,
      (Y.homOfLE (inf_le_left : g ⁻¹ᵁ U a ⊓ g ⁻¹ᵁ U b ≤ g ⁻¹ᵁ U a)).appTop (uY a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (g ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ g ∣_ U a) (fun a ↦ morphismRestrict_ι g (U a))).valInf a b =
      (Y.homOfLE (inf_le_right : g ⁻¹ᵁ U a ⊓ g ⁻¹ᵁ U b ≤ g ⁻¹ᵁ U b)).appTop (uY b).val)
    (a b : κ) :
    (Z.homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).appTop (uZ a).val * c.valInf a b =
      (Z.homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).appTop (uZ b).val := by
  apply Limits.Types.ext_of_isPullback
    ((forget CommRingCat.{u}).map_isPullback (isPullback_appTop_restrict h _ (hp (U a ⊓ U b))))
  · exact appTop_overlap_eq_of_restriction c f (fun k ↦ (hspec k).1) hovX a b
  · exact appTop_overlap_eq_of_restriction c g (fun k ↦ (hspec k).2) hovY a b

private lemma compatibleGluing_comparison (h : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules}
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    (pullback i).map (eX₁.symm ≪≫ eX₂).hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map (eY₁.symm ≪≫ eY₂).hom := by
  rw [CommSq.isCompatibleGluing_iff] at h₁ h₂
  have sq₁ := CommSq.horiz_inv (f := (pullback i).mapIso eX₁)
    (i := (pullback j).mapIso eY₁) (g := φ.hom)
    (h := (pullbackCompIsoOfCommSq h).hom.app L₁) ⟨h₁⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
  exact (sq₁.horiz_comp (CommSq.mk h₂)).w

/-- Two invertible sheaves with pullback isomorphisms on the two sides of a sectionwise
pullback square are isomorphic if the isomorphisms agree on the overlap. -/
theorem _root_.CategoryTheory.CommSq.nonempty_iso_of_pullback_iso
    (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom) :
    Nonempty (L₁ ≅ L₂) := by
  choose U _ hzU hU₁ hU₂ using exists_isAffineOpen_mem_trivializations L₁ L₂
  have hcov : ⨆ z, U z = ⊤ := eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hzU z⟩
  let fZ z := (U z).ι
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)
  have hinv (z : Z) : SheafOfModules.isInvertible (U z).toScheme (D₂.obj z).obj :=
    isInvertible_descentData_chart (U := U) L₂ z
  let σQ (z : Z) : D₁.obj z ≅ D₂.obj z := ObjectProperty.isoMk _
    (((restrictFunctorIsoPullback (U z).ι).app L₁).symm ≪≫ (hU₁ z).some.symm ≪≫
      (hU₂ z).some ≪≫ (restrictFunctorIsoPullback (U z).ι).app L₂)
  let c := UnitCocycle.ofIso D₁ D₂ σQ hinv
  obtain ⟨uX, huX, hovX⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ f ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (f ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso f αX σQ)
  obtain ⟨uY, huY, hovY⟩ := UnitCocycle.exists_units_of_iso_twist
    (U := fun z ↦ g ⁻¹ᵁ U z)
    (fun z ↦ @SheafOfModules.isInvertible_pullback _ _ (g ∣_ U z) (D₂.obj z).obj (hinv z))
    (descentDataComparisonIso g αY σQ)
  have hagree (z : Z) : (i ∣_ f ⁻¹ᵁ U z).appTop (uX z).val =
      (j.resLE (g ⁻¹ᵁ U z) (i ⁻¹ᵁ f ⁻¹ᵁ U z) (h.preimage_preimage_eq (U z)).le).appTop
        (uY z).val :=
    units_agree_of_isCompatibleGluing h αX αY hα z ((ObjectProperty.ι _).mapIso (σQ z))
      ((huX z).trans (descentDataComparisonIso_hom_app f αX σQ z))
      ((huY z).trans (descentDataComparisonIso_hom_app g αY σQ z))
  choose uZ huZ_spec _ using fun z ↦
    (isPullback_appTop_restrict h _ (hp (U z))).existsUnique_unit (uX z) (uY z) (hagree z)
  let ψZ : D₂ ⟶ c.twist D₂ := c.smulToTwistHom D₂ (fun z ↦ (uZ z).val)
      (cocycle_overlap_of_pullback h hp c huZ_spec hovX hovY)
  have _ (z : Z) : IsIso (ψZ.hom z) := by
    apply (ObjectProperty.isIso_hom_iff (ψZ.hom z)).mp
    rw [UnitCocycle.smulToTwistHom_hom_hom]
    exact isIso_globalSectionsSmul_units _ (uZ z)
  let eD₂ : D₂ ≅ c.twist D₂ := Pseudofunctor.DescentData.isoMk (fun z ↦ asIso (ψZ.hom z)) ψZ.comm
  exact ⟨(ObjectProperty.ι (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).mapIso
    ((qcohPseudofunctor.fullyFaithfulToDescentData fZ
      (Scheme.ofArrows_opens_mem_fpqcTopology U hcov)).preimageIso
        (UnitCocycle.isoTwistOfIso D₁ D₂ σQ hinv ≪≫ eD₂.symm))⟩

/-- **Uniqueness of glued line bundles.** Two invertible sheaves on `Z` whose pullbacks to `X`
and `Y` are identified with `(L_X, L_Y)` compatibly with `φ` on `W` are isomorphic. -/
theorem _root_.CategoryTheory.CommSq.nonempty_iso_of_isCompatibleGluing
    (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    Nonempty (L₁ ≅ L₂) :=
  h.nonempty_iso_of_pullback_iso hp (eX₁.symm ≪≫ eX₂) (eY₁.symm ≪≫ eY₂)
    (compatibleGluing_comparison h φ h₁ h₂)

/-- Compatible gluings of two invertible sheaves on a geometric pushout are isomorphic. -/
theorem IsGeometricPushout.nonempty_iso_of_isCompatibleGluing
    (h : IsGeometricPushout i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.toCommSq.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.toCommSq.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    Nonempty (L₁ ≅ L₂) :=
  h.toCommSq.nonempty_iso_of_isCompatibleGluing h.isPullback_app φ h₁ h₂

end GluingUniqueness

end TauCeti.AlgebraicGeometry
