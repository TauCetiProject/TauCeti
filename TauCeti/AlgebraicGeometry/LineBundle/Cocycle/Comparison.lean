/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Comparing pulled-back unit cocycles

An isomorphism of pullbacks of two line bundles determines an isomorphism from
their pulled-back descent data to a cocycle twist. The transition equations on
intersections can be checked after restriction.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.Scheme.Modules Descent

variable {Z : Scheme.{u}}

/-- Each chart of the descent data of an invertible sheaf is invertible. -/
lemma isInvertible_descentData_chart {κ : Type u} {U : κ → Z.Opens}
    (L : Z.Modules) [SheafOfModules.isInvertible Z L] (a : κ) :
    SheafOfModules.isInvertible (U a).toScheme
      (((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L, inferInstance⟩)).obj a).obj :=
  SheafOfModules.isInvertible_pullback (U a).ι L

/-- An isomorphism between the pullbacks of two invertible sheaves induces a comparison
isomorphism from the pulled-back descent data to its cocycle twist. -/
def descentDataComparisonIso {κ : Type u} {U : κ → Z.Opens}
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
lemma descentDataComparisonIso_hom_app {κ : Type u} {U : κ → Z.Opens}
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
  exact congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) rfl
    (congrArg₂ (· ≫ ·) h2
      ((congrArg InducedCategory.Hom.hom (Category.comp_id _)).trans
        (congrArg (fun k ↦ (pullback (q ∣_ U a)).map k.hom) h3))))

private lemma appTop_morphismRestrict_homOfLE_apply {S : Scheme.{u}} (q : S ⟶ Z)
    {U V : Z.Opens} (h : U ≤ V) (x : Γ(V.toScheme, ⊤)) :
    (q ∣_ U).appTop ((Z.homOfLE h).appTop x) =
      (S.homOfLE (q.preimage_mono h)).appTop ((q ∣_ V).appTop x) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    morphismRestrict_homOfLE q U V h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- A transition equation for pullbacks of chart units gives the corresponding equation after
restricting the original chart units and cocycle to the pulled-back intersection. -/
lemma UnitCocycle.appTop_overlap_eq_of_restriction {κ : Type*} {U : κ → Z.Opens}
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

end TauCeti.AlgebraicGeometry
