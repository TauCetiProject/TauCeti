/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic

/-!
# Pivotal comparisons for functors from free rigid categories
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.DualitySignature.FreeRigid

variable {S : DualitySignature} {D : Type*} [Category D] [MonoidalCategory D]
  [RigidCategory D] [PivotalCategory D]

noncomputable section

/-- The actual chosen pivotal comparison followed by the native inverse bidual comparison. -/
def evaluatedPivotalIso (F : S.FreeRigid ⥤ D) [F.Monoidal]
    (X : S.FreeRigid) : F.obj X ≅ F.obj Xᘁᘁ :=
  pivotalIsoApp (F.obj X) ≪≫ (F.mapDoubleRightDualIso X).symm

/-- The pivotal comparison is the chosen pivotal map followed by the inverse bidual map. -/
theorem evaluatedPivotalIso_hom
    (F : S.FreeRigid ⥤ D) [F.Monoidal]
    (X : S.FreeRigid) :
    (evaluatedPivotalIso F X).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv := by
  dsimp only [evaluatedPivotalIso]
  exact (Iso.trans_hom _ _).trans
    (congrArg ((pivotalIsoApp (F.obj X)).hom ≫ ·) (Iso.symm_hom _))


/-- A single structural pivotal square before the full natural isomorphism is available. -/
theorem evaluatedPivotalIso_hom_comp_wordIso_bidual_hom
    (F G : S.FreeRigid ⥤ D) [F.Monoidal] [G.Monoidal]
    (e : ∀ c : S.Obj, F.obj (DualitySignature.FreeRigid.of c) ≅
      G.obj (DualitySignature.FreeRigid.of c)) (X : RigidObject S.Obj) :
    (evaluatedPivotalIso F (⟨X⟩ : S.FreeRigid)).hom ≫
        (DualitySignature.FreeRigid.wordIso F G e X.rightDual.rightDual).hom =
      (DualitySignature.FreeRigid.wordIso F G e X).hom ≫
        (evaluatedPivotalIso G (⟨X⟩ : S.FreeRigid)).hom := by
  rw [evaluatedPivotalIso_hom, evaluatedPivotalIso_hom,
    DualitySignature.FreeRigid.wordIso_bidual_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using congrArg
    (· ≫ (G.mapDoubleRightDualIso (⟨X⟩ : S.FreeRigid)).inv)
    (pivotalIsoApp_hom_naturality (DualitySignature.FreeRigid.wordIso F G e X).hom).symm

end

end TauCeti.DualitySignature.FreeRigid
