/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-!
# Maps from sheafified Kan extensions

The Kan and sheafification universal properties identify maps out of a
sheafified left Kan extension with maps to the corresponding direct image.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [F.IsContinuous J K] [HasWeakSheafify K A]
variable (P : Sheaf J A) (G : Dᵒᵖ ⥤ A) (η : P.obj ⟶ F.op ⋙ G)
variable [G.IsLeftKanExtension η]

/-- The combined universal property of left Kan extension and sheafification. -/
def sheafifiedLeftKanExtensionHomEquiv (Q : Sheaf K A) :
    ((presheafToSheaf K A).obj G ⟶ Q) ≃ (P ⟶ (F.sheafPushforwardContinuous A J K).obj Q) :=
  ((sheafificationAdjunction K A).homEquiv G Q).trans <|
    (G.homEquivOfIsLeftKanExtension η Q.obj).trans
      ⟨fun f ↦ ⟨f⟩, fun f ↦ f.hom, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- On the underlying presheaves the equivalence restricts along the two units. -/
theorem sheafifiedLeftKanExtensionHomEquiv_apply_hom {Q : Sheaf K A}
    (f : (presheafToSheaf K A).obj G ⟶ Q) :
    (F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q f).hom =
      η ≫ whiskerLeft F.op (toSheafify K G ≫ f.hom) := by
  unfold sheafifiedLeftKanExtensionHomEquiv
  rfl

/-- The combined universal property is natural in the receiving sheaf. -/
@[reassoc]
theorem sheafifiedLeftKanExtensionHomEquiv_naturality {Q Q' : Sheaf K A}
    (f : (presheafToSheaf K A).obj G ⟶ Q) (g : Q ⟶ Q') :
    F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q' (f ≫ g) =
      F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q f ≫
        (F.sheafPushforwardContinuous A J K).map g := by
  ext : 1
  change (F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q' (f ≫ g)).hom =
    (F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q f).hom ≫
      ((F.sheafPushforwardContinuous A J K).map g).hom
  rw [sheafifiedLeftKanExtensionHomEquiv_apply_hom, sheafifiedLeftKanExtensionHomEquiv_apply_hom]
  apply NatTrans.ext
  funext X
  -- Evaluate the two composites of presheaf maps at the same source object.
  change η.app X ≫ ((toSheafify K G).app (F.op.obj X) ≫
      (f.hom.app (F.op.obj X) ≫ g.hom.app (F.op.obj X))) =
    (η.app X ≫ (toSheafify K G).app (F.op.obj X) ≫ f.hom.app (F.op.obj X)) ≫
      ((F.sheafPushforwardContinuous A J K).map g).hom.app X
  have hg := Functor.sheafPushforwardContinuous_map_hom_app F A J K g X
  let e := η.app X ≫ (toSheafify K G).app (F.op.obj X) ≫ f.hom.app (F.op.obj X)
  calc
    _ = e ≫ g.hom.app (F.op.obj X) := by simp only [e, Category.assoc]
    _ = _ := congrArg (e ≫ ·) hg.symm

end CategoryTheory.Functor
