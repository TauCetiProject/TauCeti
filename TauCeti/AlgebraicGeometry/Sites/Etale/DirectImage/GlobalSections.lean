/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.GlobalSections

/-!
# Global sections of an étale direct image

Evaluation at a terminal étale object identifies global sections after pushforward
with global sections on the source, compatibly with restriction.
-/

public noncomputable section

open CategoryTheory Functor Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (A : Type*) [Category* A]
  [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]

/-- Global sections of an étale direct image are global sections on the source.
Both functors evaluate at the base change of the terminal étale object of the target. -/
def smallEtalePushforwardCompΓIso :
    f.smallEtalePushforward A ⋙ Sheaf.Γ (smallEtaleTopology Y) A ≅
      Sheaf.Γ (smallEtaleTopology X) A :=
  isoWhiskerLeft _ (Sheaf.ΓNatIsoSheafSections _ A (Etale.mkIdTerminal Y)) ≪≫
    f.smallEtalePushforwardCompSectionsIso A (Etale.mk (𝟙 Y)) ≪≫
    (Sheaf.ΓNatIsoSheafSections _ A
      (IsTerminal.isTerminalObj f.smallEtaleBaseChange _ (Etale.mkIdTerminal Y))).symm

/-- The direct-image identification respects restriction to the terminal object. -/
@[reassoc (attr := simp)]
lemma smallEtalePushforwardCompΓIso_hom_app_ΓRes (F : Sheaf (smallEtaleTopology X) A) :
    (f.smallEtalePushforwardCompΓIso A).hom.app F ≫
      F.ΓRes (Opposite.op (f.smallEtaleBaseChange.obj (Etale.mk (𝟙 Y)))) =
    ((f.smallEtalePushforward A).obj F).ΓRes (Opposite.op (Etale.mk (𝟙 Y))) := by
  rw [← Sheaf.ΓNatIsoSheafSections_hom_app_eq_ΓRes _ _
    (IsTerminal.isTerminalObj f.smallEtaleBaseChange _ (Etale.mkIdTerminal Y))]
  simp only [smallEtalePushforwardCompΓIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, whiskerLeft_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Sheaf.ΓNatIsoSheafSections_hom_app_eq_ΓRes, smallEtalePushforwardCompSectionsIso_hom_app]
  exact Category.comp_id (((f.smallEtalePushforward A).obj F).ΓRes (Opposite.op (Etale.mk (𝟙 Y))))

end AlgebraicGeometry.Scheme.Hom
