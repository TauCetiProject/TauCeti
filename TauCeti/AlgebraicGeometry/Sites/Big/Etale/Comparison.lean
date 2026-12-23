/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.GmGrp
public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup

/-!
# The multiplicative group on the big and small étale sites

On both sites the sections over an étale scheme are the units of its global sections.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- Restricting the big étale group sheaf to étale objects gives the underlying
group sheaf of the small étale multiplicative group. Both have the same presheaf. -/
def restrictSmallEtaleGmGrpIso :
    ((Etale.forget X).sheafPushforwardContinuous GrpCat.{u}
      (smallEtaleTopology X) (etaleTopology.over X)).obj
        (GmGrp X etaleTopology
          (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)) ≅
    (abelianSheafToGrpSheaf (smallEtaleTopology X)).obj (GmEtale X) :=
  ((abelianSheafToGrpSheafPushforwardIso (smallEtaleTopology X) (etaleTopology.over X)
    (Etale.forget X)).app ⟨(Gm X).obj, isSheaf_Gm_of_le X
      (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)⟩).symm

@[simp]
lemma restrictSmallEtaleGmGrpIso_hom_hom_app (U : X.Etaleᵒᵖ) :
    (restrictSmallEtaleGmGrpIso X).hom.hom.app U = 𝟙 _ := by
  ext x
  exact abelianSheafToGrpSheafPushforwardIso_inv_app_hom_app (smallEtaleTopology X)
    (etaleTopology.over X) (Etale.forget X) _ U _

@[simp]
lemma restrictSmallEtaleGmGrpIso_inv_hom_app (U : X.Etaleᵒᵖ) :
    (restrictSmallEtaleGmGrpIso X).inv.hom.app U = 𝟙 _ := by
  ext x
  exact abelianSheafToGrpSheafPushforwardIso_hom_app_hom_app (smallEtaleTopology X)
    (etaleTopology.over X) (Etale.forget X) _ U _

end AlgebraicGeometry.Scheme
