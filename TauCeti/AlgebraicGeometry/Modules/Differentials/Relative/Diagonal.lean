/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Conormal

/-!
# The conormal sheaf of a diagonal

For a quasi-compact diagonal, take the second projection as structure map.
The conormal class of the first pullback of a function minus the second maps to its
relative differential. Exchanging the projections negates the comparison.

Compare the Stacks Project, [Tag 08S2](https://stacks.math.columbia.edu/tag/08S2),
for the scheme statement. We use the section and base change argument of the first proof of
[Tag 00RW](https://stacks.math.columbia.edu/tag/00RW) with the projections exchanged.
Taking the second projection as structure map makes `1 ⊗ a` constant, so our inverse sends
`da` to the class of `a ⊗ 1 − 1 ⊗ a`, the negative of the Stacks convention.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {X Y P : Scheme.{u}} {p : X ⟶ Y} {g f : P ⟶ X} {δ : X ⟶ P}
  [QuasiCompact δ] (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X)

/-- The conormal of a quasi-compact diagonal is the sheaf of relative differentials.
The second projection is the structure morphism. -/
def diagonalConormalIso (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X) :
    (pullback δ).obj δ.ker.sheaf ≅ p.relativeDifferentials :=
  have := δ.isIso_conormalMap_of_comp_eq_id hf
  asIso (δ.conormalMap f le_rfl) ≪≫ (pullback δ).mapIso H.relativeDifferentialsBaseChangeIso.symm ≪≫
    (pullbackCompIsoId hg).app _

/-- Transporting the diagonal comparison back to the second projection gives the conormal
map of the diagonal as a section of that projection. -/
@[reassoc]
lemma diagonalConormalIso_hom_comp :
    (H.diagonalConormalIso hf hg).hom ≫ (pullbackCompIsoId hg).inv.app p.relativeDifferentials ≫
      (pullback δ).map H.toCommSq.relativeDifferentialsPullbackHom = δ.conormalMap f le_rfl := by
  have := δ.isIso_conormalMap_of_comp_eq_id hf
  simp only [diagonalConormalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom, Iso.app_hom, Category.assoc]
  rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp, ← H.relativeDifferentialsBaseChangeIso_hom]
  rw [Iso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- The conormal class of the first pullback minus the second maps to the differential. -/
@[simp]
lemma diagonalConormalIso_hom_app_sub {U : X.Opens} {V : P.Opens}
    (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : V ≤ f ⁻¹ᵁ U) (hδ : U ≤ δ ⁻¹ᵁ V) (a : Γ(X, U)) :
    (H.diagonalConormalIso hf hg).hom.app U (δ.pullbackSectionsLE δ.ker.sheaf V U hδ
      (δ.ker.sectionMk _ (δ.sub_mem_ker_sections_of_comp_eq (hg.trans hf.symm) h₁ h₂ a))) =
      p.universalDerivation.d a := by
  have hu := (preimage_preimage_of_comp_eq_id g hg U).ge
  have := δ.isIso_conormalMap_of_comp_eq_id hf
  simp only [diagonalConormalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.conormalMap_app_pullbackSectionsLE, Scheme.IdealSheafData.sheafι_app_sectionMk,
    map_sub, f.universalDerivation.d_hom_appLE, sub_zero]
  refine (congrArg (((pullbackCompIsoId hg).app p.relativeDifferentials).hom.app U)
    (δ.pullbackSectionsLE_naturality f.relativeDifferentials V U hδ
      H.relativeDifferentialsBaseChangeIso.inv _)).trans ?_
  rw [H.relativeDifferentialsBaseChangeIso_inv_app_d_appLE,
    g.pullbackSectionsLE_apply p.relativeDifferentials U V h₁ (p.universalDerivation.d a)]
  refine (congrArg (((pullbackCompIsoId hg).app p.relativeDifferentials).hom.app U)
    (δ.pullbackSectionsLE_map _ _ _ hu (homOfLE h₁) hδ _)).trans ?_
  exact pullbackCompIsoId_hom_app_pullbackSectionsLE hg _ U _

/-- A differential corresponds to the first pullback minus the second. -/
lemma diagonalConormalIso_inv_app_d {U : X.Opens} {V : P.Opens}
    (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : V ≤ f ⁻¹ᵁ U) (hδ : U ≤ δ ⁻¹ᵁ V) (a : Γ(X, U)) :
    (H.diagonalConormalIso hf hg).inv.app U (p.universalDerivation.d a) =
      δ.pullbackSectionsLE δ.ker.sheaf V U hδ (δ.ker.sectionMk _
        (δ.sub_mem_ker_sections_of_comp_eq (hg.trans hf.symm) h₁ h₂ a)) := by
  refine (congrArg ((H.diagonalConormalIso hf hg).inv.app U)
    (H.diagonalConormalIso_hom_app_sub hf hg h₁ h₂ hδ a).symm).trans ?_
  exact Iso.modules_hom_inv_id_app_apply _ _ _

/-- On the intersection of the preimages of an open, the two projections
give a canonical representative for the class of a differential. -/
@[simp]
lemma diagonalConormalIso_inv_app_d_inf (U : X.Opens) (a : Γ(X, U)) :
    (H.diagonalConormalIso hf hg).inv.app U (p.universalDerivation.d a) =
      δ.pullbackSectionsLE δ.ker.sheaf (g ⁻¹ᵁ U ⊓ f ⁻¹ᵁ U) U (by
        rw [Scheme.Hom.preimage_inf, preimage_preimage_of_comp_eq_id g hg,
          preimage_preimage_of_comp_eq_id f hf, inf_idem])
        (δ.ker.sectionMk _ (δ.sub_mem_ker_sections_of_comp_eq
          (hg.trans hf.symm) inf_le_left inf_le_right a)) :=
  H.diagonalConormalIso_inv_app_d hf hg _ _ _ a

/-- Interchanging the two projection maps reverses the sign of the conormal comparison. -/
lemma diagonalConormalIso_hom_flip :
    (H.flip.diagonalConormalIso hg hf).hom = -(H.diagonalConormalIso hf hg).hom := by
  rw [← Preadditive.neg_iso_hom, ← Iso.inv_eq_inv, Preadditive.neg_iso_inv]
  apply p.relativeDifferentials_hom_ext
  intro U a
  let V := g ⁻¹ᵁ U.unop ⊓ f ⁻¹ᵁ U.unop
  have hδ : U.unop ≤ δ ⁻¹ᵁ V := by
    unfold V
    rw [Scheme.Hom.preimage_inf, preimage_preimage_of_comp_eq_id g hg,
      preimage_preimage_of_comp_eq_id f hf, inf_idem]
  have h₁ : V ≤ g ⁻¹ᵁ U.unop := inf_le_left
  have h₂ : V ≤ f ⁻¹ᵁ U.unop := inf_le_right
  -- Both differences live on V. Negation of a module map acts pointwise on sections.
  refine (H.flip.diagonalConormalIso_inv_app_d hg hf h₂ h₁ hδ a).trans
    (Eq.trans ?_ (congrArg Neg.neg (H.diagonalConormalIso_inv_app_d_inf hf hg U.unop a)).symm)
  refine Eq.trans (congrArg (δ.pullbackSectionsLE δ.ker.sheaf V U.unop hδ) ?_)
    (map_neg (δ.pullbackSectionsLE δ.ker.sheaf V U.unop hδ) _)
  apply δ.ker.sheafι_app_injective
  rw [map_neg, Scheme.IdealSheafData.sheafι_app_sectionMk,
    Scheme.IdealSheafData.sheafι_app_sectionMk]
  exact (neg_sub ..).symm

end CategoryTheory.IsPullback
