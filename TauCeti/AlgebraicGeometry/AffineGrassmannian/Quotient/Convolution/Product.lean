/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Convolution
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Product

/-!
# Convolution for a product of affine groups

Two successive modifications for a product group are equivalent to two successive
modifications for each factor, compatibly with forgetting the second modification
and with composing the modifications. This is an isomorphism of fpqc sheaves, so it
also applies to sections without global loop representatives.

We use `TauCeti.HopfAlgebra.convolutionGrassmannianIso` to record the intermediate
and final positions, split each position by `loopGrassmannianTensorProductIsLimit`,
then regroup by factor. The projection formulas identify the result with the maps
induced by the two group projections.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TauCeti.HopfAlgebra
open scoped TensorProduct

namespace CommHopfAlgCat

universe u v

noncomputable section

variable {k : Type u} [CommRing k] (H₁ H₂ : CommHopfAlgCat.{v} k)

-- Use the cartesian braiding for the middle interchange and its projection laws.
attribute [local instance 2000] BraidedCategory.ofCartesianMonoidalCategory

/-- The convolution Grassmannian of a product splits factorwise. -/
def convolutionGrassmannianTensorProductIso :
    convolutionGrassmannian k (H₁ ⊗[k] H₂) ≅
      convolutionGrassmannian k H₁ ⊗ convolutionGrassmannian k H₂ :=
  let e := (loopGrassmannianTensorProductIsLimit H₁ H₂).conePointUniqueUpToIso
    (tensorProductIsBinaryProduct _ _)
  convolutionGrassmannianIso k (H₁ ⊗[k] H₂) ≪≫ (e ⊗ᵢ e) ≪≫
    ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ ≪≫
    ((convolutionGrassmannianIso k H₁).symm ⊗ᵢ (convolutionGrassmannianIso k H₂).symm)

/-- Projection to the first convolution pair is induced by the first group projection. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianTensorProductIso_hom_fst :
    (convolutionGrassmannianTensorProductIso H₁ H₂).hom ≫ fst _ _ =
      Hom.convolutionGrassmannianMap (includeLeft H₁ H₂) := by
  apply (cancel_mono (convolutionGrassmannianIso k H₁).hom).mp
  rw [Hom.convolutionGrassmannianMap_iso_hom]
  simp only [convolutionGrassmannianTensorProductIso, Iso.trans_hom, tensorIso_hom,
    Iso.symm_hom, Category.assoc]
  erw [tensorHom_fst_assoc, Iso.inv_hom_id, Category.comp_id, tensorμ_fst,
    tensorHom_comp_tensorHom,
    (loopGrassmannianTensorProductIsLimit H₁ H₂).conePointUniqueUpToIso_hom_comp
      (tensorProductIsBinaryProduct _ _) ⟨WalkingPair.left⟩]
  rfl

/-- Projection to the second convolution pair is induced by the second group projection. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianTensorProductIso_hom_snd :
    (convolutionGrassmannianTensorProductIso H₁ H₂).hom ≫ snd _ _ =
      Hom.convolutionGrassmannianMap (includeRight H₁ H₂) := by
  apply (cancel_mono (convolutionGrassmannianIso k H₂).hom).mp
  rw [Hom.convolutionGrassmannianMap_iso_hom]
  simp only [convolutionGrassmannianTensorProductIso, Iso.trans_hom, tensorIso_hom,
    Iso.symm_hom, Category.assoc]
  erw [tensorHom_snd_assoc, Iso.inv_hom_id, Category.comp_id, tensorμ_snd,
    tensorHom_comp_tensorHom,
    (loopGrassmannianTensorProductIsLimit H₁ H₂).conePointUniqueUpToIso_hom_comp
      (tensorProductIsBinaryProduct _ _) ⟨WalkingPair.right⟩]
  rfl

/-- Recombining a pair and projecting to the first group recovers the first entry. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianTensorProductIso_inv_includeLeft :
    (convolutionGrassmannianTensorProductIso H₁ H₂).inv ≫
      Hom.convolutionGrassmannianMap (includeLeft H₁ H₂) = fst _ _ := by
  rw [Iso.inv_comp_eq, convolutionGrassmannianTensorProductIso_hom_fst]

/-- Recombining a pair and projecting to the second group recovers the second entry. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianTensorProductIso_inv_includeRight :
    (convolutionGrassmannianTensorProductIso H₁ H₂).inv ≫
      Hom.convolutionGrassmannianMap (includeRight H₁ H₂) = snd _ _ := by
  rw [Iso.inv_comp_eq, convolutionGrassmannianTensorProductIso_hom_snd]

end

end CommHopfAlgCat
