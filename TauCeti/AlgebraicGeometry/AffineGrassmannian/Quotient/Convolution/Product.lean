/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Convolution.Basic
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

private lemma tensorSquare_lift_tensorμ {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    (lift f g ⊗ₘ lift f g) ≫ tensorμ Y Z Y Z = lift (f ⊗ₘ f) (g ⊗ₘ g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorμ_fst, tensorHom_comp_tensorHom, lift_fst, lift_fst]
  · rw [Category.assoc, tensorμ_snd, tensorHom_comp_tensorHom, lift_snd, lift_snd]

private lemma convolutionGrassmannianTensorProductIso_hom :
    (convolutionGrassmannianTensorProductIso H₁ H₂).hom =
      lift (Hom.convolutionGrassmannianMap (includeLeft H₁ H₂))
        (Hom.convolutionGrassmannianMap (includeRight H₁ H₂)) := by
  let f := Hom.loopGrassmannianMap (includeLeft H₁ H₂)
  let g := Hom.loopGrassmannianMap (includeRight H₁ H₂)
  change (convolutionGrassmannianIso k (H₁ ⊗[k] H₂)).hom ≫
    ((lift f g ⊗ₘ lift f g) ≫ tensorμ _ _ _ _) ≫
      ((convolutionGrassmannianIso k H₁).inv ⊗ₘ (convolutionGrassmannianIso k H₂).inv) = _
  erw [tensorSquare_lift_tensorμ f g, lift_map, comp_lift]
  congr 1 <;> rw [← Category.assoc, Iso.comp_inv_eq, Hom.convolutionGrassmannianMap_iso_hom] <;> rfl

/-- Projection to the first convolution pair is induced by the first group projection. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianTensorProductIso_hom_fst :
    (convolutionGrassmannianTensorProductIso H₁ H₂).hom ≫ fst _ _ =
      Hom.convolutionGrassmannianMap (includeLeft H₁ H₂) := by
  rw [convolutionGrassmannianTensorProductIso_hom, lift_fst]

/-- Projection to the second convolution pair is induced by the second group projection. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianTensorProductIso_hom_snd :
    (convolutionGrassmannianTensorProductIso H₁ H₂).hom ≫ snd _ _ =
      Hom.convolutionGrassmannianMap (includeRight H₁ H₂) := by
  rw [convolutionGrassmannianTensorProductIso_hom, lift_snd]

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
