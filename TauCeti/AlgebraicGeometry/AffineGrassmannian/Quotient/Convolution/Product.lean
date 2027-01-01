/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Convolution.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Product
import TauCeti.CategoryTheory.Monoidal.Cartesian.Basic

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

private lemma convolutionGrassmannianTensorProductIso_hom :
    (convolutionGrassmannianTensorProductIso H₁ H₂).hom =
      lift (Hom.convolutionGrassmannianMap (includeLeft H₁ H₂))
        (Hom.convolutionGrassmannianMap (includeRight H₁ H₂)) := by
  let f := Hom.loopGrassmannianMap (includeLeft H₁ H₂)
  let g := Hom.loopGrassmannianMap (includeRight H₁ H₂)
  let l := loopGrassmannianTensorProductIsLimit H₁ H₂
  let e := l.conePointUniqueUpToIso (tensorProductIsBinaryProduct _ _)
  have he : e.hom = lift f g := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact l.conePointUniqueUpToIso_hom_comp (tensorProductIsBinaryProduct _ _) ⟨WalkingPair.left⟩
    · rw [lift_snd]
      exact l.conePointUniqueUpToIso_hom_comp (tensorProductIsBinaryProduct _ _) ⟨WalkingPair.right⟩
  dsimp only [convolutionGrassmannianTensorProductIso, Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
  rw [he]
  have h := (tensorHom_lift_tensorμ_assoc f g f g
    ((convolutionGrassmannianIso k H₁).inv ⊗ₘ (convolutionGrassmannianIso k H₂).inv)).trans
      (lift_map _ _ _ _)
  -- The product comparison uses the raw tensor product. The two inclusions use
  -- the underlying algebra of the bundled tensor product. Since rw cannot match
  -- these sources, precompose explicitly and use rfl for this coercion in each factor.
  refine (congrArg ((convolutionGrassmannianIso k (H₁ ⊗[k] H₂)).hom ≫ ·) h).trans ?_
  rw [comp_lift]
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
