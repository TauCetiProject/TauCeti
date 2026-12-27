/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic

/-!
# Monoidal transformations on the matrix category

Every object of the matrix category `Mat_ C` is a finite direct sum of objects of `C`. So a natural
transformation between lax monoidal functors on `Mat_ C`, the first of them additive, is monoidal if
its restriction to `C` is monoidal. This is the analogue of
`CategoryTheory.Idempotents.isMonoidal_whiskerLeft_toKaroubi_iff` for the idempotent completion.

## Main result

* `CategoryTheory.Mat_.isMonoidal_whiskerLeft_embedding_iff`: the criterion.
-/

public section

namespace CategoryTheory.Mat_

open MonoidalCategory Limits Functor.LaxMonoidal

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]

/-- The identity of `F.obj M` is a sum of morphisms through the images of the terms of `M`. -/
private theorem sum_map_comp_map (F : Mat_ C ⥤ D) [F.Additive] (M : Mat_ C) :
    ∑ i, F.map (M.isoBiproductEmbedding.hom ≫ biproduct.π _ i) ≫
      F.map (biproduct.ι (fun i ↦ (embedding C).obj (M.X i)) i ≫ M.isoBiproductEmbedding.inv) =
        𝟙 (F.obj M) := by
  have h : ∑ i, (M.isoBiproductEmbedding.hom ≫ biproduct.π _ i) ≫
      biproduct.ι (fun i ↦ (embedding C).obj (M.X i)) i ≫ M.isoBiproductEmbedding.inv = 𝟙 M := by
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total, Category.comp_id,
      Iso.hom_inv_id]
  simp only [← F.map_comp, ← F.map_sum, h, F.map_id]

variable [MonoidalCategory D] [MonoidalPreadditive D]

/-- Morphisms from `F.obj M ⊗ F.obj N` are determined by their restrictions to the terms. -/
private theorem tensor_hom_ext (F : Mat_ C ⥤ D) [F.Additive] {M N : Mat_ C} {Z : D}
    {f g : F.obj M ⊗ F.obj N ⟶ Z}
    (h : ∀ i j, (F.map (biproduct.ι (fun i ↦ (embedding C).obj (M.X i)) i ≫
        M.isoBiproductEmbedding.inv) ⊗ₘ F.map (biproduct.ι (fun j ↦ (embedding C).obj (N.X j)) j ≫
          N.isoBiproductEmbedding.inv)) ≫ f =
      (F.map (biproduct.ι (fun i ↦ (embedding C).obj (M.X i)) i ≫
        M.isoBiproductEmbedding.inv) ⊗ₘ F.map (biproduct.ι (fun j ↦ (embedding C).obj (N.X j)) j ≫
          N.isoBiproductEmbedding.inv)) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_tensorHom_id, ← sum_map_comp_map F M,
    ← sum_map_comp_map F N]
  simp only [sum_tensor, tensor_sum, Preadditive.sum_comp, ← tensorHom_comp_tensorHom,
    Category.assoc, h]

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- A natural transformation between lax monoidal functors on `Mat_ C`, the first of them additive,
is monoidal exactly when its restriction to `C` is monoidal. -/
@[simp]
theorem isMonoidal_whiskerLeft_embedding_iff {F G : Mat_ C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    [F.Additive] (τ : F ⟶ G) :
    NatTrans.IsMonoidal (Functor.whiskerLeft (embedding C) τ) ↔ NatTrans.IsMonoidal τ := by
  refine ⟨fun _ ↦ ⟨?_, fun M N ↦ tensor_hom_ext F fun i j ↦ ?_⟩, fun _ ↦ inferInstance⟩
  · have h := NatTrans.IsMonoidal.unit (τ := Functor.whiskerLeft (embedding C) τ)
    simp only [Functor.LaxMonoidal.comp_ε, Functor.whiskerLeft_app, Category.assoc] at h
    rw [τ.naturality, ← Category.assoc] at h
    exact (cancel_mono _).mp h
  · have h' := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerLeft (embedding C) τ) (M.X i) (N.X j)
    simp only [Functor.LaxMonoidal.comp_μ, Functor.whiskerLeft_app, Category.assoc] at h'
    rw [τ.naturality, ← Category.assoc, ← Category.assoc] at h'
    have h : μ F ((embedding C).obj (M.X i)) ((embedding C).obj (N.X j)) ≫ τ.app _ =
        (τ.app _ ⊗ₘ τ.app _) ≫ μ G _ _ := (cancel_mono _).mp h'
    set a := biproduct.ι (fun i ↦ (embedding C).obj (M.X i)) i ≫ M.isoBiproductEmbedding.inv
    set b := biproduct.ι (fun j ↦ (embedding C).obj (N.X j)) j ≫ N.isoBiproductEmbedding.inv
    calc
      _ = (μ F ((embedding C).obj (M.X i)) ((embedding C).obj (N.X j)) ≫ τ.app _) ≫
          G.map (a ⊗ₘ b) := by
        simp only [μ_natural_assoc, τ.naturality, Category.assoc]
      _ = ((τ.app _ ⊗ₘ τ.app _) ≫ μ G _ _) ≫ G.map (a ⊗ₘ b) := by rw [h]
      _ = _ := by
        simp only [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, τ.naturality]

end CategoryTheory.Mat_
