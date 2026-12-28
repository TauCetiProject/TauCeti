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
transformation between lax monoidal functors from `Mat_ C` to a monoidal preadditive category `D`,
the first of them additive, is monoidal if its restriction to `C` is monoidal. Here `D` is monoidal
preadditive if its tensor product is additive in both variables. This is the analogue of
`CategoryTheory.NatTrans.isMonoidal_whiskerLeft_toKaroubi_iff` for the idempotent completion.

## Main result

* `CategoryTheory.NatTrans.isMonoidal_whiskerLeft_embedding_iff`: the criterion.
-/

public section

namespace CategoryTheory

open Mat_ MonoidalCategory Limits Functor.LaxMonoidal

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Let `F` and `G` be lax monoidal functors from `Mat_ C` to a monoidal preadditive category `D`,
that is, one whose tensor product is additive in both variables, and let `F` be additive. A natural
transformation from `F` to `G` is monoidal exactly when its restriction to `C` is monoidal. -/
@[simp]
theorem NatTrans.isMonoidal_whiskerLeft_embedding_iff {F G : Mat_ C ⥤ D} [F.LaxMonoidal]
    [G.LaxMonoidal] [F.Additive] (τ : F ⟶ G) :
    NatTrans.IsMonoidal (Functor.whiskerLeft (embedding C) τ) ↔ NatTrans.IsMonoidal τ := by
  refine ⟨fun _ ↦ ⟨?_, fun M N ↦ map_tensor_map_hom_ext F fun i j ↦ ?_⟩, fun _ ↦ inferInstance⟩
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

end CategoryTheory
