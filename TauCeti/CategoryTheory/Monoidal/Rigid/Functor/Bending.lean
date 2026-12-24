/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Bending morphisms along an exact pairing

An exact pairing `ExactPairing Y Y'` bends morphisms `Y' ⊗ X ⟶ Z` into morphisms `X ⟶ Y ⊗ Z`
(`CategoryTheory.tensorLeftHomEquiv`).

A strong monoidal functor `F` commutes with this bending, once its values are bent by the image
pairing (`CategoryTheory.Functor.map_tensorLeftHomEquiv`). So `F` is injective, or surjective, on
the morphisms `Y' ⊗ X ⟶ Z` exactly when it is on the morphisms `X ⟶ Y ⊗ Z`. For `X = 𝟙_ C` these
are the morphisms `Y' ⟶ Z` and the morphisms `𝟙_ C ⟶ Y ⊗ Z`.

If every object `Y'` of `C` has an exact pairing `ExactPairing Y Y'` with some object `Y`, this
reduces full faithfulness of `F` to the morphisms out of the unit. For the tensor powers of a
self-dual object `X`, bending identifies the morphisms `X^⊗n ⟶ X^⊗m` with the morphisms `𝟙_ C ⟶
X^⊗(n + m)`. If `n + m = 2 * c` these correspond to the endomorphisms of `X^⊗c`. If `n + m` is odd,
bending does not relate them to endomorphisms, and they need a separate argument, as in
`TauCeti.TLCat.full_iff`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- A strong monoidal functor carries the bending of `f : Y' ⊗ X ⟶ Z` along an exact pairing to
the bending of its image along the image pairing. -/
theorem map_tensorLeftHomEquiv {X Y Y' Z : C} [ExactPairing Y Y'] (f : Y' ⊗ X ⟶ Z) :
    F.map (tensorLeftHomEquiv X Y Y' Z f) =
      (letI := F.mapExactPairing Y Y'
       tensorLeftHomEquiv (F.obj X) (F.obj Y) (F.obj Y') (F.obj Z) (μ F Y' X ≫ F.map f)) ≫
        μ F Y Z := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, Functor.map_comp, map_leftUnitor_inv,
    map_whiskerRight, map_associator, map_whiskerLeft, mapExactPairing_coevaluation,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_δ_assoc]

/-- On morphisms `Y' ⊗ X ⟶ Z`, a strong monoidal functor is its map on morphisms `X ⟶ Y ⊗ Z`,
composed with bijections on both sides. -/
private theorem exists_equiv_map_comp_tensorLeftHomEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    ∃ e : (F.obj (Y' ⊗ X) ⟶ F.obj Z) ≃ (F.obj X ⟶ F.obj (Y ⊗ Z)),
      (F.map : (X ⟶ Y ⊗ Z) → _) ∘ tensorLeftHomEquiv X Y Y' Z = e ∘ F.map := by
  let _ := F.mapExactPairing Y Y'
  refine ⟨((μIso F Y' X).homFromEquiv.symm.trans
    (tensorLeftHomEquiv (F.obj X) (F.obj Y) (F.obj Y') (F.obj Z))).trans
      (μIso F Y Z).homToEquiv, ?_⟩
  ext f
  simpa using F.map_tensorLeftHomEquiv f

/-- A strong monoidal functor is injective on `Y' ⊗ X ⟶ Z` if and only if it is injective on
`X ⟶ Y ⊗ Z`, for an exact pairing of `Y` and `Y'`. -/
theorem map_injective_tensorLeft_iff (X Y Y' Z : C) [ExactPairing Y Y'] :
    Function.Injective (F.map : (Y' ⊗ X ⟶ Z) → _) ↔
      Function.Injective (F.map : (X ⟶ Y ⊗ Z) → _) := by
  obtain ⟨e, he⟩ := F.exists_equiv_map_comp_tensorLeftHomEquiv X Y Y' Z
  rw [← Equiv.comp_injective _ e, ← he, Equiv.injective_comp]

/-- A strong monoidal functor is surjective on `Y' ⊗ X ⟶ Z` if and only if it is surjective on
`X ⟶ Y ⊗ Z`, for an exact pairing of `Y` and `Y'`. -/
theorem map_surjective_tensorLeft_iff (X Y Y' Z : C) [ExactPairing Y Y'] :
    Function.Surjective (F.map : (Y' ⊗ X ⟶ Z) → _) ↔
      Function.Surjective (F.map : (X ⟶ Y ⊗ Z) → _) := by
  obtain ⟨e, he⟩ := F.exists_equiv_map_comp_tensorLeftHomEquiv X Y Y' Z
  rw [← Equiv.comp_surjective _ e, ← he, Equiv.surjective_comp]

/-- On morphisms `Y' ⟶ Z`, a strong monoidal functor is its map on morphisms `𝟙_ C ⟶ Y ⊗ Z`,
composed with bijections on both sides. -/
private theorem exists_equiv_map_comp_equiv_tensorUnit (Y Y' Z : C) [ExactPairing Y Y'] :
    ∃ (u : (Y' ⟶ Z) ≃ (𝟙_ C ⟶ Y ⊗ Z)) (e : (F.obj Y' ⟶ F.obj Z) ≃ (F.obj (𝟙_ C) ⟶ F.obj (Y ⊗ Z))),
      (F.map : (𝟙_ C ⟶ Y ⊗ Z) → _) ∘ u = e ∘ F.map := by
  obtain ⟨e, he⟩ := F.exists_equiv_map_comp_tensorLeftHomEquiv (𝟙_ C) Y Y' Z
  refine ⟨(ρ_ Y').symm.homFromEquiv.trans (tensorLeftHomEquiv (𝟙_ C) Y Y' Z),
    (F.mapIso (ρ_ Y').symm).homFromEquiv.trans e, ?_⟩
  ext f
  simpa using congrFun he ((ρ_ Y').hom ≫ f)

/-- A strong monoidal functor is injective on `Y' ⟶ Z` if and only if it is injective on
`𝟙_ C ⟶ Y ⊗ Z`, for an exact pairing of `Y` and `Y'`. -/
theorem map_injective_iff_tensorUnit (Y Y' Z : C) [ExactPairing Y Y'] :
    Function.Injective (F.map : (Y' ⟶ Z) → _) ↔
      Function.Injective (F.map : (𝟙_ C ⟶ Y ⊗ Z) → _) := by
  obtain ⟨u, e, he⟩ := F.exists_equiv_map_comp_equiv_tensorUnit Y Y' Z
  rw [← Equiv.comp_injective _ e, ← he, Equiv.injective_comp]

/-- A strong monoidal functor is surjective on `Y' ⟶ Z` if and only if it is surjective on
`𝟙_ C ⟶ Y ⊗ Z`, for an exact pairing of `Y` and `Y'`. -/
theorem map_surjective_iff_tensorUnit (Y Y' Z : C) [ExactPairing Y Y'] :
    Function.Surjective (F.map : (Y' ⟶ Z) → _) ↔
      Function.Surjective (F.map : (𝟙_ C ⟶ Y ⊗ Z) → _) := by
  obtain ⟨u, e, he⟩ := F.exists_equiv_map_comp_equiv_tensorUnit Y Y' Z
  rw [← Equiv.comp_surjective _ e, ← he, Equiv.surjective_comp]

end Functor

end CategoryTheory
