/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rotation

/-!
# Bending morphisms along an exact pairing

An exact pairing `ExactPairing Y Y'` bends morphisms `Y' ⊗ X ⟶ Z` into morphisms `X ⟶ Y ⊗ Z`
(`CategoryTheory.tensorLeftHomEquiv`).

A strong monoidal functor `F` commutes with this bending, once its values are bent by the image
pairing (`CategoryTheory.Functor.map_tensorLeftHomEquiv`). So `F` is injective, or surjective, on
the morphisms `Y' ⊗ X ⟶ Z` exactly when it is on the morphisms `X ⟶ Y ⊗ Z`. For `X = 𝟙_ C` these
are the morphisms `Y' ⟶ Z` and the morphisms `𝟙_ C ⟶ Y ⊗ Z`.

In the same way `F` commutes with the rotations of morphisms with three legs and with their inverses
(`CategoryTheory.Functor.map_rotate`, `CategoryTheory.Functor.map_unrotateEquiv`,
`CategoryTheory.Functor.map_corotate` and `CategoryTheory.Functor.map_uncorotateEquiv`).

The values of `F` can also be bent by any other pairing `ExactPairing W W'` with `W' ≅ F.obj Y'`.
Whether a functor on `D` sends the bent morphism to an isomorphism does not depend on this choice
(`CategoryTheory.Functor.isIso_map_map_tensorLeftAdjunction_homEquiv_iff`).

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

/-- A strong monoidal functor carries the inverse rotation of `g : Y ⊗ Z' ⟶ X'` to the inverse
rotation of its image, for the image pairings. -/
theorem map_unrotateEquiv {X X' Y Z Z' : C} (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (g : Y ⊗ Z' ⟶ X') :
    F.map (ExactPairing.unrotateEquiv pX pZ g) =
      δ F X Y ≫ ExactPairing.unrotateEquiv (F.mapExactPairing X' X) (F.mapExactPairing Z' Z)
        (μ F Y Z' ≫ F.map g) := by
  let := F.mapExactPairing Z' Z
  rw [← cancel_epi (μ F X Y), μ_δ_assoc]
  refine ExactPairing.rightHom_ext (X := F.obj Z') ?_
  rw [ExactPairing.unrotateEquiv_whiskerRight_evaluation, mapExactPairing_evaluation,
    mapExactPairing_evaluation]
  have h := congrArg (fun f ↦ μ F X Y ▷ F.obj Z' ≫ μ F (X ⊗ Y) Z' ≫ F.map f ≫ η F)
    (ExactPairing.unrotateEquiv_whiskerRight_evaluation pX pZ g)
  simpa only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, Category.assoc,
    μ_δ_assoc, whiskerRight_μ_δ_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp] using h

/-- A strong monoidal functor carries the rotation of `f : X ⊗ Y ⟶ Z` to the rotation of its image,
for the image pairings. -/
theorem map_rotate {X X' Y Z Z' : C} (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (f : X ⊗ Y ⟶ Z) :
    F.map (ExactPairing.rotate pX pZ f) =
      δ F Y Z' ≫ ExactPairing.rotate (F.mapExactPairing X' X) (F.mapExactPairing Z' Z)
        (μ F X Y ≫ F.map f) := by
  have h := F.map_unrotateEquiv pX pZ (ExactPairing.rotate pX pZ f)
  rw [ExactPairing.unrotateEquiv_rotate] at h
  rw [h, μ_δ_assoc, ExactPairing.rotate_unrotateEquiv, δ_μ_assoc]

/-- A strong monoidal functor carries the rotation of `g : Z ⟶ X ⊗ Y` to the rotation of its image,
for the image pairings. -/
theorem map_corotate {X X' Y Z Z' : C} (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (g : Z ⟶ X ⊗ Y) :
    F.map (ExactPairing.corotate pX pZ g) =
      ExactPairing.corotate (F.mapExactPairing X X') (F.mapExactPairing Z Z')
        (F.map g ≫ δ F X Y) ≫ μ F Y Z' := by
  let := F.mapExactPairing X X'
  rw [← cancel_mono (δ F Y Z'), Category.assoc, μ_δ, Category.comp_id]
  refine ExactPairing.rightDualHom_ext (X := F.obj X) ?_
  rw [ExactPairing.coevaluation_comp_whiskerLeft_corotate, mapExactPairing_coevaluation,
    mapExactPairing_coevaluation]
  have h := congrArg (fun f ↦ ε F ≫ F.map f ≫ δ F X (Y ⊗ Z') ≫ F.obj X ◁ δ F Y Z')
    (ExactPairing.coevaluation_comp_whiskerLeft_corotate pX pZ g)
  simpa only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, Category.assoc,
    μ_δ_assoc, μ_δ, whiskerLeft_μ_δ, Category.comp_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp] using h

/-- A strong monoidal functor carries the inverse rotation of `h : X' ⟶ Y ⊗ Z'` to the inverse
rotation of its image, for the image pairings. -/
theorem map_uncorotateEquiv {X X' Y Z Z' : C} (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (h : X' ⟶ Y ⊗ Z') :
    F.map (ExactPairing.uncorotateEquiv pX pZ h) =
      ExactPairing.uncorotateEquiv (F.mapExactPairing X X') (F.mapExactPairing Z Z')
        (F.map h ≫ δ F Y Z') ≫ μ F X Y := by
  have h' := F.map_corotate pX pZ (ExactPairing.uncorotateEquiv pX pZ h)
  rw [ExactPairing.corotate_uncorotateEquiv] at h'
  rw [h', Category.assoc, μ_δ, Category.comp_id, ExactPairing.uncorotateEquiv_corotate,
    Category.assoc, δ_μ, Category.comp_id]

/-- Let `(Y, Y')` and `(W, W')` be exact pairings in `C` and `D`, let `F : C ⥤ D` be strong
monoidal, and let `e : W' ≅ F.obj Y'`. A functor `K` on `D` inverts the image under `F` of the
bending `X ⟶ Y ⊗ Z` of `f : Y' ⊗ X ⟶ Z` if and only if it inverts the bending
`F.obj X ⟶ W ⊗ F.obj Z` of the image of `f` along `(W, W')`. The bendings are written
with the adjunctions `tensorLeftAdjunction Y Y'` and `tensorLeftAdjunction W W'`. -/
theorem isIso_map_map_tensorLeftAdjunction_homEquiv_iff {B : Type*} [Category* B] (K : D ⥤ B)
    {X Y Y' Z : C} [ExactPairing Y Y'] {W W' : D} [ExactPairing W W'] (e : W' ≅ F.obj Y')
    (f : Y' ⊗ X ⟶ Z) :
    IsIso (K.map (F.map ((tensorLeftAdjunction Y Y').homEquiv X Z f))) ↔
      IsIso (K.map ((tensorLeftAdjunction W W').homEquiv (F.obj X) (F.obj Z)
        (e.hom ▷ F.obj X ≫ μ F Y' X ≫ F.map f))) := by
  let := F.mapExactPairing Y Y'
  let adj := tensorLeftAdjunction (F.obj Y) (F.obj Y')
  let c := conjugateIsoEquiv adj (tensorLeftAdjunction W W') ((curriedTensor D).mapIso e)
  have hF : F.map ((tensorLeftAdjunction Y Y').homEquiv X Z f) =
      adj.homEquiv (F.obj X) (F.obj Z) (μ F Y' X ≫ F.map f) ≫ μ F Y Z := by
    simpa only [adj, tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv] using
      F.map_tensorLeftHomEquiv f
  have hc : adj.homEquiv (F.obj X) (F.obj Z) (μ F Y' X ≫ F.map f) ≫ c.hom.app (F.obj Z) =
      (tensorLeftAdjunction W W').homEquiv (F.obj X) (F.obj Z)
        (e.hom ▷ F.obj X ≫ μ F Y' X ≫ F.map f) := by
    rw [conjugateIsoEquiv_apply_hom, Functor.mapIso_hom, adj.homEquiv_conjugateEquiv,
      curriedTensor_map_app]
  rw [hF, ← hc]
  simp only [Functor.map_comp, isIso_comp_right_iff]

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
