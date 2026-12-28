/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Prod
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Simple

/-!
# Indecomposability of the regular left action

The regular left action with simple tensor unit has no nontrivial product
decomposition into actions that preserve zero morphisms in the module variable.
The unit detects the zero factor since every object is a left translate of the unit.
This is the regular case of the indecomposability condition in EGNO,
*Tensor Categories*, Definition 7.3.6.
-/

public section

namespace TauCeti

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable {C M N : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [HasZeroMorphisms M] [HasZeroMorphisms N]
  [∀ X : C, (actionLeft M X).PreservesZeroMorphisms]
  [∀ X : C, (actionLeft N X).PreservesZeroMorphisms]

/-- A left-linear equivalence from the regular action to a diagonal product action has a
zero factor if the tensor unit is simple. -/
theorem regularModuleIndecomposable [Preadditive C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] [Simple (𝟙_ C)] (E : C ≌ M × N) [E.functor.LeftLinear C] :
    (∀ m : M, IsZero m) ∨ (∀ n : N, IsZero n) := by
  let _ : HasZeroMorphisms (M × N) := {
    zero := fun _ _ => ⟨(0, 0)⟩
    comp_zero := by
      intro X Y f Z
      exact Prod.hom_ext (HasZeroMorphisms.comp_zero f.1 Z.1) (HasZeroMorphisms.comp_zero f.2 Z.2)
    zero_comp := by
      intro X Y Z f
      exact Prod.hom_ext (HasZeroMorphisms.zero_comp X.1 f.1) (HasZeroMorphisms.zero_comp X.2 f.2) }
  let U := E.functor.obj (𝟙_ C)
  let p : U ⟶ U := (𝟙 U.1, 0)
  let e := E.functor.preimage p
  have hp : p ≫ p = p := by
    exact Prod.hom_ext (Category.id_comp _) (HasZeroMorphisms.zero_comp _ _)
  have he : e ≫ e = e := by
    apply E.functor.map_injective
    simpa [e, Functor.map_comp] using hp
  have translate (X : C) : E.functor.obj X ≅ X ⊙ₗ U :=
    (E.functor.mapIso (ρ_ X)).symm ≪≫ (asIso (μₗ E.functor X (𝟙_ C))).symm
  rcases idempotent_eq_zero_or_id_of_indecomposable (indecomposable_of_simple (𝟙_ C)) he with
    h | h
  · have hp₀ : p = 0 := by
      simpa [e] using congrArg E.functor.map h
    have hU : IsZero U.1 := (IsZero.iff_id_eq_zero _).2 (congrArg (fun f => f.1) hp₀)
    left
    intro m
    let Y : M × N := (m, U.2)
    let i := (E.counitIso.app Y).symm ≪≫ translate (E.inverse.obj Y)
    exact ((actionLeft M _).map_isZero hU).of_iso ((CategoryTheory.Prod.fst M N).mapIso i)
  · have hp₁ : p = 𝟙 U := by
      simpa [e] using congrArg E.functor.map h
    have hU : IsZero U.2 := (IsZero.iff_id_eq_zero _).2
      (congrArg (fun f => f.2) hp₁).symm
    right
    intro n
    let Y : M × N := (U.1, n)
    let i := (E.counitIso.app Y).symm ≪≫ translate (E.inverse.obj Y)
    exact ((actionLeft N _).map_isZero hU).of_iso ((CategoryTheory.Prod.snd M N).mapIso i)

end TauCeti
