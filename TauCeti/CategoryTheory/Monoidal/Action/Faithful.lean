/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Faithfulness of a simple-unit module action

Let `C` be a monoidal category with zero morphisms, equalizers and simple tensor unit, acting on
a category `M` with zero morphisms. Let `X : C` have a right dual, and let `m : M` be an object
at which the fixed-object action functor `actionRight C m` preserves epimorphisms. If `X` and `m`
are nonzero and the evaluation `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C` has an image, then `X ⊙ₗ m` is nonzero.
Indeed, the evaluation is a nonzero map to a simple object, hence an epimorphism. Acting on it,
and using that the action functor of `Xᘁ` is a left adjoint, so preserves zero objects, detects
the original object.

When `C` is abelian and right rigid, the same duality argument shows that the fixed-object action
at a nonzero object `m` is faithful as soon as it is additive and preserves epimorphisms: a
nonzero `f : X ⟶ Y` transposes to a nonzero map `Yᘁ ⊗ X ⟶ 𝟙_ C`, whose action is an epimorphism
onto `𝟙_ C ⊙ₗ m ≅ m` and vanishes if the action of `f` does. Evaluation at such an `m` then also
proves that the curried action is faithful.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Definition 7.12.9 and
  Theorem 7.12.11.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

section ObjectDetection

variable [HasZeroMorphisms C] [HasEqualizers C] [HasZeroMorphisms M] [Simple (𝟙_ C)]

/-- Let `X : C` have a right dual whose evaluation `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C` has an image. If `X`
and `m` are nonzero and acting on `m` preserves epimorphisms, then `X ⊙ₗ m` is nonzero. This is
the object-detection form of faithfulness for a simple-unit module action. -/
theorem not_isZero_actionObj {X : C} [HasRightDual X] (hX : ¬ IsZero X) {m : M}
    (hm : ¬ IsZero m) [HasImage (ε_ X Xᘁ)] [(actionRight C m).PreservesEpimorphisms] :
    ¬ IsZero (X ⊙ₗ m) := by
  intro hXm
  have : Epi (ε_ X Xᘁ) := epi_of_ne_zero_to_simple (TauCeti.evaluation_ne_zero hX)
  have : Epi (ε_ X Xᘁ ⊵ₗ m) := (actionRight C m).map_epi (ε_ X Xᘁ)
  have := (actionLeftAdjunction (M := M) X Xᘁ).isLeftAdjoint
  have hsource : IsZero ((Xᘁ ⊗ X) ⊙ₗ m) :=
    ((actionLeft M Xᘁ).map_isZero hXm).of_iso (αₗ Xᘁ X m)
  exact not_isZero_tensorUnit_actionObj (C := C) hm (hsource.of_epi (ε_ X Xᘁ ⊵ₗ m))

/-- A nonzero object `X` with a right dual acts by a nonzero endofunctor as soon as there is a
nonzero object `m` at which the fixed-object action functor preserves epimorphisms. -/
theorem not_isZero_actionLeft (X : C) [HasRightDual X] (hX : ¬ IsZero X) (m : M)
    (hm : ¬ IsZero m) [HasImage (ε_ X Xᘁ)] [(actionRight C m).PreservesEpimorphisms] :
    ¬ IsZero (actionLeft M X) :=
  fun h ↦ not_isZero_actionObj hX hm (((evaluation M M).obj m).map_isZero h)

end ObjectDetection

section Faithful

variable [Abelian C] [RightRigidCategory C] [Simple (𝟙_ C)] [Preadditive M]

/-- At a nonzero object `m` at which the fixed-object action functor preserves epimorphisms, a
morphism of `C` whose action on `m` vanishes is zero. Its transpose `Yᘁ ⊗ X ⟶ 𝟙_ C` would
otherwise be an epimorphism whose action on `m` is a zero epimorphism onto `𝟙_ C ⊙ₗ m`. -/
private theorem eq_zero_of_actionHomLeft_eq_zero {m : M} (hm : ¬ IsZero m)
    [(actionRight C m).PreservesEpimorphisms] {X Y : C} {f : X ⟶ Y} (hf : f ⊵ₗ m = 0) :
    f = 0 := by
  by_contra hne
  let g : Yᘁ ⊗ X ⟶ 𝟙_ C := (tensorLeftHomEquiv X Y Yᘁ (𝟙_ C)).symm (f ≫ (ρ_ Y).inv)
  have hg : g ≠ 0 := by
    intro h0
    apply hne
    have hρ : f ≫ (ρ_ Y).inv = 0 := by
      rw [← (tensorLeftHomEquiv X Y Yᘁ (𝟙_ C)).apply_symm_apply (f ≫ (ρ_ Y).inv)]
      change tensorLeftHomEquiv X Y Yᘁ (𝟙_ C) g = 0
      simp [h0, tensorLeftHomEquiv, TauCeti.whiskerLeft_zero_of_hasRightDual]
    simpa using hρ =≫ (ρ_ Y).hom
  have : Epi g := epi_of_ne_zero_to_simple hg
  have : Epi (g ⊵ₗ m) := (actionRight C m).map_epi g
  have := (actionLeftAdjunction (M := M) Y Yᘁ).isLeftAdjoint
  have hgm : g ⊵ₗ m = 0 := by
    have hwhisk : (Yᘁ ◁ f) ⊵ₗ m = 0 := by
      have h0 : (Yᘁ ⊴ₗ (0 : X ⊙ₗ m ⟶ Y ⊙ₗ m)) = 0 := (actionLeft M Yᘁ).map_zero _ _
      rw [whiskerLeft_actionHomLeft, hf, h0, zero_comp, comp_zero]
    simp only [g, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, comp_actionHomLeft, hwhisk, zero_comp]
  exact not_isZero_tensorUnit_actionObj (C := C) hm (IsZero.of_epi_eq_zero _ hgm)

/-- The fixed-object action functor at a nonzero object `m` is faithful when it is additive and
preserves epimorphisms. These are ordinary exactness hypotheses; they are distinct from the
projective-exact module-category predicate `TauCeti.IsExactModule`. -/
theorem faithful_actionRight (m : M) (hm : ¬ IsZero m) [(actionRight C m).Additive]
    [(actionRight C m).PreservesEpimorphisms] : (actionRight C m).Faithful where
  map_injective {_ _ f g} h :=
    sub_eq_zero.mp (eq_zero_of_actionHomLeft_eq_zero hm
      (((actionRight C m).map_sub (f := f) (g := g)).trans (sub_eq_zero.mpr h)))

/-- If the module category contains a nonzero object at which the fixed-object action functor is
additive and preserves epimorphisms, the curried action into endofunctors is faithful. -/
theorem faithful_curriedAction (m : M) (hm : ¬ IsZero m) [(actionRight C m).Additive]
    [(actionRight C m).PreservesEpimorphisms] : (curriedAction C M).Faithful :=
  have := faithful_actionRight (C := C) m hm
  Functor.Faithful.of_comp_eq (comp_evaluation (curriedAction C M) m)

end Faithful

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
