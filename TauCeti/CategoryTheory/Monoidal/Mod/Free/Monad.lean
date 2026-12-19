/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Monadicity of internal modules

The actual comparison of the existing free-module adjunction is an equivalence.
Its algebra structure is the native module action. Conversely, an algebra over
this adjunction monad supplies the unit and multiplication laws of a native module.
No braiding, rigidity or colimit assumptions are needed.
-/

public section

open CategoryTheory MonoidalCategory MonObj

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The free-module comparison sends a module to its native action. -/
lemma freeModComparison_obj_a (M : Mod C A) :
    ((Monad.comparison (freeModAdjunction A)).obj M).a = γ[A, M.X] := by
  change ((freeModAdjunction A).counit.app M).hom = γ[A, M.X]
  rw [freeModAdjunction_counit_app]
  simp
  rfl

/-- An algebra for the free-module monad carries its native internal module action. -/
@[instance_reducible]
def freeModAlgebraModObj (B : (freeModAdjunction A).toMonad.Algebra) : ModObj A B.A where
  smul := B.a
  one_smul := by
    let a : A ⊗ B.A ⟶ B.A := B.a
    have h := B.unit
    change (freeModAdjunction A).unit.app B.A ≫ B.a = 𝟙 B.A at h
    rw [freeModAdjunction_unit_app, freeModι_def] at h
    change ((λ_ B.A).inv ≫ η[A] ▷ B.A) ≫ a = 𝟙 B.A at h
    rw [Category.assoc] at h
    change η[A] ▷ B.A ≫ a = (λ_ B.A).hom
    simpa only [Category.comp_id] using (Iso.inv_comp_eq (λ_ B.A)).mp h
  mul_smul := by
    let a : A ⊗ B.A ⟶ B.A := B.a
    have h := B.assoc
    change ((freeModAdjunction A).counit.app ((freeMod A).obj B.A)).hom ≫ B.a =
      A ◁ B.a ≫ B.a at h
    rw [freeModAdjunction_counit_app] at h
    simp only [freeModDesc_hom, whiskerLeft_id, Category.id_comp, freeMod_smul] at h
    change ((α_ A A B.A).inv ≫ μ[A] ▷ B.A) ≫ a = A ◁ a ≫ a at h
    rw [Category.assoc] at h
    change μ[A] ▷ B.A ≫ a = (α_ A A B.A).hom ≫ A ◁ a ≫ a
    simpa only [Category.assoc] using (Iso.inv_comp_eq (α_ A A B.A)).mp h

/-- The module recovered from an algebra has its given algebra structure map. -/
@[simp]
lemma freeModAlgebraModObj_smul (B : (freeModAdjunction A).toMonad.Algebra) :
    letI := freeModAlgebraModObj A B
    γ[A, B.A] = B.a := (rfl)

/-- Every algebra morphism for the free-module monad is a native module morphism. -/
instance freeModComparison_full : (Monad.comparison (freeModAdjunction A)).Full where
  map_surjective {M N} f := by
    let f' : M.X ⟶ N.X := f.f
    refine ⟨Mod.Hom.mk' f' ?_, ?_⟩
    · have h := f.h
      simp only [freeModComparison_obj_a] at h
      change A ◁ f' ≫ γ[A, N.X] = γ[A, M.X] ≫ f' at h
      change γ[A, M.X] ≫ f' = A ◁ f' ≫ γ[A, N.X]
      exact h.symm
    · ext
      rfl

/-- Every algebra for the free-module monad is represented by a native module. -/
instance freeModComparison_essSurj : (Monad.comparison (freeModAdjunction A)).EssSurj where
  mem_essImage B := by
    let a : A ⊗ B.A ⟶ B.A := B.a
    let _ := freeModAlgebraModObj A B
    refine ⟨⟨B.A⟩, ⟨Monad.Algebra.isoMk (Iso.refl B.A) ?_⟩⟩
    rw [freeModComparison_obj_a]
    dsimp only [Iso.refl_hom, ModObj.smul, freeModAlgebraModObj]
    change A ◁ (𝟙 B.A) ≫ a = a ≫ 𝟙 B.A
    simp

/-- The native module forgetful functor is faithful on the underlying maps. -/
instance modForget_faithful : (Mod.forget (D := C) A).Faithful where
  map_injective {_ _} f g h := by
    apply Mod.hom_ext
    exact h

/-- The actual free-module adjunction comparison is an equivalence. -/
instance freeModComparison_isEquivalence :
    (Monad.comparison (freeModAdjunction A)).IsEquivalence where

end TauCeti
