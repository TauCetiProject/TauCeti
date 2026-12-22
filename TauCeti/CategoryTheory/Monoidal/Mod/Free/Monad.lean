/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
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
-- Simplify this characteristic component before the generic comparison unfolds its counit.
@[simp↓]
lemma freeModAdjunction_comparison_obj_a (M : Mod C A) :
    ((Monad.comparison (freeModAdjunction A)).obj M).a = γ[A, M.X] := by
  -- The comparison action is the underlying free-adjunction counit.
  change ((freeModAdjunction A).counit.app M).hom = γ[A, M.X]
  rw [freeModAdjunction_counit_app, freeModDesc_hom, whiskerLeft_id, Category.id_comp]

/-- The comparison morphism has the underlying native module map. -/
@[simp↓]
lemma freeModAdjunction_comparison_map_f {M N : Mod C A} (f : M ⟶ N) :
    ((Monad.comparison (freeModAdjunction A)).map f).f = f.hom := (rfl)

/-- The free-adjunction unit inserts the monoid unit after the inverse left unitor. -/
lemma freeModAdjunction_unit_app_eq (X : C) :
    (freeModAdjunction A).unit.app X = (λ_ X).inv ≫ η[A] ▷ X := by
  rw [freeModAdjunction_unit_app, freeModι_def]

/-- The free-adjunction monad multiplication is the native free module action. -/
lemma freeModAdjunction_toMonad_μ_app (X : C) :
    (freeModAdjunction A).toMonad.μ.app X =
      (α_ A A X).inv ≫ μ[A] ▷ X := by
  -- The monad multiplication is the underlying counit at the free module.
  change ((freeModAdjunction A).counit.app ((freeMod A).obj X)).hom = _
  rw [freeModAdjunction_counit_app, freeModDesc_hom, whiskerLeft_id, Category.id_comp,
    freeMod_smul]

/-- An algebra for the free-module monad carries its native internal module action. -/
@[instance_reducible]
def freeModAlgebraModObj (B : (freeModAdjunction A).toMonad.Algebra) : ModObj A B.A where
  smul := B.a
  one_smul := by
    let a : A ⊗ B.A ⟶ B.A := B.a
    have h := B.unit
    -- The adjunction monad unit is its adjunction unit at the same carrier.
    change (freeModAdjunction A).unit.app B.A ≫ a = 𝟙 B.A at h
    rw [freeModAdjunction_unit_app_eq] at h
    -- The algebra structure has the concrete tensor source A tensor B.A.
    change ((λ_ B.A).inv ≫ η[A] ▷ B.A) ≫ a = 𝟙 B.A at h
    rw [Category.assoc] at h
    -- Express the comparison algebra and module maps in their underlying carriers.
    change η[A] ▷ B.A ≫ a = (λ_ B.A).hom
    simpa only [Category.comp_id] using (Iso.inv_comp_eq (λ_ B.A)).mp h
  mul_smul := by
    let a : A ⊗ B.A ⟶ B.A := B.a
    have h := B.assoc
    rw [freeModAdjunction_toMonad_μ_app] at h
    -- The free-monad map tensors a on the left by A.
    change ((α_ A A B.A).inv ≫ μ[A] ▷ B.A) ≫ a = A ◁ a ≫ a at h
    rw [Category.assoc] at h
    -- Express the comparison algebra and module maps in their underlying carriers.
    change μ[A] ▷ B.A ≫ a = (α_ A A B.A).hom ≫ A ◁ a ≫ a
    simpa only [Category.assoc] using (Iso.inv_comp_eq (α_ A A B.A)).mp h

/-- The module recovered from an algebra has its given algebra structure map. -/
@[simp]
lemma freeModAlgebraModObj_smul (B : (freeModAdjunction A).toMonad.Algebra) :
    letI := freeModAlgebraModObj A B
    γ[A, B.A] = B.a := (rfl)

/-- Every algebra morphism for the free-module monad is a native module morphism. -/
instance freeModAdjunction_comparison_full : (Monad.comparison (freeModAdjunction A)).Full where
  map_surjective {M N} f := by
    let f' : M.X ⟶ N.X := f.f
    refine ⟨Mod.Hom.mk' f' ?_, ?_⟩
    · have h := f.h
      simp only [freeModAdjunction_comparison_obj_a] at h
      -- Express the comparison algebra and module maps in their underlying carriers.
      change A ◁ f' ≫ γ[A, N.X] = γ[A, M.X] ≫ f' at h
      -- Express the comparison algebra and module maps in their underlying carriers.
      change γ[A, M.X] ≫ f' = A ◁ f' ≫ γ[A, N.X]
      exact h.symm
    · ext
      rfl

/-- Every algebra for the free-module monad is represented by a native module. -/
instance freeModAdjunction_comparison_essSurj :
    (Monad.comparison (freeModAdjunction A)).EssSurj where
  mem_essImage B := by
    let a : A ⊗ B.A ⟶ B.A := B.a
    let _ := freeModAlgebraModObj A B
    refine ⟨⟨B.A⟩, ⟨Monad.Algebra.isoMk (Iso.refl B.A) ?_⟩⟩
    rw [freeModAdjunction_comparison_obj_a]
    dsimp only [Iso.refl_hom, ModObj.smul, freeModAlgebraModObj]
    -- Express the comparison algebra and module maps in their underlying carriers.
    change A ◁ (𝟙 B.A) ≫ a = a ≫ 𝟙 B.A
    simp

/-- The actual free-module adjunction comparison is an equivalence. -/
instance freeModAdjunction_comparison_isEquivalence :
    (Monad.comparison (freeModAdjunction A)).IsEquivalence where

end TauCeti
