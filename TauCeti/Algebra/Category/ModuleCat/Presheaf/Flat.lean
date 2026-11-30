/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Sectionwise flat presheaves of modules

Let `R` be a presheaf of commutative rings. The tensor product of presheaves of `R`-modules is
computed sectionwise, so tensoring with a presheaf of modules `P` whose modules of sections
`P(X)` are all flat over `R(X)` preserves monomorphisms. Free presheaves of modules, over any
presheaf of rings, are sectionwise free, hence sectionwise flat when the rings are commutative.
Sheafifying such presheaves gives flat sheaves of modules, in
`TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat`.

## Main declarations

* `PresheafOfModulesOfCommRing.preservesMonomorphisms_tensorLeft_of_flat`: tensoring with a
  sectionwise flat presheaf of modules preserves monomorphisms;
* `PresheafOfModules.free_freeObj_obj`: free presheaves of modules are sectionwise free;
* `PresheafOfModulesOfCommRing.flat_freeObj_obj`: free presheaves of modules over a presheaf of
  commutative rings are sectionwise flat.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace PresheafOfModules

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat.{u}}

/-- The modules of sections of a free presheaf of modules are free. -/
instance free_freeObj_obj (F : Cᵒᵖ ⥤ Type u) (X : Cᵒᵖ) :
    Module.Free (R.obj X) ((freeObj (R := R) F).obj X) :=
  -- Mathlib implements the free module `(ModuleCat.free (R.obj X)).obj (F.obj X)` as
  -- `F.obj X →₀ R.obj X`.
  inferInstanceAs (Module.Free (R.obj X) (F.obj X →₀ R.obj X))

end PresheafOfModules

namespace PresheafOfModulesOfCommRing

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- Tensoring with a presheaf of modules whose modules of sections are all flat preserves
monomorphisms. -/
instance preservesMonomorphisms_tensorLeft_of_flat (P : PresheafOfModulesOfCommRing.{u} R)
    [∀ X, Module.Flat (R.obj X) (P.obj X)] : (tensorLeft P).PreservesMonomorphisms where
  preserves {_ _} f _ := by
    refine PresheafOfModules.mono_of_injective fun X ↦ ?_
    -- `f.app' X` is the abbreviation `f.app X`, read as a morphism of `R.obj X`-modules.
    have : Mono (f.app' X) := inferInstanceAs (Mono (f.app X))
    rw [← ModuleCat.mono_iff_injective]
    change Mono ((P ◁ f).app' X)
    -- The component of `P ◁ f` at `X` is the tensor product with `P.obj X` of that of `f`.
    rw [PresheafOfModulesOfCommRing.whiskerLeft_app]
    exact (tensorLeft (P.obj X)).map_mono (f.app' X)

/-- The modules of sections of a free presheaf of modules are free, hence flat. -/
instance flat_freeObj_obj (F : Cᵒᵖ ⥤ Type u) (X : Cᵒᵖ) :
    Module.Flat (R.obj X)
      (PresheafOfModulesOfCommRing.obj (PresheafOfModules.freeObj (R := R ⋙ forget₂ _ _) F) X) :=
  -- Instance search does not unify `R.obj X` with the ring `(R ⋙ forget₂ _ _).obj X` of
  -- `PresheafOfModules.free_freeObj_obj`, so that instance is supplied explicitly.
  @Module.Flat.of_free _ _ _ _ _ (PresheafOfModules.free_freeObj_obj (R := R ⋙ forget₂ _ _) F X)

end PresheafOfModulesOfCommRing
