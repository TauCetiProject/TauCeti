/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Monad
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# Free right-module adjunction

Transport the free left-module adjunction from the monoidal opposite. Its
underlying monad sends X to X tensor A, with the native monoid unit and
multiplication. No action adjunction, braiding or rigidity is required.

The adjunction is monadic: algebras for the monad `X ↦ X ⊗ A` are right `A`-modules
(`TauCeti.freeRightModAdjunction_comparison_isEquivalence`).
-/
public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite MonObj
namespace TauCeti
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The action on the free right module `X ⊗ A` multiplies the last two tensor factors. -/
theorem freeMod_mop_smul_unmop (X : C) :
    ((freeMod (mop A)).obj (mop X)).mod.smul.unmop = (α_ X A A).hom ≫ X ◁ μ[A] := by
  rw [freeMod_smul]
  -- Unmopping the opposite associator and multiplication gives this right-module formula.
  rfl

/-- The free right-module adjunction over an arbitrary internal monoid. -/
def freeRightModAdjunction :
    mopFunctor C ⋙ freeMod (mop A) ⊣ Mod.forget (mop A) ⋙ unmopFunctor C :=
  (MonoidalOpposite.mopEquiv C).toAdjunction.comp (freeModAdjunction (mop A))

/-- The underlying free right-module monad tensors on the right by A. -/
@[simp] theorem freeRightModAdjunction_toMonad_obj (X : C) :
    (freeRightModAdjunction A).toMonad.obj X = X ⊗ A := rfl

/-- The underlying monad map tensors a generator map on the right by A. -/
@[simp] theorem freeRightModAdjunction_toMonad_map {X Y : C} (f : X ⟶ Y) :
    (freeRightModAdjunction A).toMonad.map f = f ▷ A := rfl

/-- The transported unit inserts the monoid unit after the inverse right unitor. -/
@[simp] theorem freeRightModAdjunction_unit_app (X : C) :
    (freeRightModAdjunction A).unit.app X = (ρ_ X).inv ≫ X ◁ η[A] := by
  rw [freeRightModAdjunction, Adjunction.comp_unit_app]
  -- The mop equivalence has identity unit; its inverse functor unmops the free unit.
  change 𝟙 X ≫ ((freeModAdjunction (mop A)).unit.app (mop X)).unmop = _
  rw [Category.id_comp, freeModAdjunction_unit_app_eq]
  -- The opposite left unitor and left unit insertion are the right-handed maps in C.
  rfl

/-- The transported counit has the underlying native right-module action. -/
@[simp] theorem freeRightModAdjunction_counit_app_hom (N : Mod Cᴹᵒᵖ (mop A)) :
    ((freeRightModAdjunction A).counit.app N).hom.unmop = N.mod.smul.unmop := by
  rw [freeRightModAdjunction, Adjunction.comp_counit_app]
  have hid : (MonoidalOpposite.mopEquiv C).toAdjunction.counit.app ((Mod.forget (mop A)).obj N) =
      𝟙 N.X := rfl
  erw [hid, Functor.map_id, Category.id_comp]
  -- The equivalence counit is identity, leaving the original free-module counit.
  change ((freeModAdjunction (mop A)).counit.app N).hom.unmop = _
  exact congrArg Quiver.Hom.unmop (freeModAdjunction_comparison_obj_a (mop A) N)

/-- The transported monad multiplication is the native free right-module action. -/
-- Reduce the native component before the general adjunction monad unfolds its counit.
@[simp↓] theorem freeRightModAdjunction_toMonad_μ_app (X : C) :
    (freeRightModAdjunction A).toMonad.μ.app X =
      (α_ X A A).hom ≫ X ◁ μ[A] := by
  -- The adjunction monad multiplication is the forgotten counit at the free module.
  change ((freeRightModAdjunction A).counit.app ((freeMod (mop A)).obj (mop X))).hom.unmop = _
  rw [freeRightModAdjunction_counit_app_hom, freeMod_mop_smul_unmop]

/-- The right-module comparison sends a module to its native action. -/
@[simp↓]
theorem freeRightModAdjunction_comparison_obj_a (N : Mod Cᴹᵒᵖ (mop A)) :
    ((Monad.comparison (freeRightModAdjunction A)).obj N).a = N.mod.smul.unmop :=
  -- The comparison action is the underlying free-adjunction counit.
  freeRightModAdjunction_counit_app_hom A N

/-- The comparison morphism has the underlying right-module map. -/
@[simp↓]
theorem freeRightModAdjunction_comparison_map_f {M N : Mod Cᴹᵒᵖ (mop A)} (f : M ⟶ N) :
    ((Monad.comparison (freeRightModAdjunction A)).map f).f = f.hom.unmop := (rfl)

/-- Every algebra morphism for the free right-module monad is a morphism of right modules. -/
instance freeRightModAdjunction_comparison_full :
    (Monad.comparison (freeRightModAdjunction A)).Full where
  map_surjective {M N} f := by
    refine ⟨Mod.Hom.mk' (Quiver.Hom.mop f.f) (Quiver.Hom.unmop_inj ?_), ?_⟩
    · have h := f.h
      simp only [freeRightModAdjunction_comparison_obj_a] at h
      exact h.symm
    · ext
      rfl

/-- Every algebra for the free right-module monad comes from a right module. -/
instance freeRightModAdjunction_comparison_essSurj :
    (Monad.comparison (freeRightModAdjunction A)).EssSurj where
  mem_essImage B := by
    let a : B.A ⊗ A ⟶ B.A := B.a
    let _ : ModObj (mop A) (mop B.A) :=
      { smul := a.mop
        one_smul := by
          have h : (freeRightModAdjunction A).unit.app B.A ≫ B.a = 𝟙 B.A := B.unit
          rw [freeRightModAdjunction_unit_app] at h
          -- The algebra structure map has the concrete source `B.A ⊗ A`.
          change ((ρ_ B.A).inv ≫ B.A ◁ η[A]) ≫ a = 𝟙 B.A at h
          rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id] at h
          exact congrArg Quiver.Hom.mop h
        mul_smul := by
          have h := B.assoc
          rw [freeRightModAdjunction_toMonad_μ_app] at h
          -- The free-monad map whiskers `a` on the right by `A`.
          change ((α_ B.A A A).hom ≫ B.A ◁ μ[A]) ≫ a = a ▷ A ≫ a at h
          rw [Category.assoc, ← Iso.eq_inv_comp] at h
          exact congrArg Quiver.Hom.mop h }
    refine ⟨⟨mop B.A⟩, ⟨Monad.Algebra.isoMk (Iso.refl B.A) ?_⟩⟩
    rw [freeRightModAdjunction_comparison_obj_a]
    -- Express the algebra and module maps by their underlying morphisms in `C`.
    change (𝟙 B.A) ▷ A ≫ a = a ≫ 𝟙 B.A
    simp

/-- The free right-module adjunction is monadic. -/
instance freeRightModAdjunction_comparison_isEquivalence :
    (Monad.comparison (freeRightModAdjunction A)).IsEquivalence :=
  have : (Mod.forget (mop A) ⋙ unmopFunctor C).Faithful :=
    ⟨fun h => Mod.hom_ext _ _ (Quiver.Hom.unmop_inj h)⟩
  { }

end TauCeti
