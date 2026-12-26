/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Torsion-free objects of a preadditive category

An object `X` of a preadditive category is torsion-free if multiplication by every nonzero integer
is a monomorphism of `X`. For abelian groups this is the usual notion, and a functor with
torsion-free values is torsion-free. Torsion-free objects are closed under subobjects, and additive
functors which preserve monomorphisms preserve them.

## Main declarations

* `CategoryTheory.ObjectProperty.torsionFree C`: the torsion-free objects of `C`.
* `CategoryTheory.ObjectProperty.torsionFree.map`: additive functors which preserve monomorphisms
  preserve torsion-free objects.
* `CategoryTheory.ObjectProperty.torsionFree_addCommGrpCat_iff`: for abelian groups the notion
  agrees with `Module.IsTorsionFree ℤ`.
* `CategoryTheory.ObjectProperty.torsionFree_of_forall_obj`: a functor with torsion-free values is
  torsion-free.
-/

public section

open CategoryTheory

namespace CategoryTheory.ObjectProperty

variable (C : Type*) [Category* C] [Preadditive C]

/-- An object of a preadditive category is torsion-free if multiplication by every nonzero integer
is a monomorphism. -/
def torsionFree : ObjectProperty C := fun X ↦ ∀ m : ℤ, m ≠ 0 → Mono (m • 𝟙 X)

variable {C}

/-- The definition of torsion-free objects. -/
lemma torsionFree_iff (X : C) : torsionFree C X ↔ ∀ m : ℤ, m ≠ 0 → Mono (m • 𝟙 X) :=
  Iff.rfl

/-- Subobjects of torsion-free objects are torsion-free. -/
instance isClosedUnderSubobjects_torsionFree : (torsionFree C).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY m hm := by
    have := hY m hm
    have h : (m • 𝟙 X) ≫ f = f ≫ (m • 𝟙 Y) := by
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
    exact mono_of_mono_fac h

/-- An additive functor which preserves monomorphisms preserves torsion-free objects. -/
lemma torsionFree.map {D : Type*} [Category* D] [Preadditive D] {X : C} (hX : torsionFree C X)
    (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms] : torsionFree D (F.obj X) := fun m hm ↦ by
  have := hX m hm
  have h : m • 𝟙 (F.obj X) = F.map (m • 𝟙 X) := by rw [F.map_zsmul, F.map_id]
  rw [h]
  infer_instance

/-- An abelian group is a torsion-free object of the category of abelian groups if and only if it is
torsion-free as a `ℤ`-module. -/
lemma torsionFree_addCommGrpCat_iff (X : AddCommGrpCat) :
    torsionFree AddCommGrpCat X ↔ Module.IsTorsionFree ℤ X := by
  have h (m : ℤ) : Mono (m • 𝟙 X) ↔ Function.Injective fun x : X ↦ m • x := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact iff_of_eq (congrArg _ (funext fun x ↦ by simp))
  refine ⟨fun hX ↦ ⟨fun m hm ↦ (h m).1 (hX m hm.ne_zero)⟩, fun hX m hm ↦ (h m).2 ?_⟩
  exact hX.isSMulRegular (isRegular_iff_ne_zero.2 hm)

/-- A functor to a preadditive category is torsion-free if its values are. -/
lemma torsionFree_of_forall_obj {K : Type*} [Category* K] {P : K ⥤ C}
    (h : ∀ k, torsionFree C (P.obj k)) : torsionFree (K ⥤ C) P := fun m hm ↦ by
  have (k : K) : Mono ((m • 𝟙 P).app k) := by
    rw [NatTrans.app_zsmul, NatTrans.id_app]
    exact h k m hm
  exact NatTrans.mono_of_mono_app _

end CategoryTheory.ObjectProperty
