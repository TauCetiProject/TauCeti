/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# The connecting map as a map of modules over the endomorphisms of the target

For objects `X` and `Y` of an abelian category, `Ext X Y n` is a module over the endomorphism
ring of `Y`, acting by postcomposition. The connecting map `Hom(S.X₁, Y) → Ext¹(S.X₃, Y)` of a
short exact sequence `S` is linear for this action (`TauCeti.homBoundaryEnd`). Its kernel is the
set of maps extending to `S.X₂`, and it is surjective when `S.X₂` is projective. Linearity of
Yoneda precomposition for a pulled-back action is `TauCeti.Abelian.ExtWithAction.precompLinearMap`.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace TauCeti

variable {S : ShortComplex C} (hS : S.ShortExact) (Y : C)

/-- The connecting map `Hom(S.X₁, Y) → Ext¹(S.X₃, Y)` of a short exact sequence is linear over
the endomorphisms of `Y`. -/
noncomputable def homBoundaryEnd : (S.X₁ ⟶ Y) →ₗ[End Y] Ext.{w} S.X₃ Y 1 where
  toFun f := hS.extClass.comp (Ext.mk₀ f) (add_zero 1)
  map_add' f g := by rw [Ext.mk₀_add, Ext.comp_add]
  map_smul' r f := by rw [Ext.mk₀_end_smul, Ext.comp_end_smul, RingHom.id_apply]

/-- The connecting map pushes the extension class forward along its argument. -/
@[simp]
theorem homBoundaryEnd_apply (f : S.X₁ ⟶ Y) :
    homBoundaryEnd hS Y f = hS.extClass.comp (Ext.mk₀ f) (add_zero 1) :=
  (rfl)

/-- The kernel of the connecting map consists exactly of the maps extending to `S.X₂`. -/
theorem exact_comp_homBoundaryEnd :
    Function.Exact (fun g : S.X₂ ⟶ Y ↦ S.f ≫ g) (homBoundaryEnd hS Y) := by
  intro f
  have h : homBoundary ℤ hS Y f = 0 ↔ f ∈ (Linear.leftComp ℤ Y S.f).range :=
    SetLike.ext_iff.mp (ker_homBoundary ℤ hS Y) f
  rw [homBoundary_apply, LinearMap.mem_range] at h
  simpa only [homBoundaryEnd_apply, Set.mem_range, Linear.leftComp_apply] using h

/-- If the middle term is projective, every degree-one class is a boundary. -/
theorem homBoundaryEnd_surjective [Projective S.X₂] :
    Function.Surjective (homBoundaryEnd hS Y) := fun e ↦
  (homBoundary_surjective ℤ hS Y e).imp fun f hf ↦ (homBoundary_apply ℤ hS Y f).symm.trans hf

end TauCeti
