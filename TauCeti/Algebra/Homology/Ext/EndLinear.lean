/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Linearity of Ext maps over the endomorphisms of the target

For objects `X` and `Y` of an abelian category, `Ext X Y n` is a module over the endomorphism
ring of `Y`, acting by postcomposition. Yoneda precomposition with a fixed class is linear for
this action (`CategoryTheory.Abelian.Ext.precompEnd`). So are the connecting map
`Hom(S.X₁, Y) → Ext¹(S.X₃, Y)` of a short exact sequence `S` (`TauCeti.homBoundaryEnd`) and,
when `S.X₂` is projective, the dimension shift `Ext^{n+1}(S.X₁, Y) ≃ Ext^{n+2}(S.X₃, Y)`
(`TauCeti.precompExtClassEquiv`).
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace CategoryTheory.Abelian.Ext

/-- Yoneda precomposition with a fixed class is linear over the endomorphisms of the target. -/
noncomputable def precompEnd {X Y : C} {n : ℕ} (α : Ext.{w} X Y n) (Z : C) {a b : ℕ}
    (h : n + a = b) : Ext.{w} Y Z a →ₗ[End Z] Ext.{w} X Z b where
  __ := α.precomp Z h
  map_smul' r β := α.comp_end_smul β h r

/-- Linear precomposition is Yoneda composition. -/
@[simp]
theorem precompEnd_apply {X Y : C} {n : ℕ} (α : Ext.{w} X Y n) (Z : C) {a b : ℕ}
    (h : n + a = b) (β : Ext.{w} Y Z a) : α.precompEnd Z h β = α.comp β h :=
  (rfl)

end CategoryTheory.Abelian.Ext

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

/-- Dimension shifting against a projective middle term is linear over the endomorphisms of
the target. -/
noncomputable def precompExtClassEquiv [Projective S.X₂] (n : ℕ) :
    Ext.{w} S.X₁ Y (n + 1) ≃ₗ[End Y] Ext.{w} S.X₃ Y (n + 2) :=
  LinearEquiv.ofBijective (hS.extClass.precompEnd Y (show 1 + (n + 1) = n + 2 by lia))
    (precomp_extClass_bijective hS Y n)

/-- The dimension shift is Yoneda composition with the extension class. -/
@[simp]
theorem precompExtClassEquiv_apply [Projective S.X₂] (n : ℕ) (x : Ext.{w} S.X₁ Y (n + 1)) :
    precompExtClassEquiv hS Y n x = hS.extClass.comp x (by lia) :=
  (rfl)

end TauCeti
