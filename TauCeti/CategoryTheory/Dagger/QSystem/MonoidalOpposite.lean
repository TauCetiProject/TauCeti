/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Frobenius.MonoidalOpposite
public import TauCeti.CategoryTheory.Dagger.QSystem.Hom

/-!
# Opposite Q-systems

The *opposite* of a Q-system `Q` in a dagger monoidal category `C` is the Q-system `mop Q` in the
monoidal opposite `Cᴹᵒᵖ`, with the same object, multiplication and unit. No braiding is used. The
opposite in `C` itself, with the multiplication composed with a braiding, is a different
construction, `CategoryTheory.Mon.opposite`.

A morphism of monoid objects is one of the opposites, and unitary equivalences of Q-systems are
unitary equivalences of the opposites. Morphisms of Q-systems are different, because their
definition `TauCeti.IsQSystemHom` distinguishes the two tensor factors: `f.mop` is a morphism of
Q-systems exactly when `f` is a morphism of monoid objects satisfying the mirrored equation
`i†m (1 ⊗ f) = i†m (f† ⊗ 1)`, which says that `f†` preserves the involutions.

## Main declarations

* `TauCeti.isQSystem_mop_iff`, `TauCeti.isQSystem_unmop_iff`: a monoid object is a Q-system exactly
  when its opposite is, with the corresponding instances.
* `TauCeti.isQSystemHom_mop_iff`: the condition for `f.mop` to be a morphism of Q-systems.
* `TauCeti.isQSystemEquiv_mop_iff`, `TauCeti.isQSystemEquiv_unmop_iff`: a morphism is a unitary
  equivalence of Q-systems exactly when it is one of the opposites, with the corresponding
  instances.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.MonObj

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

section QSystem

variable [DaggerMonoidalCategory C]

/-- The opposite of a Q-system is a Q-system in the monoidal opposite. -/
instance isQSystem_mop (Q : C) [MonObj Q] [IsQSystem Q] : IsQSystem (mop Q) where
  dagger_mul_comp_mul := Quiver.Hom.unmop_inj (by simp [MonObj.unmop_mul_mop])

/-- The object of `C` underlying a Q-system in `Cᴹᵒᵖ` is a Q-system. -/
instance isQSystem_unmop (Q : Cᴹᵒᵖ) [MonObj Q] [IsQSystem Q] : IsQSystem (unmop Q) where
  dagger_mul_comp_mul := by
    have h := congrArg Quiver.Hom.unmop (IsQSystem.dagger_mul_comp_mul Q)
    rw [unmop_comp, unmop_dagger, unmop_id] at h
    rwa [MonObj.unmopMonObj_mul]

/-- The opposite `mop Q` is a Q-system exactly when `Q` is. -/
@[simp]
theorem isQSystem_mop_iff (Q : C) [MonObj Q] : IsQSystem (mop Q) ↔ IsQSystem Q :=
  ⟨fun _ => isQSystem_unmop (mop Q), fun _ => isQSystem_mop Q⟩

/-- A monoid object of `Cᴹᵒᵖ` is a Q-system exactly when its underlying object of `C` is. -/
@[simp]
theorem isQSystem_unmop_iff (Q : Cᴹᵒᵖ) [MonObj Q] : IsQSystem (unmop Q) ↔ IsQSystem Q :=
  ⟨fun _ => isQSystem_mop (unmop Q), fun _ => isQSystem_unmop Q⟩

end QSystem

/-- A morphism `f` is a morphism of the opposite Q-systems exactly when it is a morphism of monoid
objects and satisfies `i†m (1 ⊗ f) = i†m (f† ⊗ 1)`. This is the mirror image of the equation
`i†m (f ⊗ 1) = i†m (1 ⊗ f†)` in the definition of `TauCeti.IsQSystemHom`. -/
theorem isQSystemHom_mop_iff {P Q : C} [MonObj P] [MonObj Q] (f : P ⟶ Q) :
    IsQSystemHom f.mop ↔
      IsMonHom f ∧ Q ◁ f ≫ μ[Q] ≫ dagger η[Q] = dagger f ▷ P ≫ μ[P] ≫ dagger η[P] := by
  refine ⟨fun h => ⟨MonObj.unmop_isMonHom f.mop, ?_⟩, fun ⟨_, h⟩ => ⟨Quiver.Hom.unmop_inj ?_⟩⟩
  · simpa [MonObj.unmop_one_mop, MonObj.unmop_mul_mop] using
      congrArg Quiver.Hom.unmop (IsQSystemHom.whiskerRight_comp_pairing f.mop)
  · simpa [MonObj.unmop_one_mop, MonObj.unmop_mul_mop] using h

/-- A unitary equivalence of Q-systems is a unitary equivalence of the opposite Q-systems. -/
instance isQSystemEquiv_mop {P Q : C} [MonObj P] [MonObj Q] (u : P ⟶ Q) [IsQSystemEquiv u] :
    IsQSystemEquiv u.mop where
  isUnitary := (isUnitary_mop_iff u).2 (IsQSystemEquiv.isUnitary u)

/-- A unitary equivalence of Q-systems in `Cᴹᵒᵖ` is a unitary equivalence in `C`. -/
instance isQSystemEquiv_unmop {P Q : Cᴹᵒᵖ} [MonObj P] [MonObj Q] (u : P ⟶ Q) [IsQSystemEquiv u] :
    IsQSystemEquiv u.unmop where
  isUnitary := (isUnitary_unmop_iff u).2 (IsQSystemEquiv.isUnitary u)

/-- A morphism of `C` is a unitary equivalence of the opposite Q-systems exactly when it is a
unitary equivalence of Q-systems. -/
@[simp]
theorem isQSystemEquiv_mop_iff {P Q : C} [MonObj P] [MonObj Q] (u : P ⟶ Q) :
    IsQSystemEquiv u.mop ↔ IsQSystemEquiv u :=
  ⟨fun _ => isQSystemEquiv_unmop u.mop, fun _ => isQSystemEquiv_mop u⟩

/-- A morphism of `Cᴹᵒᵖ` is a unitary equivalence of Q-systems exactly when its underlying morphism
of `C` is. -/
@[simp]
theorem isQSystemEquiv_unmop_iff {P Q : Cᴹᵒᵖ} [MonObj P] [MonObj Q] (u : P ⟶ Q) :
    IsQSystemEquiv u.unmop ↔ IsQSystemEquiv u :=
  ⟨fun _ => isQSystemEquiv_mop u.unmop, fun _ => isQSystemEquiv_unmop u⟩

end TauCeti
