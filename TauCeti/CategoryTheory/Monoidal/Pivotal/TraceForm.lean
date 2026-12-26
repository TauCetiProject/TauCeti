/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PartialTrace

/-!
# The trace form of a monoid object in a pivotal category

A monoid object `M` of a pivotal category `C` acts on itself by right multiplication, and taking
the left partial trace of this action over the acted-upon factor gives the *trace form*
`TauCeti.MonObj.traceForm M : M ⟶ 𝟙_ C`, the categorical version of `x ↦ tr(y ↦ y x)` for a
finite algebra over a ring. Precomposed with the unit `η[M] : 𝟙_ C ⟶ M` it gives the trace of the
identity, which is the dimension `TauCeti.leftDim M`
(`TauCeti.MonObj.one_comp_traceForm`).

Consequently, if the dimension of `M` is invertible, the unit of `M` is split by the trace form
rescaled by the inverse dimension (`TauCeti.MonObj.unitRetract`). For a finite locally free
morphism `f : X ⟶ Y` of schemes of constant degree `d` invertible on `Y`, applied to
`M = f_* 𝒪_X`, this is the classical splitting of `𝒪_Y → f_* 𝒪_X` by `(1 / d) · trace`.

## Main declarations

* `TauCeti.MonObj.traceForm`: the trace form of a monoid object.
* `TauCeti.MonObj.one_comp_traceForm`: the trace form takes the unit to the dimension.
* `TauCeti.MonObj.unitRetract`: the tensor unit is a retract of a monoid object of invertible
  dimension, through the unit of the monoid.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

universe v u

namespace TauCeti.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The *trace form* `M ⟶ 𝟙_ C` of a monoid object `M` of a pivotal category: the left partial
trace of right multiplication `μ : M ⊗ M ⟶ M` over its first, acted-upon, factor. For a finite
free algebra `M` over a commutative ring it is `x ↦ tr(y ↦ y x)`. -/
noncomputable def traceForm (M : C) [MonObj M] : M ⟶ 𝟙_ C :=
  leftPartialTrace (μ[M] ≫ (ρ_ M).inv)

/-- The defining formula of the trace form. -/
theorem traceForm_def (M : C) [MonObj M] : traceForm M = leftPartialTrace (μ[M] ≫ (ρ_ M).inv) :=
  (rfl)

/-- **The trace form takes the unit to the dimension.** Right multiplication by the unit is the
identity, whose trace is the dimension of `M`. -/
@[reassoc (attr := simp)]
theorem one_comp_traceForm (M : C) [MonObj M] : η[M] ≫ traceForm M = leftDim M := by
  rw [traceForm_def, ← leftPartialTrace_whiskerLeft_comp, MonObj.mul_one_assoc,
    Iso.hom_inv_id, leftPartialTrace_id, unitors_inv_equal, unitors_equal, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- **The unit of a monoid object of invertible dimension splits.** If the dimension of `M` is
invertible, the unit `η[M] : 𝟙_ C ⟶ M` has the retraction `traceForm M ≫ (leftDim M)⁻¹`. -/
@[expose, simps]
noncomputable def unitRetract (M : C) [MonObj M] [IsIso (leftDim M)] : Retract (𝟙_ C) M where
  i := η[M]
  r := traceForm M ≫ inv (leftDim M)
  retract := by rw [one_comp_traceForm_assoc, IsIso.hom_inv_id]

end TauCeti.MonObj
