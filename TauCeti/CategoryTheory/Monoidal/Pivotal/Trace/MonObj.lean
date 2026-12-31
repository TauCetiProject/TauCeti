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
# The trace of a monoid object in a pivotal category

A monoid object `M` of a pivotal category `C` acts on itself by right multiplication, and taking
the left partial trace of this action over the acted-upon factor gives the *trace*
`TauCeti.MonObj.trace M : M ⟶ 𝟙_ C`, the categorical version of the algebra trace
`x ↦ tr(y ↦ y x)` of a finite locally free algebra over a commutative ring. Precomposed with the
unit `η[M] : 𝟙_ C ⟶ M` it gives the trace of the identity, which is the dimension
`TauCeti.leftDim M` (`TauCeti.MonObj.one_comp_trace`).

Consequently, if the dimension of `M` is invertible, the unit of `M` is split by the trace
rescaled by the inverse dimension (`TauCeti.MonObj.unitRetract`). For a finite locally free
morphism `f : X ⟶ Y` of schemes of constant degree `d` invertible on `Y`, applied to
`M = f_* 𝒪_X`, this is the classical splitting of `𝒪_Y → f_* 𝒪_X` by `(1 / d) · trace`.

## Main declarations

* `TauCeti.MonObj.trace`: the trace of a monoid object.
* `TauCeti.MonObj.one_comp_trace`: the trace takes the unit to the dimension.
* `TauCeti.MonObj.unitRetract`: the tensor unit is a retract of a monoid object of invertible
  dimension, through the unit of the monoid.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

universe v u

namespace TauCeti.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The *trace* `M ⟶ 𝟙_ C` of a monoid object `M` of a pivotal category: the left partial
trace of right multiplication `μ : M ⊗ M ⟶ M` over its first, acted-upon, factor. For a finite
free algebra `M` over a commutative ring it is the algebra trace `x ↦ tr(y ↦ y x)`. -/
noncomputable def trace (M : C) [MonObj M] : M ⟶ 𝟙_ C :=
  leftPartialTrace (μ[M] ≫ (ρ_ M).inv)

/-- The defining formula of the trace of a monoid object. -/
theorem trace_def (M : C) [MonObj M] : trace M = leftPartialTrace (μ[M] ≫ (ρ_ M).inv) :=
  (rfl)

/-- **The trace takes the unit to the dimension.** For a monoid object `M`, the composite of the
unit `η[M] : 𝟙_ C ⟶ M` with the trace `M ⟶ 𝟙_ C` is the dimension `leftDim M`. -/
@[reassoc (attr := simp)]
theorem one_comp_trace (M : C) [MonObj M] : η[M] ≫ trace M = leftDim M := by
  -- Right multiplication by the unit is the identity, whose trace is the dimension of `M`.
  rw [trace_def, ← leftPartialTrace_whiskerLeft_comp, MonObj.mul_one_assoc, Iso.hom_inv_id,
    leftPartialTrace_id]
  simp [unitors_equal, unitors_inv_equal]

/-- **The unit of a monoid object of invertible dimension splits.** If the dimension of `M` is
invertible, the unit `η[M] : 𝟙_ C ⟶ M` has the retraction `trace M ≫ (leftDim M)⁻¹`. -/
noncomputable def unitRetract (M : C) [MonObj M] [IsIso (leftDim M)] : Retract (𝟙_ C) M where
  i := η[M]
  r := trace M ≫ inv (leftDim M)
  retract := by rw [one_comp_trace_assoc, IsIso.hom_inv_id]

/-- The inclusion of the splitting is the unit of the monoid. -/
@[simp]
theorem unitRetract_i (M : C) [MonObj M] [IsIso (leftDim M)] : (unitRetract M).i = η[M] :=
  (rfl)

/-- The retraction of the splitting is the trace followed by the inverse of the dimension. -/
@[simp]
theorem unitRetract_r (M : C) [MonObj M] [IsIso (leftDim M)] :
    (unitRetract M).r = trace M ≫ inv (leftDim M) :=
  (rfl)

end TauCeti.MonObj
