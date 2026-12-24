/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization

/-!
# The linearization of a section and restriction of scalars

Let `A` be a normed field extension of `R`, for instance `ℂ` over `ℝ`, and `E → M` a vector bundle
over `A`, hence over `R`, on a manifold `M` modelled on a vector space over `A`. A section which is
differentiable over `A` at `x` is differentiable over `R` at `x`, and its linearization
(`TauCeti.sectionLinearization`) over `R` is the one over `A`
(`TauCeti.sectionLinearization_restrictScalars_apply`). In particular the linearization of a
holomorphic section of a holomorphic bundle, computed on the underlying real manifold, is
complex-linear.

## Main results

* `TauCeti.mdifferentiableAt_section_restrictScalars`: a section differentiable over `A` is
  differentiable over `R`.
* `TauCeti.sectionLinearization_restrictScalars_apply`: its two linearizations agree.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti

variable (R : Type*) {A : Type*} [NontriviallyNormedField R] [NontriviallyNormedField A]
  [NormedAlgebra R A] {X M F : Type*} [NormedAddCommGroup X] [NormedSpace A X] [NormedSpace R X]
  [IsScalarTower R A X] [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup F] [NormedSpace A F] [NormedSpace R F] [IsScalarTower R A F]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module A (E x)] [∀ x, Module R (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle A F E] [VectorBundle R F E] {s : ∀ x, E x} {x : M}

omit [∀ x, AddCommGroup (E x)] [∀ x, Module A (E x)] [∀ x, Module R (E x)] [VectorBundle A F E]
  [VectorBundle R F E] in
/-- A section which is differentiable over the larger field is differentiable over the smaller
one. -/
theorem mdifferentiableAt_section_restrictScalars
    (hs : MDifferentiableAt 𝓘(A, X) (𝓘(A, X).prod 𝓘(A, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    MDifferentiableAt 𝓘(R, X) (𝓘(R, X).prod 𝓘(R, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x := by
  rw [mdifferentiableAt_totalSpace_iff] at hs ⊢
  refine ⟨mdifferentiableAt_id, ?_⟩
  have h := hs.2.restrictScalars R
  rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h

/-- **The linearization of a section does not change under restriction of scalars.** Where a
section is differentiable over the larger field `A`, its linearization over `R` is its linearization
over `A`. -/
theorem sectionLinearization_restrictScalars_apply
    (hs : MDifferentiableAt 𝓘(A, X) (𝓘(A, X).prod 𝓘(A, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x)
    (v : X) :
    sectionLinearization (F := F) 𝓘(R, X) id s x v =
      sectionLinearization (F := F) 𝓘(A, X) id s x v := by
  have hx := mem_baseSet_trivializationAt F E x
  have h := ((mdifferentiableAt_totalSpace_iff _ _).1 hs).2
    |>.mfderiv_modelWithCornersSelf_restrictScalars_apply R v
  rw [sectionLinearization_def, sectionLinearization_def]
  -- Both linearizations are the inverse of the preferred trivialization at `x`, which does not
  -- involve the scalars, applied to the derivative of the fibre coordinate of the section.
  exact ((trivializationAt F E x).symmL_apply (R := R) hx _).trans
    ((congrArg ((trivializationAt F E x).symm x) h).trans
      ((trivializationAt F E x).symmL_apply (R := A) hx _).symm)

end TauCeti
