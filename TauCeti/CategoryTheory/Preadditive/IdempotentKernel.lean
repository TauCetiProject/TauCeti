/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# The kernel summands of an idempotent endomorphism

Let `e : X ⟶ X` be an idempotent endomorphism in a preadditive category. Its two complementary
summands can be realised as kernels: the part fixed by `e` is the kernel of `𝟙 X - e`, and the part
killed by `e` is the kernel of `e`. Each is a retract of `X`, with the kernel inclusion as
section and the corestriction of `e` (respectively `𝟙 X - e`) as retraction, so that the composite
idempotent on `X` is `e` (respectively `𝟙 X - e`). Since these two idempotents sum to the identity,
`X` is the biproduct of the two kernels.

Unlike `CategoryTheory.IsIdempotentComplete.idempotents_split`, which only asserts that some
splitting exists, these are explicit choices, so lemmas about them can name the summands. In an
idempotent complete category the kernels exist (`TauCeti.hasKernel_id_sub_of_isIdempotentComplete`).

## Main definitions

* `TauCeti.kernelIdSubRetract`: the kernel of `𝟙 X - e` as a retract of `X` cut out by `e`.
* `TauCeti.kernelRetract`: the kernel of `e` as a retract of `X` cut out by `𝟙 X - e`.
* `TauCeti.isoBiprodKernelOfIdempotent`: the decomposition `X ≅ ker (𝟙 X - e) ⊞ ker e`.
-/

public section

namespace TauCeti

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C] {X : C} {e : X ⟶ X}

/-- In an idempotent complete preadditive category, `𝟙 X - e` has a kernel for every idempotent
`e`. -/
theorem hasKernel_id_sub_of_isIdempotentComplete [IsIdempotentComplete C] (he : e ≫ e = e) :
    HasKernel (𝟙 X - e) :=
  (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels C).1 ‹_› X _
    (Idempotents.idem_of_id_sub_idem e he)

/-- The kernel of `𝟙 X - e`, the part of `X` fixed by an idempotent `e`, is a retract of `X`: the
inclusion is the kernel inclusion and the retraction is the corestriction of `e`. -/
noncomputable def kernelIdSubRetract [HasKernel (𝟙 X - e)] (he : e ≫ e = e) :
    Retract (kernel (𝟙 X - e)) X where
  i := kernel.ι _
  r := kernel.lift _ e (by simp [Preadditive.comp_sub, he])
  retract := by
    rw [← cancel_mono (kernel.ι (𝟙 X - e)), Category.assoc, kernel.lift_ι, Category.id_comp]
    -- The kernel inclusion of `𝟙 X - e` is fixed by `e`.
    have h := kernel.condition (𝟙 X - e)
    rwa [Preadditive.comp_sub, Category.comp_id, sub_eq_zero, eq_comm] at h

/-- The kernel of an idempotent `e` is a retract of `X`: the inclusion is the kernel inclusion and
the retraction is the corestriction of `𝟙 X - e`. -/
noncomputable def kernelRetract [HasKernel e] (he : e ≫ e = e) : Retract (kernel e) X where
  i := kernel.ι _
  r := kernel.lift _ (𝟙 X - e) (by simp [Preadditive.sub_comp, he])
  retract := by
    rw [← cancel_mono (kernel.ι e), Category.assoc, kernel.lift_ι, Category.id_comp]
    -- The kernel inclusion of `e` is killed by `e`.
    simp [Preadditive.comp_sub, kernel.condition]

/-- The inclusion of the summand fixed by `e` is the kernel inclusion of `𝟙 X - e`. -/
@[simp]
theorem kernelIdSubRetract_i [HasKernel (𝟙 X - e)] (he : e ≫ e = e) :
    (kernelIdSubRetract he).i = kernel.ι (𝟙 X - e) :=
  (rfl)

/-- The inclusion of the summand killed by `e` is the kernel inclusion of `e`. -/
@[simp]
theorem kernelRetract_i [HasKernel e] (he : e ≫ e = e) : (kernelRetract he).i = kernel.ι e :=
  (rfl)

/-- The retraction onto the kernel of `𝟙 X - e`, followed by the kernel inclusion, is `e`. -/
@[reassoc (attr := simp)]
theorem kernelIdSubRetract_r_ι [HasKernel (𝟙 X - e)] (he : e ≫ e = e) :
    (kernelIdSubRetract he).r ≫ kernel.ι (𝟙 X - e) = e :=
  kernel.lift_ι _ _ _

/-- The retraction onto the kernel of `e`, followed by the kernel inclusion, is `𝟙 X - e`. -/
@[reassoc (attr := simp)]
theorem kernelRetract_r_ι [HasKernel e] (he : e ≫ e = e) :
    (kernelRetract he).r ≫ kernel.ι e = 𝟙 X - e :=
  kernel.lift_ι _ _ _

/-- An object is the biproduct of the kernels of `𝟙 X - e` and of `e` for an idempotent `e`,
because `e + (𝟙 X - e) = 𝟙 X`. -/
noncomputable def isoBiprodKernelOfIdempotent [HasBinaryBiproducts C] [HasKernel (𝟙 X - e)]
    [HasKernel e] (he : e ≫ e = e) : X ≅ kernel (𝟙 X - e) ⊞ kernel e :=
  isoBiprodOfRetracts (kernelIdSubRetract he).i (kernelIdSubRetract he).r (kernelRetract he).i
    (kernelRetract he).r (kernelIdSubRetract he).retract (kernelRetract he).retract (by
      rw [kernelIdSubRetract_i, kernelIdSubRetract_r_ι, kernelRetract_i, kernelRetract_r_ι,
        add_sub_cancel])

/-- The first component of `TauCeti.isoBiprodKernelOfIdempotent` is the retraction onto the kernel
of `𝟙 X - e`. -/
@[reassoc (attr := simp)]
theorem isoBiprodKernelOfIdempotent_hom_fst [HasBinaryBiproducts C] [HasKernel (𝟙 X - e)]
    [HasKernel e] (he : e ≫ e = e) :
    (isoBiprodKernelOfIdempotent he).hom ≫ biprod.fst = (kernelIdSubRetract he).r := by
  simp [isoBiprodKernelOfIdempotent]

/-- The second component of `TauCeti.isoBiprodKernelOfIdempotent` is the retraction onto the
kernel of `e`. -/
@[reassoc (attr := simp)]
theorem isoBiprodKernelOfIdempotent_hom_snd [HasBinaryBiproducts C] [HasKernel (𝟙 X - e)]
    [HasKernel e] (he : e ≫ e = e) :
    (isoBiprodKernelOfIdempotent he).hom ≫ biprod.snd = (kernelRetract he).r := by
  simp [isoBiprodKernelOfIdempotent]

/-- Under `TauCeti.isoBiprodKernelOfIdempotent`, the first biproduct inclusion is the kernel
inclusion of `𝟙 X - e`. -/
@[reassoc (attr := simp)]
theorem isoBiprodKernelOfIdempotent_inl_inv [HasBinaryBiproducts C] [HasKernel (𝟙 X - e)]
    [HasKernel e] (he : e ≫ e = e) :
    biprod.inl ≫ (isoBiprodKernelOfIdempotent he).inv = kernel.ι (𝟙 X - e) := by
  simp [isoBiprodKernelOfIdempotent]

/-- Under `TauCeti.isoBiprodKernelOfIdempotent`, the second biproduct inclusion is the kernel
inclusion of `e`. -/
@[reassoc (attr := simp)]
theorem isoBiprodKernelOfIdempotent_inr_inv [HasBinaryBiproducts C] [HasKernel (𝟙 X - e)]
    [HasKernel e] (he : e ≫ e = e) :
    biprod.inr ≫ (isoBiprodKernelOfIdempotent he).inv = kernel.ι e := by
  simp [isoBiprodKernelOfIdempotent]

end TauCeti
