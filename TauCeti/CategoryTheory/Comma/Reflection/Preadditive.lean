/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Reflection.Basic
public import TauCeti.CategoryTheory.Preadditive.Comma

/-!
# Additivity of reflection

For an additive functor between preadditive categories, kernel and cokernel reflection
are additive whenever the corresponding kernels or cokernels exist.
-/

public section

namespace CategoryTheory.Comma

open Limits

variable {A B : Type*} [Category* A] [Category* B]
variable [Preadditive A] [Preadditive B]

variable (F : A ⥤ B) [F.Additive]

/-- Kernel reflection is additive. -/
instance kernelFunctor_additive [HasKernels B] : (kernelFunctor F).Additive where
  map_add {X Y f g} := by
    refine hom_ext _ _ ((cancel_mono (kernel.ι Y.hom)).mp ?_) rfl
    simp

/-- Cokernel reflection is additive. -/
instance cokernelFunctor_additive [HasCokernels B] : (cokernelFunctor F).Additive where
  map_add {X Y f g} := by
    refine hom_ext _ _ rfl ((cancel_epi (cokernel.π X.hom)).mp ?_)
    simp

end CategoryTheory.Comma
