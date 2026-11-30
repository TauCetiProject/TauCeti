/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic

import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers

/-!
# Idempotent completeness from equalizers and coequalizers

Categories with equalizers or coequalizers (and in particular preadditive categories with kernels
or cokernels) are idempotent complete.

## Main results

* `CategoryTheory.Idempotents.isIdempotentComplete_of_hasEqualizers`: a category with equalizers
  is idempotent complete.
* `CategoryTheory.Idempotents.isIdempotentComplete_of_hasCoequalizers`: a category with
  coequalizers is idempotent complete.
* `CategoryTheory.Idempotents.isIdempotentComplete_of_hasKernels`: a preadditive category with
  kernels is idempotent complete.
* `CategoryTheory.Idempotents.isIdempotentComplete_of_hasCokernels`: a preadditive category with
  cokernels is idempotent complete.
-/

public section

namespace CategoryTheory.Idempotents

open CategoryTheory.Limits

/-- A category with equalizers is idempotent complete. -/
theorem isIdempotentComplete_of_hasEqualizers (C : Type*) [Category* C] [HasEqualizers C] :
    IsIdempotentComplete C :=
  (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent C).mpr fun _ _ _ ↦ inferInstance

/-- A category with coequalizers is idempotent complete. -/
theorem isIdempotentComplete_of_hasCoequalizers (C : Type*) [Category* C] [HasCoequalizers C] :
    IsIdempotentComplete C :=
  isIdempotentComplete_of_isIdempotentComplete_opposite (isIdempotentComplete_of_hasEqualizers Cᵒᵖ)

/-- A preadditive category with kernels is idempotent complete. -/
theorem isIdempotentComplete_of_hasKernels (C : Type*) [Category* C] [Preadditive C]
    [HasKernels C] : IsIdempotentComplete C :=
  have := Preadditive.hasEqualizers_of_hasKernels (C := C)
  isIdempotentComplete_of_hasEqualizers C

/-- A preadditive category with cokernels is idempotent complete. -/
theorem isIdempotentComplete_of_hasCokernels (C : Type*) [Category* C] [Preadditive C]
    [HasCokernels C] : IsIdempotentComplete C :=
  have := Preadditive.hasCoequalizers_of_hasCokernels (C := C)
  isIdempotentComplete_of_hasCoequalizers C

end CategoryTheory.Idempotents
