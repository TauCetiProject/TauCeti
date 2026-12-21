/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Split maps and indecomposable objects

A nonzero retract of an indecomposable object exhausts it as soon as the
complement exists. A kernel of the projection or a cokernel of the inclusion
supplies this complement, without idempotent completeness of the category.
-/

public section

namespace CategoryTheory.Indecomposable

open Limits

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {X Y : C}

/-- A split epimorphism out of an indecomposable object with nonzero target
is invertible if it has a kernel. -/
theorem isIso_of_isSplitEpi (hX : Indecomposable X) (f : X ⟶ Y) [IsSplitEpi f] [HasKernel f]
    (hY : ¬ IsZero Y) : IsIso f := by
  let e : X ≅ kernel f ⊞ Y :=
    biprod.uniqueUpToIso _ _ (isBilimitBinaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel f))
  have := Preadditive.mono_of_isZero_kernel f ((hX.2 _ _ e).resolve_right hY)
  exact isIso_of_mono_of_isSplitEpi f

/-- A split monomorphism into an indecomposable object with nonzero source
is invertible if it has a cokernel. -/
theorem isIso_of_isSplitMono (hX : Indecomposable X) (f : Y ⟶ X) [IsSplitMono f] [HasCokernel f]
    (hY : ¬ IsZero Y) : IsIso f := by
  let e : X ≅ Y ⊞ cokernel f :=
    biprod.uniqueUpToIso _ _ (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel f))
  have := Preadditive.epi_of_isZero_cokernel f ((hX.2 _ _ e).resolve_left hY)
  exact isIso_of_epi_of_isSplitMono f

end CategoryTheory.Indecomposable
