/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Basic
public import TauCeti.CategoryTheory.Minimal
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import TauCeti.CategoryTheory.Preadditive.Radical.Minimal

/-!
# Minimality from almost split kernels and cokernels

A morphism with a left almost split kernel is right minimal because its kernel map
belongs to the radical.
The dual criterion applies to right almost split cokernels. Neither direction needs
an abelian category or the complementary universal property.
-/

public section

open CategoryTheory TauCeti

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}

/-- A morphism with a left almost split kernel is right minimal. -/
theorem IsLimit.isRightMinimal_of_isLeftAlmostSplit {g : Y ⟶ Z} {s : KernelFork g}
    (hk : IsLimit s) (hf : IsLeftAlmostSplit s.ι) : IsRightMinimal g :=
  IsRightMinimal.mk (hk.right_minimal_iff_mem_jacobsonRadical.mpr hf.mem_jacobsonRadical)

/-- A morphism with a right almost split cokernel is left minimal. -/
theorem IsColimit.isLeftMinimal_of_isRightAlmostSplit {f : X ⟶ Y} {s : CokernelCofork f}
    (hc : IsColimit s) (hg : IsRightAlmostSplit s.π) : IsLeftMinimal f :=
  IsLeftMinimal.mk (hc.left_minimal_iff_mem_jacobsonRadical.mpr hg.mem_jacobsonRadical)

end CategoryTheory.Limits
