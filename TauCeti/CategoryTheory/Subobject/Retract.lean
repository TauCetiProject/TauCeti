/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits

import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Retracts as complemented subobjects

In a preadditive category with the limits and images making subobjects a bounded lattice, a
retract `P` of `X`, with section `h.i : P ⟶ X` and retraction `h.r : X ⟶ P`, gives a pair of
complementary subobjects of `X`: the image `Subobject.mk h.i` of the section and the kernel
`kernelSubobject h.r` of the retraction (`CategoryTheory.Retract.isCompl_mk_kernelSubobject`).
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Retract

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasPullbacks D]
  [HasImages D] [HasBinaryCoproducts D]

/-- The image of the section of a retract and the kernel of its retraction are complementary
subobjects. -/
theorem isCompl_mk_kernelSubobject {X P : D} (h : Retract P X) [HasKernel h.r] :
    IsCompl (Subobject.mk h.i) (kernelSubobject h.r) := by
  have : Mono (h.i ≫ h.r) := by rw [h.retract]; infer_instance
  refine ⟨Subobject.disjoint_mk_kernelSubobject h.i h.r, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  -- The identity is `h.r ≫ h.i + (𝟙 X - h.r ≫ h.i)`, a sum of maps factoring through each side.
  set S := Subobject.mk h.i ⊔ kernelSubobject h.r
  have hS : S.Factors (𝟙 X) := by
    rw [← add_sub_cancel (h.r ≫ h.i) (𝟙 X)]
    refine Subobject.factors_add _ _ (Subobject.sup_factors_of_factors_left
      (Subobject.factors_of_factors_right h.r (Subobject.mk_factors_self h.i)))
      (Subobject.sup_factors_of_factors_right (kernelSubobject_factors h.r _ ?_))
    simp [Preadditive.sub_comp]
  rw [Subobject.top_eq_id]
  exact Subobject.mk_le_of_comm (S.factorThru (𝟙 X) hS) (S.factorThru_arrow _ hS)

end CategoryTheory.Retract
