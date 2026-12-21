/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Quotient

/-!
# Projecting a basis along a coordinate subspace

If the kernel of a surjection is spanned by the omitted basis vectors, the images
of the remaining vectors form a basis. The coordinates of an image are obtained by
retaining just those coordinates. This applies in particular to the projection of
simple coroots along the normal space of a face.
-/

public noncomputable section

open Set Submodule

namespace Module.Basis

variable {ι R E V : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup V] [Module R V]
  (b : Basis ι R E) {f : E →ₗ[R] V} (hf : Function.Surjective f) {s : Set ι}
  (hker : LinearMap.ker f = span R (b '' sᶜ))

/-- The basis obtained by projecting along the span of the vectors indexed outside `s`. -/
def mapOfKerEqSpan : Basis s R V := by
  have hi := (b.linearIndepOn univ).comp_sdiff_of_ker_le_span (subset_univ _) hker.le
  have ht := span_image_comp_sdiff_eq_top (v := ⇑b) (A := univ) (s := sᶜ)
    (by rw [image_univ, b.span_eq]) hf fun i hi ↦
      LinearMap.mem_ker.mp (hker.symm ▸ subset_span (mem_image_of_mem _ hi))
  rw [← compl_eq_univ_sdiff, compl_compl] at hi ht
  rw [image_eq_range] at ht
  exact Basis.mk hi ht.ge

/-- Projected basis vectors are the images of the retained basis vectors. -/
@[simp] theorem mapOfKerEqSpan_apply (i : s) : b.mapOfKerEqSpan hf hker i = f (b i) := by
  simp only [mapOfKerEqSpan, Basis.mk_apply, Function.comp_apply]

/-- Projecting discards the coordinates in the kernel and leaves all others unchanged. -/
@[simp] theorem mapOfKerEqSpan_repr (x : E) (i : s) :
    (b.mapOfKerEqSpan hf hker).repr (f x) i = b.repr x i.val := by
  classical
  suffices ((b.mapOfKerEqSpan hf hker).coord i).comp f = b.coord i.val from
    DFunLike.congr_fun this x
  refine b.ext fun j ↦ ?_
  rw [LinearMap.comp_apply, coord_apply, coord_apply]
  by_cases hj : j ∈ s
  · rw [← b.mapOfKerEqSpan_apply hf hker ⟨j, hj⟩]
    simp only [repr_self, Finsupp.single_apply, Subtype.ext_iff]
  have hz : f (b j) = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact subset_span (mem_image_of_mem _ hj)
  simp [hz, ne_of_mem_of_not_mem i.property hj]

end Module.Basis
