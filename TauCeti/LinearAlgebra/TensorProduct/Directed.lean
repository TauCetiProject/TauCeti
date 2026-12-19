/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Data.Fintype.Order

/-!
# Tensor products and directed unions of submodules

Let a nonempty directed family of submodules of `M` have the whole module as its supremum. Then
every finite set of tensors in `A ⊗[R] M` lies in the image of `A ⊗[R] P` for one member `P` of the
family. No flatness is needed.

## Main results

* `TensorProduct.exists_subset_range_lTensor_subtype_of_directed`: the statement for a finite set
  of tensors.
* `TensorProduct.exists_mem_range_lTensor_subtype_of_directed`: the statement for one tensor.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. (2) 186
  (2017), Lemma 2.4.2, p. 107, for the application to filtered unions.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R A M ι : Type*} [CommSemiring R]
variable [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M]

/-- For a nonempty directed family of submodules with supremum the whole module, every finite set
of tensors lies in the range of the tensor product of one of the inclusions with the identity. -/
theorem exists_subset_range_lTensor_subtype_of_directed [Nonempty ι] (P : ι → Submodule R M)
    (hd : Directed (· ≤ ·) P) (hP : ⨆ i, P i = ⊤) (s : Set (A ⊗[R] M)) (hs : s.Finite) :
    ∃ i, s ⊆ LinearMap.range ((P i).subtype.lTensor A) := by
  obtain ⟨N, hN, hsN⟩ := exists_finite_submodule_right_of_setFinite s hs
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.1 hN
  choose f hf using fun x : t ↦
    (Submodule.mem_iSup_of_directed P hd).1 (hP ▸ Submodule.mem_top (x := (x : M)))
  obtain ⟨k, hk⟩ := hd.finite_le f
  have hle : N ≤ P k := ht ▸ Submodule.span_le.2 fun x hx ↦ hk ⟨x, hx⟩ (hf ⟨x, hx⟩)
  refine ⟨k, hsN.trans ?_⟩
  rw [← Submodule.subtype_comp_inclusion _ _ hle, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_le_range _ _

/-- For a nonempty directed family of submodules with supremum the whole module, every tensor
lies in the range of the tensor product of one of the inclusions with the identity. -/
theorem exists_mem_range_lTensor_subtype_of_directed [Nonempty ι] (P : ι → Submodule R M)
    (hd : Directed (· ≤ ·) P) (hP : ⨆ i, P i = ⊤) (z : A ⊗[R] M) :
    ∃ i, z ∈ LinearMap.range ((P i).subtype.lTensor A) := by
  simpa using exists_subset_range_lTensor_subtype_of_directed P hd hP {z} (Set.finite_singleton z)

end TensorProduct
