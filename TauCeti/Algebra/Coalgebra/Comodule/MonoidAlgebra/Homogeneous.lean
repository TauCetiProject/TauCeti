/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Additive

/-!
# Stable submodules of a graded module are homogeneous submodules

Let `ℳ` be a grading of an `R`-module `V` by a type `ι`. It makes `V` a comodule over `R[ι]`
(`DirectSum.IsInternal.addMonoidAlgebraComodule`). The coefficient at `i` of the coaction of a
vector is its component of degree `i`. Hence a submodule is stable under the coaction exactly when
it is homogeneous.

## Main results

* `TauCeti.Comodule.coactComponent_addMonoidCoeff`: the coefficients of the coaction are the
  homogeneous components.
* `TauCeti.Comodule.isHomogeneous_iff_coact_mem_range`: stable submodules are homogeneous.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
-/

public section

open DirectSum

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [DecidableEq ι]
  (ℳ : ι → Submodule R V) [Decomposition ℳ]

/-- **The coefficient of the coaction at `i` is the component of degree `i`.** -/
theorem coactComponent_addMonoidCoeff (i : ι) (v : V) :
    letI := (Decomposition.isInternal ℳ).addMonoidAlgebraComodule
    coactComponent (addMonoidCoeff R ι i) v = decompose ℳ v i := by
  let := (Decomposition.isInternal ℳ).addMonoidAlgebraComodule
  induction v using Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous j v =>
    rw [coactComponent_apply,
      (Decomposition.isInternal ℳ).coact_addMonoidAlgebraComodule_of_mem v.property,
      LinearMap.tensorComponent_tmul]
    obtain rfl | hij := eq_or_ne j i
    · simp
    · rw [decompose_of_mem_ne ℳ v.property hij]
      simp [hij]
  | add v w hv hw => simp only [map_add, hv, hw, decompose_add, DirectSum.add_apply,
      Submodule.coe_add]

/-- **Stable submodules are homogeneous submodules.** A submodule `N` of a graded module is
homogeneous exactly when the coaction maps `N` into the image of `N ⊗ R[ι]`. -/
theorem isHomogeneous_iff_coact_mem_range {N : Submodule R V} :
    letI := (Decomposition.isInternal ℳ).addMonoidAlgebraComodule
    SetLike.IsHomogeneous ℳ N ↔ ∀ v ∈ N, coact (R := R) (C := AddMonoidAlgebra R ι) v ∈
      LinearMap.range (N.subtype.rTensor (AddMonoidAlgebra R ι)) := by
  let := (Decomposition.isInternal ℳ).addMonoidAlgebraComodule
  refine ⟨fun hN v hv ↦ ?_, fun hN i v hv ↦ ?_⟩
  · classical
    rw [← sum_support_decompose ℳ v, map_sum]
    refine sum_mem fun i _ ↦ ⟨⟨_, hN i hv⟩ ⊗ₜ[R] AddMonoidAlgebra.single i 1, ?_⟩
    rw [(Decomposition.isInternal ℳ).coact_addMonoidAlgebraComodule_of_mem
      (decompose ℳ v i).property, LinearMap.rTensor_tmul, N.subtype_apply]
  · rw [← coactComponent_addMonoidCoeff ℳ i v, coactComponent_apply, LinearMap.tensorComponent_def]
    exact Subcomodule.rid_lTensor_coact_mem
      (Subcomodule.mk N fun {v} hv ↦ hN v hv) (addMonoidCoeff R ι i) hv

end TauCeti.Comodule
