/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Invariants, stable ideals and coarsenings for the coaction of a graded algebra

Let `ι` be an additive monoid and let `(A, 𝒜)` be an `ι`-graded `R`-algebra. The comodule algebra
`TauCeti.GradedAlgebra.comoduleAlgebra 𝒜` over `R[ι]` is, for commutative `A` and an abelian group
`ι`, the action of the diagonalizable group `D(ι)` on `Spec A`. This file describes three notions
for this action by the grading.

* The invariant functions are the elements of degree zero.
* A closed subscheme is stable under the action exactly when its ideal is homogeneous.
* For a homomorphism `f : ι →+ κ`, the restriction of the action along `D(κ) → D(ι)` is the action
  of the coarsened grading, whose piece of degree `k` is the sum of the pieces `𝒜 i` with `f i = k`.

## Main results

* `TauCeti.GradedAlgebra.mem_coinvariants_comoduleAlgebra`: the coinvariants are `𝒜 0`.
* `TauCeti.GradedAlgebra.isHomogeneous_iff_coact_mem`: an ideal is homogeneous exactly when the
  coaction maps it into the ideal that it generates.
* `TauCeti.GradedAlgebra.corestrict_comoduleAlgebra`: the corestriction along `R[ι] → R[κ]` is the
  comodule algebra of the coarsened grading.

## References

* H. Brenner, S. Schröer, *Ample families, multihomogeneous spectra, and algebraization of formal
  schemes*, Pacific J. Math. 208 (2003), §2.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedAlgebra

variable {R ι A : Type*} [CommSemiring R] [AddMonoid ι] [DecidableEq ι] [Semiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- **The invariants are the elements of degree zero.** -/
theorem mem_coinvariants_comoduleAlgebra {a : A} :
    letI := comoduleAlgebra 𝒜
    a ∈ ComoduleAlgebra.coinvariants R (AddMonoidAlgebra R ι) A ↔ a ∈ 𝒜 0 := by
  let := comoduleAlgebra 𝒜
  rw [ComoduleAlgebra.mem_coinvariants, ← addWeightSpace_comoduleAlgebra 𝒜 0,
    Comodule.mem_addWeightSpace, AddMonoidAlgebra.one_def]

/-- The coefficient of an element of `A ⊗[R] R[ι]` at `i`, as an `A`-linear map. -/
private noncomputable def coeffAt (i : ι) : A ⊗[R] AddMonoidAlgebra R ι →ₗ[A] A :=
  (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.lTensor A A
      (FunLike.evalLinearMap R (ι →₀ R) i ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap)

omit [AddMonoid ι] [DecidableEq ι] in
private theorem coeffAt_tmul (i : ι) (a : A) (h : AddMonoidAlgebra R ι) :
    coeffAt i (a ⊗ₜ[R] h) = h.coeff i • a := by
  simp [coeffAt]

/-- The coefficient of the coaction at `i` is the component of degree `i`. -/
private theorem coeffAt_coact (i : ι) (a : A) :
    letI := comoduleAlgebra 𝒜
    coeffAt i (Comodule.coact (R := R) (C := AddMonoidAlgebra R ι) a) =
      DirectSum.decompose 𝒜 a i := by
  let := comoduleAlgebra 𝒜
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j a =>
    rw [coact_comoduleAlgebra_of_mem 𝒜 a.property, coeffAt_tmul]
    obtain rfl | hij := eq_or_ne j i
    · simp
    · rw [DirectSum.decompose_of_mem_ne 𝒜 a.property hij]
      simp [hij]
  | add a b ha hb => simp only [map_add, ha, hb, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add]

/-- **Stable ideals are homogeneous ideals.** An ideal of a graded algebra is homogeneous exactly
when the coaction maps it into the ideal that it generates in `A ⊗[R] R[ι]`. The second condition is
the one of `TauCeti.ComoduleAlgebra.idealSubcomodule` and `TauCeti.ComoduleAlgebra.quotient`. -/
theorem isHomogeneous_iff_coact_mem {I : Ideal A} :
    letI := comoduleAlgebra 𝒜
    I.IsHomogeneous 𝒜 ↔ ∀ a ∈ I, Comodule.coact (R := R) (C := AddMonoidAlgebra R ι) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] AddMonoidAlgebra R ι) := by
  let := comoduleAlgebra 𝒜
  refine ⟨fun hI a ha ↦ ?_, fun hI i a ha ↦ ?_⟩
  · classical
    rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [coact_comoduleAlgebra_of_mem 𝒜 (DirectSum.decompose 𝒜 a i).property]
    simpa using Ideal.mul_mem_left _ ((1 : A) ⊗ₜ[R] AddMonoidAlgebra.single i (1 : R))
      (Ideal.mem_map_of_mem
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] AddMonoidAlgebra R ι) (hI i ha))
  · obtain ⟨y, hy⟩ := (Ideal.map_includeLeft_eq (R := R) (B := AddMonoidAlgebra R ι) I).le (hI a ha)
    rw [← coeffAt_coact 𝒜 i a, ← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul b h =>
      rw [LinearMap.rTensor_tmul, coeffAt_tmul]
      exact (I.restrictScalars R).smul_mem _ b.property
    | add y z hy hz =>
      rw [map_add, map_add]
      exact add_mem hy hz

/-- **Coarsening is corestriction.** Along the map `R[ι] → R[κ]` of a homomorphism `f : ι →+ κ`, the
comodule algebra of a graded algebra corestricts to that of the coarsened grading. -/
theorem corestrict_comoduleAlgebra {κ : Type*} [AddMonoid κ] [DecidableEq κ] (f : ι →+ κ) :
    letI := comoduleAlgebra 𝒜
    ComoduleAlgebra.Corestrict (A := A) (AddMonoidAlgebra.mapDomainBialgHom R f) =
      comoduleAlgebra (coarsenGrading 𝒜 f) := by
  let := comoduleAlgebra 𝒜
  refine ComoduleAlgebra.ext ?_
  rw [toComodule_comoduleAlgebra]
  refine DirectSum.IsInternal.addMonoidAlgebraComodule_unique _ _ fun k a ha ↦ ?_
  refine coarsenGrading_induction ha (fun i hi a ha ↦ ?_) (by simp) fun a b ha hb ↦ ?_
  · rw [ComoduleAlgebra.corestrict_coact_apply, coact_comoduleAlgebra_of_mem 𝒜 ha]
    simp [hi]
  · rw [map_add, ha, hb, TensorProduct.add_tmul]

end TauCeti.GradedAlgebra
