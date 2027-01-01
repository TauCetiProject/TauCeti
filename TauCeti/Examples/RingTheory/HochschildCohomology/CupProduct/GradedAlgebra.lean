/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Basis
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedAlgebra
public import TauCeti.RingTheory.HochschildCohomology.Separable
import TauCeti.Examples.RingTheory.HochschildCohomology.CupProduct.GradedCommutative

/-!
# Examples of Hochschild cohomology algebras

* The Hochschild cohomology algebra of a separable algebra is its centre
  (`TauCeti.Examples.gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_of_separable`). In
  particular `HH^•(R, R) = R` for every commutative ring `R`
  (`TauCeti.Examples.algebraMap_gradedHochschildBimoduleCohomology_self_bijective`).
* For the derivative `∂` of `R[X]`, `[∂]² = 0` in `HH^•(R[X], R[X])`
  (`TauCeti.Examples.cup_mk_derivative_mk_derivative`), although the cochain `∂ ∪ ∂` takes the value
  `1` at `(X, X)`: the product is one of classes, not of representatives.
* The product descends to classes because cocycles are multiplied. For the matrix units `E₁₁` and
  `E₁₂`, the cup product of the cochain `E₁₁`, which is not a cocycle, with the coboundary `δE₁₂`
  is not a cocycle
  (`TauCeti.Examples.hochschildCupProduct_single_coboundary_notMem_cocycles`).
-/

public section

open scoped TensorProduct

namespace TauCeti.Examples

open hochschildBimoduleCohomology

section Separable

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **The Hochschild cohomology algebra of a separable algebra is its centre.** -/
theorem gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_of_separable {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) :
    Function.Bijective (gradedHochschildBimoduleCohomologyZeroAlgHom R A) :=
  gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_iff.2
    (subsingleton_succ_of_isSeparabilityIdempotent A he)

/-- **The Hochschild cohomology algebra of the ground ring is the ground ring.** -/
theorem algebraMap_gradedHochschildBimoduleCohomology_self_bijective (R : Type*) [CommRing R] :
    Function.Bijective (algebraMap R (gradedHochschildBimoduleCohomology R R)) := by
  rw [← (gradedHochschildBimoduleCohomologyZeroAlgHom R R).comp_algebraMap]
  refine (gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_of_separable
    (isSeparabilityIdempotent_one_tmul_one R)).comp ⟨fun r s h ↦ congrArg Subtype.val h, fun z ↦ ?_⟩
  exact ⟨z, Subtype.ext rfl⟩

end Separable

section Polynomial

open Polynomial

variable (R : Type*) [CommRing R]

/-- The derivative of `R[X]` is a Hochschild cocycle of degree one. -/
theorem derivative_mem_hochschildBimoduleCocycles :
    MultilinearMap.ofSubsingleton (RingHom.id R) _ _ 0 derivative ∈
      hochschildBimoduleCocycles R R[X] R[X] 1 := by
  rw [mem_hochschildBimoduleCocycles_one_iff]
  intro f g
  simp [add_comm]

/-- The class of the derivative of `R[X]` has square zero in Hochschild cohomology. -/
theorem cup_mk_derivative_mk_derivative :
    cup R R[X] 1 1 2 rfl (mk R R[X] R[X] 1 ⟨_, derivative_mem_hochschildBimoduleCocycles R⟩)
      (mk R R[X] R[X] 1 ⟨_, derivative_mem_hochschildBimoduleCocycles R⟩) = 0 := by
  simp only [cup_mk_mk, mk_eq_zero_iff, HochschildCupProduct.cup_derivative_derivative]
  exact neg_mem_hochschildBimoduleCoboundaries
    (mem_hochschildBimoduleCoboundaries_succ_iff.2 ⟨_, rfl⟩)

end Polynomial

section Matrix

open Matrix

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The cup product of the cochain `E₁₁` of `2 × 2` matrices, which is not a cocycle, with the
coboundary of the cochain `E₁₂` is not a cocycle: its coboundary is `E₂₂` at `(E₂₁, E₁₁)`. -/
theorem hochschildCupProduct_single_coboundary_notMem_cocycles :
    hochschildCupProduct R (Matrix (Fin 2) (Fin 2) R) 0 1 1 rfl
        (MultilinearMap.constOfIsEmpty (RingHom.id R) _ (single 0 0 1))
        (hochschildBimoduleCoboundary R _ _ 0
          (MultilinearMap.constOfIsEmpty (RingHom.id R) _ (single 0 1 1))) ∉
      hochschildBimoduleCocycles R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R) 1 := by
  intro h
  rw [mem_hochschildBimoduleCocycles_one_iff] at h
  simp only [hochschildCupProduct_apply, hochschildBimoduleCoboundary_constOfIsEmpty] at h
  have h₁ := congrFun (congrFun (h (single 1 0 1) (single 0 0 1)) 1) 1
  simp at h₁

end Matrix

end TauCeti.Examples
