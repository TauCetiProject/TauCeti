/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Dual bases for an invariant form

Let `B` be a nondegenerate invariant bilinear form on a Lie algebra `L`, let `x` be a finite basis
of `L` and `y` its dual basis for `B`. The element `∑ᵢ xᵢ ⊗ yᵢ` is invariant under the adjoint
action. Hence for every homomorphism `φ` from `L` to an associative algebra, the Casimir element
`∑ᵢ φ xᵢ * φ yᵢ` commutes with the image of `φ`.

Neither symmetry of `B` nor any condition on the characteristic is needed. The Killing form is the
case of `TauCeti/Algebra/Lie/Killing/DualBasis.lean`.

## Main results

* `LinearMap.BilinForm.lieInvariant.sum_apply_lie_dualBasis_add_eq_zero`: `∑ᵢ xᵢ ⊗ yᵢ` is
  invariant.
* `LinearMap.BilinForm.lieInvariant.commute_sum_map_mul_map_dualBasis`: the Casimir element
  commutes with the image of `L`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1--3*, Chapter I, §3, no. 7,
  Proposition 11.
-/

public section

open Finset Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LinearMap.BilinForm.lieInvariant

variable {K L W A ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup W] [Module K W]
  [Ring A] [Algebra K A] [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm K L}

/-- **The element `∑ᵢ xᵢ ⊗ yᵢ` is invariant under the adjoint action**, for a basis `x` and its
dual basis `y` under a nondegenerate invariant form. The statement is the Leibniz expansion of the
action of `z`, read through a bilinear map `f`. -/
theorem sum_apply_lie_dualBasis_add_eq_zero
    (hinv : B.lieInvariant L) (hB : B.Nondegenerate) (f : L →ₗ[K] L →ₗ[K] W) (b : Basis ι K L)
    (z : L) :
    ∑ i, f ⁅z, b i⁆ (B.dualBasis hB b i) + ∑ i, f (b i) ⁅z, B.dualBasis hB b i⁆ = 0 := by
  have h := f.sum_apply_dualBasis_of_isAdjointPair hB b (hinv.isAdjointPair_toEnd_neg z)
  simp only [LieModule.toEnd_apply_apply, map_neg, LinearMap.neg_apply, sum_neg_distrib] at h
  rw [h, neg_add_cancel]

/-- **The Casimir element of a nondegenerate invariant form commutes with the Lie algebra**, in
every associative algebra to which the Lie algebra maps. -/
theorem commute_sum_map_mul_map_dualBasis
    (hinv : B.lieInvariant L) (hB : B.Nondegenerate) (φ : L →ₗ⁅K⁆ A) (b : Basis ι K L) (z : L) :
    Commute (φ z) (∑ i, φ (b i) * φ (B.dualBasis hB b i)) := by
  have h := hinv.sum_apply_lie_dualBasis_add_eq_zero hB
    ((LinearMap.mul K A).compl₁₂ (φ : L →ₗ[K] A) (φ : L →ₗ[K] A)) b z
  simp only [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LinearMap.mul_apply',
    LieHom.map_lie, LieRing.of_associative_ring_bracket, ← Finset.sum_add_distrib] at h
  rw [commute_iff_eq, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← h]
  exact Finset.sum_congr rfl fun i _ ↦ by noncomm_ring

end LinearMap.BilinForm.lieInvariant
