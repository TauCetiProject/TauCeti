/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Character
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Functor
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Cohomology.Induced
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.DiagonalTorus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected

/-!
# First cohomology of the induced modules of `GLₙ`

Let `k` be a field of any characteristic, and let `B⁻` be the Borel subgroup of lower triangular
matrices of `GLₙ`, the weight parabolic of a strictly increasing ranking `w` of the indices. An
integer vector `d` gives the character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` and the induced module

`∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻}`.

This file shows that `H¹(GLₙ, ∇(d)) = 0` and `H¹(GLₙ, ∇(d) ⊗ ∇(e)) = 0` for all integer vectors `d`
and `e`. They follow from the theorems for a dynamic parabolic, applied to the cocharacter
`t ↦ diag(t ^ (1 - n), t ^ (3 - n), …, t ^ (n - 1))`: it defines `B⁻`, its centralizer is the
diagonal torus, and the permutation matrix which reverses the indices conjugates it to its opposite.

## Main results

* `TauCeti.GeneralLinear.isZero_cohomology_one_leftWeightSubcomodule_weightParabolicWeightGroupLike`:
  `H¹(GLₙ, ∇(d)) = 0`.
* `TauCeti.GeneralLinear.isZero_cohomology_one_tensor_leftWeightSubcomodule_weightParabolicWeightGroupLike`:
  `H¹(GLₙ, ∇(d) ⊗ ∇(e)) = 0`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Proposition II.4.13.
-/

public section

open CategoryTheory Limits TauCeti.Comodule TauCeti.Comodule.Cohomology TauCeti.Cocharacter

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- The increasing weights `1 - n, 3 - n, …, n - 1`. -/
private def symmetricWeights (n : ℕ) (i : Fin n) : ℤ := 2 * i + 1 - n

private theorem symmetricWeights_strictMono (n : ℕ) : StrictMono (symmetricWeights n) :=
  fun i j h ↦ by
    have : (i : ℕ) < j := h
    simp only [symmetricWeights]
    omega

private theorem conjCocharacter_symmetricWeights :
    (weightCocharacter (R := k) (symmetricWeights n)).conjCocharacter
      ((pointsMulEquiv (R := k) (A := k) n).symm (permutationGL Fin.revPerm)) =
        (weightCocharacter (symmetricWeights n)).oppositeCocharacter := by
  rw [conjCocharacter_weightCocharacter_permutationGL, oppositeCocharacter_weightCocharacter]
  congr 1
  funext i
  have : (i.rev : ℕ) = n - (i + 1) := Fin.val_rev i
  simp only [Function.comp_apply, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply,
    symmetricWeights, Pi.neg_apply]
  omega

private theorem parabolicDefiningHopfIdeal_symmetricWeights (hw : StrictMono w) :
    parabolicDefiningHopfIdeal (weightCocharacter (R := k) (symmetricWeights n)) =
      weightParabolicDefiningHopfIdeal k w := by
  rw [Dynamic.parabolicDefiningHopfIdeal_weightCocharacter]
  refine le_antisymm (weightParabolicDefiningHopfIdeal_mono k fun i j h ↦ ?_)
    (weightParabolicDefiningHopfIdeal_mono k fun i j h ↦ ?_)
  · exact hw ((symmetricWeights_strictMono n).lt_iff_lt.mp h)
  · exact symmetricWeights_strictMono n (hw.lt_iff_lt.mp h)

/-- **The first cohomology of an induced module of `GLₙ` vanishes**: `H¹(GLₙ, ∇(d)) = 0` over every
field, for every integer vector `d`. -/
theorem isZero_cohomology_one_leftWeightSubcomodule_weightParabolicWeightGroupLike
    (hw : StrictMono w) (d : Fin n → ℤ) :
    IsZero ((cohomologyFunctor.{u, u, u} k (coordinateHopfAlgebra k n) 1).obj
      (.of k _ ((weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom))) := by
  have h := (weightCocharacter (R := k)
    (symmetricWeights n)).isZero_cohomology_one_leftWeightSubcomodule_parabolic_of_conjCocharacter
      (isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter k
        (symmetricWeights_strictMono n).injective) (conjCocharacter_symmetricWeights k)
  rw [parabolicDefiningHopfIdeal_symmetricWeights k hw] at h
  rw [weightParabolicCoordinateMap_def]
  exact h _

/-- **The first cohomology of a tensor product of two induced modules of `GLₙ` vanishes**:
`H¹(GLₙ, ∇(d) ⊗ ∇(e)) = 0` over every field, for all integer vectors `d` and `e`. -/
theorem isZero_cohomology_one_tensor_leftWeightSubcomodule_weightParabolicWeightGroupLike
    (hw : StrictMono w) (d e : Fin n → ℤ) :
    IsZero ((cohomologyFunctor.{u, u, u} k (coordinateHopfAlgebra k n) 1).obj
      ((ComoduleCat.tensorLeftFunctor
        (.of k _ ((weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom))).obj
        (.of k _ ((weightParabolicWeightGroupLike k hw.injective e).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom)))) := by
  have h := (weightCocharacter (R := k)
    (symmetricWeights n)).isZero_cohomology_one_tensor_leftWeightSubcomodule_parabolic
      (isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter k
        (symmetricWeights_strictMono n).injective) (conjCocharacter_symmetricWeights k)
  rw [parabolicDefiningHopfIdeal_symmetricWeights k hw] at h
  rw [weightParabolicCoordinateMap_def]
  exact h _ _

end TauCeti.GeneralLinear
