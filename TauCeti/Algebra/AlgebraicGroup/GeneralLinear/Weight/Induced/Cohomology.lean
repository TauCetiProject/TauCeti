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
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Cohomology.Induced
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.DiagonalTorus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected

/-!
# First cohomology of the induced modules of `GLₙ`

Let `k` be a field of any characteristic, and let `B⁻` be the weight parabolic of an injective
ranking `w` of the indices of `GLₙ`. It is the lower triangular Borel when `w` is strictly
increasing. An integer vector `d` gives the character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` and the
induced module

`∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻}`.

This file shows that `H¹(GLₙ, ∇(d)) = 0` and `H¹(GLₙ, ∇(d) ⊗ ∇(e)) = 0` for all integer vectors `d`
and `e`. They follow from the theorems for a dynamic parabolic, applied to the cocharacter
`t ↦ diag(t ^ (1 - n), t ^ (3 - n), …, t ^ (n - 1))` written in the order given
by `w`. It defines `B⁻`, its centralizer is the diagonal torus, and the permutation reversing that
order conjugates it to its opposite.

## Main results

*
  `TauCeti.GeneralLinear.isZero_cohomology_one_leftWeightSubcomodule_weightParabolicWeightGroupLike`:
  `H¹(GLₙ, ∇(d)) = 0`.
*
  `TauCeti.GeneralLinear.isZero_cohomology_one_tensor_leftWeightSubcomodule_weightParabolicWeightGroupLike`:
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

/-- The symmetric weights assigned to indices in increasing order of their rank. -/
private noncomputable def rankedSymmetricWeights (w : Fin n → α) : Fin n → ℤ :=
  symmetricWeights n ∘ (Tuple.sort w).symm

private theorem conjCocharacter_symmetricWeights (w : Fin n → α) :
    (weightCocharacter (R := k) (rankedSymmetricWeights w)).conjCocharacter
      ((pointsMulEquiv (R := k) (A := k) n).symm
        (permutationGL (((Tuple.sort w).symm.trans Fin.revPerm).trans (Tuple.sort w)))) =
      (weightCocharacter (rankedSymmetricWeights w)).oppositeCocharacter := by
  rw [pointsMulEquiv_symm_apply, conjCocharacter_weightCocharacter_permutationGL,
    oppositeCocharacter_weightCocharacter]
  congr 1
  funext i
  simp only [rankedSymmetricWeights, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_trans,
    Equiv.trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, Pi.neg_apply]
  have := Fin.val_rev ((Tuple.sort w).symm i)
  simp only [symmetricWeights]
  omega

private theorem parabolicDefiningHopfIdeal_symmetricWeights (hw : Function.Injective w) :
    parabolicDefiningHopfIdeal (weightCocharacter (R := k) (rankedSymmetricWeights w)) =
      weightParabolicDefiningHopfIdeal k w := by
  have hs : StrictMono (w ∘ Tuple.sort w) :=
    (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
  have hlt (i j : Fin n) : rankedSymmetricWeights w i < rankedSymmetricWeights w j ↔
      w i < w j := by
    rw [rankedSymmetricWeights, Function.comp_apply, Function.comp_apply,
      (symmetricWeights_strictMono n).lt_iff_lt, ← hs.lt_iff_lt]
    simp
  rw [Dynamic.parabolicDefiningHopfIdeal_weightCocharacter]
  exact le_antisymm (weightParabolicDefiningHopfIdeal_mono k fun i j ↦ (hlt i j).mp)
    (weightParabolicDefiningHopfIdeal_mono k fun i j ↦ (hlt i j).mpr)

/-- **The first cohomology of an induced module of `GLₙ` vanishes**: `H¹(GLₙ, ∇(d)) = 0` over every
field, for every integer vector `d`. -/
theorem isZero_cohomology_one_leftWeightSubcomodule_weightParabolicWeightGroupLike
    (hw : Function.Injective w) (d : Fin n → ℤ) :
    IsZero ((cohomologyFunctor.{u, u, u} k (coordinateHopfAlgebra k n) 1).obj
      (.of k _ ((weightParabolicWeightGroupLike k hw d).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom))) := by
  have h := BialgHom.isZero_cohomology_one_leftWeightSubcomodule_parabolic_of_conjCocharacter
      (weightCocharacter (R := k) (rankedSymmetricWeights w))
      (isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter k
        ((symmetricWeights_strictMono n).injective.comp (Tuple.sort w).symm.injective))
      (conjCocharacter_symmetricWeights k w)
  rw [parabolicDefiningHopfIdeal_symmetricWeights k hw] at h
  rw [weightParabolicCoordinateMap_def, CommHopfAlgCat.hom_mkQuotient]
  exact h _

/-- **The first cohomology of a tensor product of two induced modules of `GLₙ` vanishes**:
`H¹(GLₙ, ∇(d) ⊗ ∇(e)) = 0` over every field, for all integer vectors `d` and `e`. -/
theorem isZero_cohomology_one_tensor_leftWeightSubcomodule_weightParabolicWeightGroupLike
    (hw : Function.Injective w) (d e : Fin n → ℤ) :
    IsZero ((cohomologyFunctor.{u, u, u} k (coordinateHopfAlgebra k n) 1).obj
      ((ComoduleCat.tensorLeftFunctor
        (.of k _ ((weightParabolicWeightGroupLike k hw d).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom))).obj
        (.of k _ ((weightParabolicWeightGroupLike k hw e).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom)))) := by
  have h := (weightCocharacter (R := k)
    (rankedSymmetricWeights w)).isZero_cohomology_one_tensor_leftWeightSubcomodule_parabolic
      (isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter k
        ((symmetricWeights_strictMono n).injective.comp (Tuple.sort w).symm.injective))
      (conjCocharacter_symmetricWeights k w)
  rw [parabolicDefiningHopfIdeal_symmetricWeights k hw] at h
  rw [weightParabolicCoordinateMap_def, CommHopfAlgCat.hom_mkQuotient]
  exact h _ _

end TauCeti.GeneralLinear
