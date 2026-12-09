/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.Abelian
public import TauCeti.Algebra.Lie.Presentation.Serre
import Mathlib.Algebra.Lie.Derivation.BaseChange
import Mathlib.Algebra.Lie.Loop
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.MonoidAlgebra.WeightDerivation

/-!
# Diagonal derivations of the Serre presentation

The relations in `Matrix.ToLieAlgebra K A` are homogeneous for the free abelian group on the
simple indices, with `Hᵢ` in degree zero and `Eᵢ`, `Fᵢ` in opposite degrees. Consequently any
choice of scalars on the simple indices acts by a derivation killing the `Hᵢ` and acting on the
`Eᵢ` and `Fᵢ` by the chosen scalars and their negatives. These derivations commute. They allow
the complementary Cartan directions of a Kac–Moody realization to act on the derived algebra.

The construction uses a Lie homomorphism into Mathlib's `LieAlgebra.loopAlgebra`, as in the
principal grading in `TauCeti/Algebra/Lie/KacMoody/Triangular.lean`. It applies
`AddMonoidAlgebra.weightDerivation` on the monoid-algebra factor and then specializes all
monomials to one.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.3.
-/

public section

open LieAlgebra
open scoped TensorProduct

namespace TauCeti

variable {I K : Type*} [CommRing K]

private noncomputable def serreDegree (i : I) : I →₀ ℤ := Finsupp.single i 1

private noncomputable def serreWeight (c : I → K) : (I →₀ ℤ) →+ K :=
  Finsupp.liftAddHom fun i => zmultiplesHom K (c i)

@[simp] private theorem serreWeight_serreDegree (c : I → K) (i : I) :
    serreWeight c (serreDegree i) = c i := by
  simp [serreWeight, serreDegree]

variable [DecidableEq I] (A : Matrix I I ℤ)

local notation "S" => Matrix.ToLieAlgebra K A

private theorem serreLoopRelations :
    IsSerreSystem K A
      (fun i => AddMonoidAlgebra.single (0 : I →₀ ℤ) (1 : K) ⊗ₜ[K] serreH K A i)
      (fun i => AddMonoidAlgebra.single (serreDegree i) (1 : K) ⊗ₜ[K] serreE K A i)
      (fun i => AddMonoidAlgebra.single (-serreDegree i) (1 : K) ⊗ₜ[K] serreF K A i) where
  lie_H_H i j := by simp [ExtendScalars.bracket_tmul, lie_serreH_serreH]
  lie_E_F_self i := by
    simp [ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, lie_serreE_serreF_self]
  lie_E_F_of_ne i j hij := by
    simp [ExtendScalars.bracket_tmul, lie_serreE_serreF_of_ne K A hij]
  lie_H_E i j := by
    simp [ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, lie_serreH_serreE,
      ← Int.cast_smul_eq_zsmul K, TensorProduct.tmul_smul]
  lie_H_F i j := by
    simp [ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, lie_serreH_serreF,
      ← Int.cast_smul_eq_zsmul K, TensorProduct.tmul_smul, TensorProduct.tmul_neg]
  ad_pow_lie_E_E i j := by
    rw [ExtendScalars.bracket_tmul, ExtendScalars.ad_pow_tmul, ad_pow_lie_serreE_serreE,
      TensorProduct.tmul_zero]
  ad_pow_lie_F_F i j := by
    rw [ExtendScalars.bracket_tmul, ExtendScalars.ad_pow_tmul, ad_pow_lie_serreF_serreF,
      TensorProduct.tmul_zero]

private noncomputable def serreLoop :
    S →ₗ⁅K⁆ LieAlgebra.loopAlgebra K (I →₀ ℤ) S :=
  serreLift (serreLoopRelations (K := K) A)

private noncomputable def serreLoopAugmentation :
    LieAlgebra.loopAlgebra K (I →₀ ℤ) S →ₗ⁅K⁆ S :=
  ((LieHom.id : S →ₗ⁅K⁆ S).liftBaseChange K).comp
    (ExtendScalars.map (AddMonoidAlgebra.lift K K (I →₀ ℤ) 1) LieHom.id)

@[simp] private theorem serreLoopAugmentation_single_tmul (d : I →₀ ℤ) (a : K) (x : S) :
    serreLoopAugmentation A (AddMonoidAlgebra.single d a ⊗ₜ[K] x) = a • x := by
  simp [serreLoopAugmentation]

private theorem serreLoopAugmentation_comp :
    (serreLoopAugmentation (K := K) A).comp (serreLoop A) = LieHom.id := by
  apply serre_hom_ext <;> intro i <;> simp [serreLoop]

/-- The diagonal derivation of the Serre presentation with eigenvalues `c i` on `Eᵢ` and
`-c i` on `Fᵢ`. Every `Hᵢ` is killed. -/
noncomputable def serreWeightDerivation (c : I → K) : LieDerivation K S S where
  toLinearMap := (serreLoopAugmentation A).toLinearMap ∘ₗ
    ((Lie.Derivation.ofDerivation S
      (AddMonoidAlgebra.weightDerivation (serreWeight c))).toLinearMap ∘ₗ (serreLoop A).toLinearMap)
  leibniz' x y := by
    have h (z : S) : serreLoopAugmentation A (serreLoop A z) = z :=
      DFunLike.congr_fun (serreLoopAugmentation_comp A) z
    simp only [LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap,
      LieDerivation.coeFn_coe, LieHom.map_lie, LieDerivation.apply_lie_eq_sub, map_sub, h]

/-- Every diagonal derivation kills the Cartan generators. -/
@[simp] theorem serreWeightDerivation_serreH (c : I → K) (i : I) :
    serreWeightDerivation A c (serreH K A i) = 0 := by
  simp [serreWeightDerivation, serreLoop]

/-- The raising generator at `i` has eigenvalue `c i` for the diagonal derivation. -/
@[simp] theorem serreWeightDerivation_serreE (c : I → K) (i : I) :
    serreWeightDerivation A c (serreE K A i) = c i • serreE K A i := by
  simp [serreWeightDerivation, serreLoop]

/-- The lowering generator at `i` has eigenvalue `-c i` for the diagonal derivation. -/
@[simp] theorem serreWeightDerivation_serreF (c : I → K) (i : I) :
    serreWeightDerivation A c (serreF K A i) = (-c i) • serreF K A i := by
  simp [serreWeightDerivation, serreLoop, TensorProduct.neg_tmul]

/-- Derivations out of the Serre presentation are determined by the simple raising and lowering
generators. -/
theorem serre_derivation_ext {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M]
    [LieModule K S M] {D E : LieDerivation K S M}
    (hE : ∀ i, D (serreE K A i) = E (serreE K A i))
    (hF : ∀ i, D (serreF K A i) = E (serreF K A i)) : D = E := by
  apply LieDerivation.ext_of_lieSpan_eq_top _ (lieSpan_serreE_union_serreF_eq_top K A)
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hE i
  · exact hF i

/-- The diagonal derivations form an abelian action of the space of simple-index scalars on
the Serre presentation. -/
noncomputable def serreWeightDerivationHom :
    AbelianLieAlgebra (I → K) →ₗ⁅K⁆ LieDerivation K S S where
  toFun c := serreWeightDerivation A (AbelianLieAlgebra.equiv K _ c)
  map_add' x y := by
    apply serre_derivation_ext A <;> intro i <;> simp [add_smul, add_comm]
  map_smul' a x := by
    apply serre_derivation_ext A <;> intro i <;> simp [smul_smul]
  map_lie' {x y} := by
    apply serre_derivation_ext A <;> intro i <;>
      simp [trivial_lie_zero, smul_smul, mul_comm]

/-- Evaluating the abelian action gives the diagonal derivation for the underlying scalars. -/
@[simp] theorem serreWeightDerivationHom_apply (c : AbelianLieAlgebra (I → K)) :
    serreWeightDerivationHom A c = serreWeightDerivation A (AbelianLieAlgebra.equiv K _ c) :=
  (rfl)

end TauCeti
