/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.RankTwo
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
public import TauCeti.QuantumGroups.RootOfUnity.QuantumDimension

import Mathlib.Tactic

/-!
# The quantum Weyl dimension in type A₂

For the pinned simply connected root datum of type `A₂` and the weight `λ` with fundamental-weight
coordinates `(a, b)`, the quantum Weyl dimension formula reads

`d_λ(v) [2]_v = [a + 1]_v [b + 1]_v [a + b + 2]_v`.

It determines the Laurent polynomial `d_λ(v)`, but not directly its value at a parameter `q` with
`[2]_q = 0`: there one has to divide in `ℤ[v, v⁻¹]` first and evaluate afterwards.

## Main results

* `TauCeti.DynkinType.qWeylNumerator_typeA_two`: the numerator
  `[a + 1]_v [b + 1]_v [a + b + 2]_v`.
* `TauCeti.DynkinType.qWeylDimension_typeA_two_mul`: the quantum Weyl dimension formula in type
  `A₂`.
* `TauCeti.DynkinType.qWeylDimension_typeA_two_eq_iff`: `d_λ(v)` is the only Laurent polynomial
  satisfying it.
* `TauCeti.DynkinType.isSymmetrizer_one_rationalRootSystem_A`: the constant family `1` is a
  symmetrizer of the rational root system of type `Aₙ`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §24.3, for the formula
  at `v = 1`.
-/

public section

open LaurentPolynomial RootPairing

namespace TauCeti.DynkinType

/-- The invariant form on the weights of type `A₂` for which the roots have square length `2`: its
matrix in the fundamental weights is `1/3 [[2, 1], [1, 2]]`. -/
private theorem exists_form_typeA_two : ∃ B : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ,
    (∀ x y, B x y = B y x) ∧ ∀ i x, B ((typeASimplyConnectedRootDatum 2).root i) x =
      ((1 : ℕ) : ℚ) * (typeASimplyConnectedRootDatum 2).coroot' i x := by
  refine ⟨LinearMap.mk₂ ℤ (fun x y ↦
      (2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 : ℚ) / 3)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring), fun x y ↦ ?_, fun i x ↦ ?_⟩
  · simp only [LinearMap.mk₂_apply]
    ring
  · obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := (typeAIndexEquiv 2).surjective i
    rw [LinearMap.mk₂_apply, root_typeAIndexEquiv, root_typeAIndexEquiv, RootPairing.coroot',
      LinearMap.flip_apply, toLinearMap_typeASimplyConnectedRootDatum,
      dotProduct, Fin.sum_univ_two, coroot_typeAIndexEquiv, coroot_typeAIndexEquiv]
    fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> ring

/-- **The numerator of the quantum Weyl dimension formula in type `A₂`** at the weight with
fundamental-weight coordinates `(a, b)` is `[a + 1]_v [b + 1]_v [a + b + 2]_v`. -/
theorem qWeylNumerator_typeA_two (a b : ℤ) :
    (typeASimplyConnectedRootDatum 2).qWeylNumerator (typeASimplyConnectedBase 2) (fun _ ↦ 1)
        ![a, b] =
      laurentQuantumInteger (a + 1) * laurentQuantumInteger (b + 1) *
        laurentQuantumInteger (a + b + 2) := by
  rw [qWeylNumerator_def, prod_posRootsFinset_typeA_two]
  simp only [shiftedPairing_def, RootPairing.coroot', LinearMap.flip_apply,
    pairing_typeASimpleIndex_two, pairing_typeA2HighestRootIndex, height_flip_typeASimpleIndex_two,
    height_flip_typeA2HighestRootIndex, Nat.cast_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- **The quantum Weyl dimension formula in type `A₂`**: for the weight `λ` with fundamental-weight
coordinates `(a, b)`, `d_λ(v) [2]_v = [a + 1]_v [b + 1]_v [a + b + 2]_v` in `ℤ[v, v⁻¹]`. -/
theorem qWeylDimension_typeA_two_mul (a b : ℤ) :
    (typeASimplyConnectedRootDatum 2).qWeylDimension (typeASimplyConnectedBase 2) (fun _ ↦ 1)
        ![a, b] * laurentQuantumInteger 2 =
      laurentQuantumInteger (a + 1) * laurentQuantumInteger (b + 1) *
        laurentQuantumInteger (a + b + 2) := by
  obtain ⟨B, hsymm, hB⟩ := exists_form_typeA_two
  have h := qWeylDimension_mul_qWeylNumerator_zero _ (typeASimplyConnectedBase 2) hsymm hB ![a, b]
  have h0 := qWeylNumerator_typeA_two 0 0
  rw [show (![0, 0] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> rfl] at h0
  rw [h0, qWeylNumerator_typeA_two] at h
  simpa using h

/-- In type `A₂`, the quantum Weyl dimension of the weight with fundamental-weight coordinates
`(a, b)` is the only Laurent polynomial `p` with `p [2]_v = [a + 1]_v [b + 1]_v [a + b + 2]_v`. -/
theorem qWeylDimension_typeA_two_eq_iff {a b : ℤ} {p : ℤ[T;T⁻¹]} :
    (typeASimplyConnectedRootDatum 2).qWeylDimension (typeASimplyConnectedBase 2) (fun _ ↦ 1)
        ![a, b] = p ↔
      p * laurentQuantumInteger 2 = laurentQuantumInteger (a + 1) * laurentQuantumInteger (b + 1) *
        laurentQuantumInteger (a + b + 2) := by
  have h2 : laurentQuantumInteger 2 ≠ 0 := fun h ↦ by
    simpa using congrArg (laurentEval (1 : ℤˣ)) h
  rw [← qWeylDimension_typeA_two_mul, mul_left_inj' h2, eq_comm]

/-- In the rational root system of type `Aₙ`, all roots have the same length, so the constant family
`1` is a symmetrizer. -/
theorem isSymmetrizer_one_rationalRootSystem_A (n : ℕ) (ht : (DynkinType.A n).Valid) :
    ((DynkinType.A n).rationalRootSystem ht).IsSymmetrizer fun _ ↦ 1 where
  pos _ := one_pos
  mul_pairingIn i j := by
    have h : ∀ i j, ((DynkinType.A n).simplyConnectedRootDatum ht).pairing i j =
        ((DynkinType.A n).simplyConnectedRootDatum ht).pairing j i := by
      dsimp only [DynkinType.rank, DynkinType.numRoots]
      rw [simplyConnectedRootDatum_A]
      exact pairing_typeASimplyConnectedRootDatum_comm
    rw [pairingIn_rationalRootSystem, pairingIn_rationalRootSystem]
    congr 1
    apply FaithfulSMul.algebraMap_injective ℤ ℤ
    rw [RootPairing.algebraMap_pairingIn, RootPairing.algebraMap_pairingIn, h]

end TauCeti.DynkinType
