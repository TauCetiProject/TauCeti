/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.RankTwo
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
  have hne (i : Fin 2) : typeASimpleIndex 2 i ≠ typeA2HighestRootIndex := fun h ↦ by
    have h' := congrFun (congrArg (typeASimplyConnectedRootDatum 2).root h) i
    rw [root_typeA2HighestRootIndex, root_typeASimpleIndex, root_typeASimpleIndex,
      root_typeASimpleIndex] at h'
    fin_cases i <;> simp [CartanMatrix.A] at h'
  have h01 : typeASimpleIndex 2 0 ≠ typeASimpleIndex 2 1 :=
    typeASimpleIndex_injective.ne (by decide)
  have hsimple (i : Fin 2) : (typeASimplyConnectedRootDatum 2).shiftedPairing
      (typeASimplyConnectedBase 2) (fun _ ↦ 1) ![a, b] (typeASimpleIndex 2 i) = ![a, b] i + 1 := by
    have hh : (typeASimplyConnectedBase 2).flip.height (typeASimpleIndex 2 i) = 1 := by
      apply (typeASimplyConnectedBase 2).flip.height_one_of_mem_support
      rw [RootPairing.Base.flip_support]
      exact Finset.mem_coe.mpr (by
        rw [mem_typeASimplyConnectedBase_support, typeASimpleIndex_val]
        exact i.isLt)
    rw [shiftedPairing_def, hh, RootPairing.coroot', LinearMap.flip_apply,
      coroot_typeASimpleIndex, toLinearMap_typeASimplyConnectedRootDatum]
    simp
  have hhigh : (typeASimplyConnectedRootDatum 2).shiftedPairing
      (typeASimplyConnectedBase 2) (fun _ ↦ 1) ![a, b] typeA2HighestRootIndex = a + b + 2 := by
    rw [shiftedPairing_def, height_flip_typeA2HighestRootIndex, RootPairing.coroot',
      LinearMap.flip_apply, pairing_typeA2HighestRootIndex]
    simp
  rw [qWeylNumerator_def, posRootsFinset_typeA_two, Finset.prod_insert (by simp [h01, hne]),
    Finset.prod_insert (by simp [hne]), Finset.prod_singleton, hsimple, hsimple, hhigh, mul_assoc]
  rfl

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

end TauCeti.DynkinType
