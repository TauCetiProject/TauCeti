/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Symmetrizer
public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
public import TauCeti.QuantumGroups.RootOfUnity.QuantumDimension.TypeATwo

import Mathlib.Tactic

/-!
# The quantum Weyl dimension below Sawin's bound: checks

Let `d_λ(q)` be the quantum Weyl dimension, and let `ℓ` be the order of `q²` (Sawin's `l′`). Sawin's
Lemma 9(a) is the statement that, for dominant weights, `λ ↦ d_λ(q)` is alternating under the dot
action of a group `W†` that contains the level-`ℓ` affine Weyl group `W_ℓ`, and that `d_λ(q) = 0` if
and only if `λ` has a nontrivial stabilizer in `W†`. In particular `λ ↦ d_λ(q)` is alternating under
`W_ℓ`, and `d_λ(q) = 0` when `λ + ρ` lies on a wall of `W_ℓ`. For a simply-laced type its proof
divides by the denominators `[⟨ρ, β^∨⟩]_q`. They are nonzero under the bound of Sawin's Theorem 2,
which for a simply-laced type is `ℓ ≥ h^∨`, the dual Coxeter number.

This file shows that the bound is needed, for `SL₃` at `ℓ = 2`, that is at a parameter `q` with
`q² = -1`. Here `h^∨ = 3`, and the denominator `[2]_q` vanishes.

* The weight `0 + ρ = ρ` lies on a wall, since `⟨ρ, θ^∨⟩ = 2 = ℓ` for the highest root `θ`, but
  `d_0(q) = 1`.
* The weight `(4, -2) = 0 + 2α₁`, which is not dominant, is the image of `0` under a translation in
  `W_ℓ`, which has sign `1`, but `d_(4,-2)(q) = 2`.

Since `[2]_q = 0`, the value `d_(4,-2)(q)` is computed from the Laurent polynomial
`d_(4,-2)(v) = -[5]_v (v² + v⁻²)`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006). The numbers Theorem 2 and Lemma 9 are those of arXiv:math/0308281v2.
-/

public section

open LaurentPolynomial RootPairing TauCeti.DynkinType

namespace TauCeti.QuantumWeylDimensionChecks

/-- In type `A₂`, `⟨ρ, θ^∨⟩ = 2` for the highest root `θ`, so `ρ` lies on a wall for `ℓ = 2`. -/
example : (typeASimplyConnectedBase 2).flip.height typeA2HighestRootIndex = 2 :=
  height_flip_typeA2HighestRootIndex

/-- In type `A₂`, `(4, -2) = 0 + 2α₁`. -/
example : (![4, -2] : Fin 2 → ℤ) =
    0 + 2 • (typeASimplyConnectedRootDatum 2).root (typeASimpleIndex 2 0) := by
  rw [root_typeASimpleIndex]
  ext i
  fin_cases i <;> simp [CartanMatrix.A]

/-- In the rational root system of type `A₂`, where all `d_β` are `1`, the translation by the weight
`(4, -2) = 2α₁` lies in the level-`2` affine Weyl group. -/
example (ht : (DynkinType.A 2).Valid) :
    AffineEquiv.constVAdd ℚ (Fin (DynkinType.A 2).rank → ℚ)
        (fun k ↦ ((![4, -2] : Fin 2 → ℤ) k : ℚ)) ∈
      (((DynkinType.A 2).rationalRootSystem ht).levelPairing
        (isSymmetrizer_one_rationalRootSystem (.A 2) ht (isSimplyLaced_A 2))
        2).affineWeylGroup := by
  refine (constVAdd_mem_affineWeylGroup_levelPairing_iff ..).mpr
    (Submodule.subset_span ⟨(DynkinType.A 2).simpleIndex ht (0 : Fin 2), funext fun k ↦ ?_⟩)
  have h : ((DynkinType.A 2).rationalRootSystem ht).root
      ((DynkinType.A 2).simpleIndex ht (0 : Fin 2)) k = (CartanMatrix.A 2 0 k : ℚ) := by
    refine (root_rationalRootSystem ..).trans (congrArg Int.cast ?_)
    exact (congrFun (root_simpleIndex (DynkinType.A 2) ht (0 : Fin 2)) k).trans
      (by rw [cartanMatrix_A])
  have hl : rootLevel (fun _ : Fin (DynkinType.A 2).numRoots ↦ 1) 2
      ((DynkinType.A 2).simpleIndex ht (0 : Fin 2)) = 2 := by simp [rootLevel_def]
  have h2 : ∀ k : Fin 2, ((2 : ℕ) : ℚ) * CartanMatrix.A 2 0 k = (![4, -2] : Fin 2 → ℤ) k := by
    intro k
    fin_cases k <;> norm_num [CartanMatrix.A]
  simp only [Pi.smul_apply, smul_eq_mul, hl, h]
  exact h2 k

/-- In type `A₂`, `d_(4,-2)(v) = -[5]_v (v² + v⁻²)`. -/
theorem qWeylDimension_four_neg_two :
    (typeASimplyConnectedRootDatum 2).qWeylDimension (typeASimplyConnectedBase 2) (fun _ ↦ 1)
        ![4, -2] = -(laurentQuantumInteger 5 * (T 2 + T (-2))) := by
  have h4 : laurentQuantumInteger 4 = (T 2 + T (-2)) * laurentQuantumInteger 2 := by
    rw [show (4 : ℤ) = 2 + 2 by norm_num, laurentQuantumInteger_add]
    ring
  rw [qWeylDimension_typeA_two_eq_iff, show (4 : ℤ) + -2 + 2 = 4 by norm_num,
    show (-2 : ℤ) + 1 = -1 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num, h4,
    laurentQuantumInteger_neg, laurentQuantumInteger_one]
  ring

/-- For `SL₃` at any unit `q` of a commutative ring, `d_0(q) = 1`. -/
theorem laurentEval_qWeylDimension_zero {A : Type*} [CommRing A] (q : Aˣ) :
    laurentEval (R := ℤ) q ((typeASimplyConnectedRootDatum 2).qWeylDimension
      (typeASimplyConnectedBase 2) (fun _ ↦ 1) 0) = 1 := by
  rw [qWeylDimension_zero, map_one]

/-- For `SL₃` at a unit `q` of a commutative ring with `q² = -1`, `d_(4,-2)(q) = 2`. -/
theorem laurentEval_qWeylDimension_four_neg_two_of_sq_eq_neg_one {A : Type*} [CommRing A] {q : Aˣ}
    (hq : (q : A) ^ 2 = -1) :
    laurentEval (R := ℤ) q ((typeASimplyConnectedRootDatum 2).qWeylDimension
      (typeASimplyConnectedBase 2) (fun _ ↦ 1) ![4, -2]) = 2 := by
  have h2 : q ^ 2 = -1 := Units.ext (by simpa using hq)
  have hz (n : ℤ) : q ^ (2 * n) = (-1) ^ n := by rw [zpow_mul, zpow_ofNat, h2]
  have h5 : laurentQuantumInteger 5 =
      T (2 * -2) + T (2 * -1) + T (2 * 0) + T (2 * 1) + T (2 * 2) := by
    rw [show (5 : ℤ) = (5 : ℕ) by norm_num, laurentQuantumInteger_natCast_eq_sum]
    simp [Finset.sum_range_succ]
  rw [qWeylDimension_four_neg_two, h5, show (T 2 : ℤ[T;T⁻¹]) = T (2 * 1) by norm_num,
    show (T (-2) : ℤ[T;T⁻¹]) = T (2 * -1) by norm_num]
  simp only [map_neg, map_mul, map_add, laurentEval_T, hz]
  norm_num [zpow_neg]

/-- For `SL₃` at a complex number `q` with `q² = -1`, the quantum Weyl dimension takes different
values at `0` and at `0 + 2α₁`. -/
example {q : ℂˣ} (hq : (q : ℂ) ^ 2 = -1) :
    laurentEval (R := ℤ) q ((typeASimplyConnectedRootDatum 2).qWeylDimension
        (typeASimplyConnectedBase 2) (fun _ ↦ 1) ![4, -2]) ≠
      laurentEval (R := ℤ) q ((typeASimplyConnectedRootDatum 2).qWeylDimension
        (typeASimplyConnectedBase 2) (fun _ ↦ 1) 0) := by
  rw [laurentEval_qWeylDimension_zero, laurentEval_qWeylDimension_four_neg_two_of_sq_eq_neg_one hq]
  norm_num

end TauCeti.QuantumWeylDimensionChecks
