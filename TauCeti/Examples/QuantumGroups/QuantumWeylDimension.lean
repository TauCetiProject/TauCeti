/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl
public import TauCeti.QuantumGroups.RootOfUnity.QuantumDimension.TypeATwo

import Mathlib.Tactic

/-!
# The quantum Weyl dimension below Sawin's bound: checks

This is the check from §0.4 of the roadmap QuantumGroupsAtRootsOfUnity, for `SL₃` at `ℓ = 2`, that
is at a parameter `q` with `q² = -1`. Here `ρ` lies on a wall of the level-`ℓ` affine Weyl group
`W_ℓ`, since `⟨ρ, θ^∨⟩ = 2 = ℓ` for the highest root `θ`. Nevertheless `d_0(q) = 1`, so `d_λ(q)` can
be nonzero for `λ + ρ` on a wall. The weight `(4, -2) = 0 + 2α₁` is the image of `0` under a
translation in `W_ℓ`, but `d_(4,-2)(q) = 2`, so `λ ↦ d_λ(q)` is not alternating under the dot action
of `W_ℓ`.

Since `[2]_q = 0`, the value `d_(4,-2)(q)` is computed from the Laurent polynomial
`d_(4,-2)(v) = -[5]_v (v² + v⁻²)`.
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

/-- If all roots have `d_β = 1`, as in type `A₂`, then the translation by `2β` lies in the level-`2`
affine Weyl group, for every root `β`. -/
example {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
    (hd : P.IsSymmetrizer fun _ ↦ 1) (i : ι) :
    AffineEquiv.constVAdd K M ((2 : K) • P.root i) ∈ (P.levelPairing hd 2).affineWeylGroup := by
  rw [constVAdd_mem_affineWeylGroup_levelPairing_iff]
  exact Submodule.subset_span ⟨i, by simp [rootLevel_def]⟩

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

/-- For `SL₃` at a unit `q` of a commutative ring with `q² = -1`, `d_0(q) = 1` and
`d_(4,-2)(q) = 2`. -/
theorem laurentEval_qWeylDimension {A : Type*} [CommRing A] {q : Aˣ} (hq : (q : A) ^ 2 = -1) :
    laurentEval (R := ℤ) q ((typeASimplyConnectedRootDatum 2).qWeylDimension
        (typeASimplyConnectedBase 2) (fun _ ↦ 1) 0) = 1 ∧
      laurentEval (R := ℤ) q ((typeASimplyConnectedRootDatum 2).qWeylDimension
        (typeASimplyConnectedBase 2) (fun _ ↦ 1) ![4, -2]) = 2 := by
  have h2 : q ^ 2 = -1 := Units.ext (by simpa using hq)
  have hz (n : ℤ) : q ^ (2 * n) = (-1) ^ n := by rw [zpow_mul, zpow_ofNat, h2]
  have h5 : laurentQuantumInteger 5 =
      T (2 * -2) + T (2 * -1) + T (2 * 0) + T (2 * 1) + T (2 * 2) := by
    rw [show (5 : ℤ) = (5 : ℕ) by norm_num, laurentQuantumInteger_natCast_eq_sum]
    simp [Finset.sum_range_succ]
  refine ⟨by simp, ?_⟩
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
  rw [(laurentEval_qWeylDimension hq).1, (laurentEval_qWeylDimension hq).2]
  norm_num

end TauCeti.QuantumWeylDimensionChecks
