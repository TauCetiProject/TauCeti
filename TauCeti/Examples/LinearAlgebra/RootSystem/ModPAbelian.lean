/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.Type

/-!
# The dominance test in types `C₃`, `D₄^ℍ` and `B₃`

`TauCeti.ModPAbelianType.nonneg_of_forall_mem_testNodes` decides the coroot order below a coweight
of mod `p` abelian type at a few test nodes. The first two examples show that the test node in type
`C₃` cannot be replaced by the other two nodes, and that none of the three test nodes in type `D₄^ℍ`
can be omitted. The third shows that the two coweights must lie in the same coset of the coroot
lattice. In the first two, `x` lists the coefficients of a difference `μ - ν` in the simple coroots,
where `μ` is of mod `p` abelian type and `ν` is dominant.

* In type `C₃`, take `μ = 2ϖ₃^∨` and `ν = 2ϖ₁^∨`. Then `μ - ν = α₃^∨ - α₁^∨`, that is
  `x = (-1, 0, 1)`, so `ν ≤ μ` fails. The test node `1` detects this, and the nodes `2` and `3` do
  not.
* In type `D₄^ℍ`, take `μ = 2ϖ₄^∨`. For `ν = 2ϖ₃^∨` the difference is `α₄^∨ - α₃^∨`, and only the
  test node `3` detects that `ν ≤ μ` fails. For `ν = 2ϖ₁^∨` it is `α₄^∨ - α₁^∨`, and only the test
  node `1` does. For `μ = 2ϖ₃^∨` and `ν = 2ϖ₄^∨` it is `α₃^∨ - α₄^∨`, and only the test node `4`
  does. With the indices of Lean, explained below, these differences are `x = (1, -1, 0, 0)`,
  `(1, 0, 0, -1)` and `(-1, 1, 0, 0)`.
* In type `B₃`, take `μ = ϖ₁^∨` and `ν = 0`. The difference is `α₁^∨ + α₂^∨ + ½ α₃^∨`, which is not
  an integral combination of simple coroots, although it pairs nonnegatively with every fundamental
  weight. The test is therefore only valid within a coset of the coroot lattice.

In type `D` the nodes are numbered as in Mathlib's `CartanMatrix.D`, so Bourbaki's nodes `1`, `2`,
`3`, `4` have the indices `3`, `2`, `1`, `0`.
-/

public section

open Matrix

namespace TauCeti.Examples

open ModPAbelianType

/-- **In type `C₃` the test node is the first one.** The vector `(-1, 0, 1)` satisfies the
hypothesis of the test outside the node of the family, and it is negative exactly at the test
node. -/
theorem typeC_three_test :
    (∀ i ∉ (C 3).cocharacterNodes, ((C 3).dynkinType.cartanMatrix *ᵥ ![-1, 0, 1]) i ≤ 0) ∧
      ∀ i, (![-1, 0, 1] : Fin 3 → ℤ) i < 0 ↔ i ∈ (C 3).testNodes := by
  have key : ∀ i : Fin 3, ¬(i : ℕ) + 1 = 3 → (CartanMatrix.C 3 *ᵥ ![-1, 0, 1]) i ≤ 0 := by decide
  have key' : ∀ i : Fin 3, (![-1, 0, 1] : Fin 3 → ℤ) i < 0 ↔ (i : ℕ) = 0 := by decide
  refine ⟨fun i hi ↦ ?_, fun i ↦ (key' i).trans mem_testNodes_C.symm⟩
  simp only [dynkinType_C, DynkinType.cartanMatrix_C]
  exact key i (mem_cocharacterNodes_C.not.mp hi)

/-- **In type `D₄^ℍ` none of the three test nodes can be omitted.** For each test node there is a
vector that satisfies the hypothesis of the test outside the nodes of the family and is negative at
that node only. -/
theorem typeDH_four_test (i : Fin 4) (hi : i ∈ (DH 4).testNodes) :
    ∃ x : Fin 4 → ℤ,
      (∀ j ∉ (DH 4).cocharacterNodes, ((DH 4).dynkinType.cartanMatrix *ᵥ x) j ≤ 0) ∧
        ∀ j, x j < 0 ↔ j = i := by
  have key : ∀ i : Fin 4, (i : ℕ) < 2 ∨ (i : ℕ) + 1 = 4 →
      ∃ x ∈ ({![-1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 0, -1]} : Finset (Fin 4 → ℤ)),
        (∀ j : Fin 4, ¬(j : ℕ) < 2 → (CartanMatrix.D 4 *ᵥ x) j ≤ 0) ∧ ∀ j, x j < 0 ↔ j = i := by
    decide
  obtain ⟨x, -, hx, hxi⟩ := key i (mem_testNodes_DH.mp hi)
  refine ⟨x, fun j hj ↦ ?_, hxi⟩
  simp only [dynkinType_DH, DynkinType.cartanMatrix_D]
  exact hx j (mem_cocharacterNodes_DH.not.mp hj)

/-- **In type `B₃` the coweight `ϖ₁^∨` is not in the coroot lattice**: no integral combination of
the simple coroots pairs to `1` with the first simple root and to `0` with the other two. -/
theorem typeB_three_cartanMatrix_mulVec_ne (x : Fin 3 → ℤ) :
    (B 3).dynkinType.cartanMatrix *ᵥ x ≠ ![1, 0, 0] := by
  intro h
  simp only [dynkinType_B, DynkinType.cartanMatrix_B] at h
  have row (i : Fin 3) : (CartanMatrix.B 3 *ᵥ x) i = (![1, 0, 0] : Fin 3 → ℤ) i := congrFun h i
  have h0 := row 0
  have h1 := row 1
  have h2 := row 2
  simp [CartanMatrix.B, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  omega

end TauCeti.Examples
