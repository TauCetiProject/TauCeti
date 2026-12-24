/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.ChevalleyCommutator
public import TauCeti.LinearAlgebra.RootSystem.Finite.RootSumCase
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain

/-!
# The Chevalley commutator formula in types A₂ and B₂ and for GL₂

The commutator formula for a root pairing with a table, for three root data and an arbitrary table
and representation:

* for the two simple roots of type `A₂` the commutator is the one element
  `x_{α+β}(N α β t u)`, the integer `N α β` is a sign, and the root subgroups of `α` and `α + β`
  commute;
* for the short and the long simple root of type `B₂` the commutator has two factors, and the
  second one has a parameter of degree two in the variable of the short root;
* for `GL₂` two roots whose sum is not zero are equal, so the formula says only that a root
  subgroup is commutative.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plates I and II.
* R. W. Carter, *Simple Groups of Lie Type*, Theorem 5.2.2.
-/

public section

open Multiplicative (ofAdd)
open RootPairing RootPairing.ChevalleyLieAlgebra TauCeti.UniversalEnvelopingAlgebra
open scoped commutatorElement TensorProduct

namespace TauCeti.Examples.ChevalleyCommutator

open DynkinType

section TypeATwo

local notation "P" => typeASimplyConnectedRootDatum 2
local notation "α" => typeASimpleIndex 2 0
local notation "β" => typeASimpleIndex 2 1

/-- The index of the highest root `α + β` of type `A₂`. -/
def a2Highest : Fin (2 * (2 + 1)) := typeAIndexEquiv 2 ⟨(0, 2), by decide⟩

private theorem root_a2_simple_zero : (P).root α = ![2, -1] := by
  rw [root_typeASimpleIndex]
  decide

private theorem root_a2_simple_one : (P).root β = ![-1, 2] := by
  rw [root_typeASimpleIndex]
  decide

/-- The highest root of type `A₂` is the sum of the two simple roots. -/
theorem root_a2Highest : (P).root a2Highest = (P).root α + (P).root β := by
  ext k
  rw [a2Highest, root_typeAIndexEquiv, root_a2_simple_zero, root_a2_simple_one]
  revert k
  decide

-- The roots of type `A₂` are the vectors `±(2, -1)`, `±(-1, 2)` and `±(1, 1)`.
private theorem root_mem (i : Fin (2 * (2 + 1))) :
    ((P).root i 0, (P).root i 1) ∈
      ({(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)} : Finset (ℤ × ℤ)) := by
  obtain ⟨p, rfl⟩ := (typeAIndexEquiv 2).surjective i
  rw [root_typeAIndexEquiv, root_typeAIndexEquiv]
  revert p
  decide

private theorem notMem_range_root {v : Fin 2 → ℤ}
    (hv : (v 0, v 1) ∉
      ({(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)} : Finset (ℤ × ℤ))) :
    v ∉ Set.range (P).root := by
  rintro ⟨i, rfl⟩
  exact hv (root_mem i)

private theorem simple_add_highest_notMem :
    (P).root α + (P).root a2Highest ∉ Set.range (P).root :=
  notMem_range_root (by
    rw [root_a2Highest, root_a2_simple_zero, root_a2_simple_one]
    decide)

private theorem simple_add_highest_notMem' :
    (P).root β + (P).root a2Highest ∉ Set.range (P).root :=
  notMem_range_root (by
    rw [root_a2Highest, root_a2_simple_zero, root_a2_simple_one]
    decide)

/-- The sum of the two simple roots of type `A₂` is a root, and no longer sum is one. -/
theorem isRootSumCase_a2_simple : (P).IsRootSumCase α β .single :=
  isRootSumCase_single_iff.mpr
    ⟨a2Highest, root_a2Highest, simple_add_highest_notMem, simple_add_highest_notMem'⟩

/-- The sum of the first simple root and the highest root of type `A₂` is no root. -/
theorem isRootSumCase_a2_simple_highest : (P).IsRootSumCase α a2Highest .none :=
  isRootSumCase_none_iff.mpr simple_add_highest_notMem

/-- The structure constant of the two simple roots of type `A₂` is a sign. -/
theorem natAbs_structConst_a2_simple (c : (P).ChevalleyConstants) :
    (c.structConst α β).natAbs = 1 := by
  have h : (P).root β - (P).root α ∉ Set.range (P).root :=
    notMem_range_root (by
      rw [root_a2_simple_zero, root_a2_simple_one]
      decide)
  rw [c.natAbs_structConst root_a2Highest,
    (P).chainBotCoeff_eq_zero_iff.mpr (.inr h)]

variable {J V : Type} [Fintype J] [AddCommGroup V] [Module ℚ V] (c : (P).ChevalleyConstants)
  (y : J → Fin 2 → ℤ)
  (ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ] Module.End ℚ V)
  (M : AddSubgroup V)
  (hM : ∀ a ∈ kostantForm (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i) (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (y j)),
    ∀ v ∈ M, ρ a v ∈ M)
  (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i))))
  {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (wt : Fin n → J → ℤ) {A : Type*} [CommRing A] (t u : A)

-- The value of the root subgroup of `i` at the parameter `s`.
local notation "x[" i "](" s ")" =>
  kostantToralRootSubgroupPoints (fun k ↦ (1 : ℚ) ⊗ₜ[ℤ] root c k)
    (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (y j)) ρ M hM hnil b wt i A (ofAdd s)

/-- **The commutator of the two simple root subgroups of type `A₂`** is the element of the root
subgroup of the highest root with parameter `N α β t u`. -/
theorem commutatorElement_a2_simple :
    ⁅x[α](t), x[β](u)⁆ = x[a2Highest]((c.structConst α β : A) * (t * u)) :=
  commutatorElement_kostantToralRootSubgroupPoints_of_no_double c y ρ M hM hnil b wt A t u
    root_a2Highest simple_add_highest_notMem simple_add_highest_notMem'

/-- The root subgroups of the first simple root and of the highest root of type `A₂` commute. -/
theorem commute_a2_simple_highest : Commute x[α](t) x[a2Highest](u) :=
  commute_kostantToralRootSubgroupPoints_of_notMem c y ρ M hM hnil b wt A t u
    simple_add_highest_notMem fun h ↦ by
      rw [root_a2Highest, root_a2_simple_zero, root_a2_simple_one] at h
      exact absurd (congrFun h 0) (by decide)

end TypeATwo

section TypeBTwo

local notation "P" => typeBSimplyConnectedRootDatum 2

private theorem b2_sum : (P).root (b2Index 2) = (P).root (b2Index 1) + (P).root (b2Index 0) := by
  simp only [root_b2Index]
  decide

private theorem b2_double :
    (P).root (b2Index 3) = (P).root (b2Index 1) + (P).root (b2Index 2) := by
  simp only [root_b2Index]
  decide

private theorem b2_long_add_sum_notMem :
    (P).root (b2Index 0) + (P).root (b2Index 2) ∉ Set.range (P).root := by
  rw [range_root_typeBSimplyConnectedRootDatum_two, root_b2Index, root_b2Index]
  decide

private theorem b2_short_add_double_notMem :
    (P).root (b2Index 1) + (P).root (b2Index 3) ∉ Set.range (P).root := by
  rw [range_root_typeBSimplyConnectedRootDatum_two, root_b2Index, root_b2Index]
  decide

/-- The short and the long simple root of type `B₂` are in the case of a double chain. -/
theorem isRootSumCase_b2_simple : (P).IsRootSumCase (b2Index 1) (b2Index 0) .double :=
  isRootSumCase_double_iff.mpr ⟨b2Index 2, b2Index 3, b2_sum, b2_double,
    b2_long_add_sum_notMem, b2_short_add_double_notMem⟩

/-- Both integers in the commutator formula for the two simple roots of type `B₂` are signs, so
neither factor of `commutatorElement_b2_simple` is trivial. -/
theorem natAbs_coefficients_b2_simple (c : (P).ChevalleyConstants) :
    (c.structConst (b2Index 1) (b2Index 0)).natAbs = 1 ∧
      (c.structConst (b2Index 1) (b2Index 0) *
        (c.structConst (b2Index 1) (b2Index 2) / 2)).natAbs = 1 := by
  have h₂ : (P).chainBotCoeff (b2Index 1) (b2Index 0) = 0 := by
    refine (P).chainBotCoeff_eq_zero_iff.mpr (.inr ?_)
    rw [range_root_typeBSimplyConnectedRootDatum_two, root_b2Index, root_b2Index]
    decide
  have h₁ : (c.structConst (b2Index 1) (b2Index 0)).natAbs = 1 := by
    rw [c.natAbs_structConst b2_sum, h₂]
  refine ⟨h₁, ?_⟩
  have h₃ := c.natAbs_structConst b2_double
  have h₄ := (P).chainBotCoeff_of_add
    ((P).linearIndependent_of_root_eq_add_of_root_eq_add b2_sum b2_double)
    (b2_sum.trans (add_comm _ _))
  rw [Int.natAbs_mul, h₁]
  omega

variable {J V : Type} [Fintype J] [AddCommGroup V] [Module ℚ V] (c : (P).ChevalleyConstants)
  (y : J → Fin 2 → ℤ)
  (ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ] Module.End ℚ V)
  (M : AddSubgroup V)
  (hM : ∀ a ∈ kostantForm (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i) (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (y j)),
    ∀ v ∈ M, ρ a v ∈ M)
  (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i))))
  {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (wt : Fin n → J → ℤ) {A : Type*} [CommRing A] (t u : A)

-- The value of the root subgroup of `i` at the parameter `s`.
local notation "x[" i "](" s ")" =>
  kostantToralRootSubgroupPoints (fun k ↦ (1 : ℚ) ⊗ₜ[ℤ] root c k)
    (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (y j)) ρ M hM hnil b wt i A (ofAdd s)

/-- **The commutator of the short and the long simple root subgroup of type `B₂`** has two factors.
The second one is at `2α + β`, and its parameter has degree two in the variable `t` of the short
root `α`. -/
theorem commutatorElement_b2_simple :
    ⁅x[b2Index 1](t), x[b2Index 0](u)⁆ =
      x[b2Index 2]((c.structConst (b2Index 1) (b2Index 0) : A) * (t * u)) *
        x[b2Index 3](((c.structConst (b2Index 1) (b2Index 0) *
          (c.structConst (b2Index 1) (b2Index 2) / 2) : ℤ) : A) * (t ^ 2 * u)) :=
  commutatorElement_kostantToralRootSubgroupPoints_of_double_chain c y ρ M hM hnil b wt A t u
    b2_sum b2_double b2_long_add_sum_notMem b2_short_add_double_notMem

end TypeBTwo

section GeneralLinearTwo

/-- Two roots of `GL₂` whose sum is not zero are equal, and their sum is no root. -/
theorem eq_and_isRootSumCase_none_of_gl2 {i j : GeneralLinear.DiagonalRootIndex.{0} 2}
    (h : (GeneralLinear.diagonalRootDatum.{0} 2).root i +
      (GeneralLinear.diagonalRootDatum.{0} 2).root j ≠ 0) :
    i = j ∧ (GeneralLinear.diagonalRootDatum.{0} 2).IsRootSumCase i j .none := by
  have key : ∀ i j : GeneralLinear.DiagonalRootIndex.{0} 2,
      i = j ∨ (i.val.1 = j.val.2 ∧ i.val.2 = j.val.1) := by decide
  have hij : i = j := by
    refine (key i j).resolve_right fun hr ↦ h ?_
    ext a
    simp [hr.1, hr.2]
  subst hij
  refine ⟨rfl, isRootSumCase_none_iff.mpr ?_⟩
  rintro ⟨k, hk⟩
  have hi := DFunLike.congr_fun hk i.val.1
  have hne := i.property
  simp only [GeneralLinear.diagonalRootDatum_root, add_apply,
    GeneralLinear.diagonalRoot_apply, ULift.up_down] at hi
  split_ifs at hi <;> simp_all

end GeneralLinearTwo

end TauCeti.Examples.ChevalleyCommutator
