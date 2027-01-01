/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import TauCeti.Dynamics.Flow.ClosedOrbit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orbit sets and their action

An orbit set records the multiplicities of primitive closed orbits. For the characteristic
flow of a stable Hamiltonian structure, action is period, so the total action is the sum of
periods with multiplicity. At any cutoff, finiteness for primitive orbits is equivalent to
finiteness for all orbit sets, even before imposing admissibility.
-/

@[expose] public section

noncomputable section

namespace Flow

variable {X : Type*} [TopologicalSpace X]

/-- An orbit set is a finite collection of primitive closed orbits with multiplicities. -/
abbrev OrbitSet (ϕ : Flow ℝ X) := {γ : ClosedOrbit ϕ // γ.IsPrimitive} →₀ ℕ

namespace OrbitSet

variable {ϕ : Flow ℝ X}

/-- Total period counted with multiplicity, additive under union with multiplicities. -/
def action : OrbitSet ϕ →+ ℝ :=
  Finsupp.liftAddHom fun γ ↦ multiplesHom ℝ γ.val.period

@[simp]
theorem action_single (γ : {γ : ClosedOrbit ϕ // γ.IsPrimitive}) (n : ℕ) :
    action (ϕ := ϕ) (Finsupp.single γ n) = n * γ.val.period := by
  simp [action, Finsupp.liftAddHom_apply, nsmul_eq_mul]

/-- Each orbit contributes at most the total action. -/
theorem mul_period_le_action (α : OrbitSet ϕ) (γ : {γ : ClosedOrbit ϕ // γ.IsPrimitive}) :
    α γ * γ.val.period ≤ action α := by
  simp only [action, Finsupp.liftAddHom_apply, multiplesHom_apply, nsmul_eq_mul, Finsupp.sum]
  have h (δ : {γ : ClosedOrbit ϕ // γ.IsPrimitive}) (_ : δ ∈ α.support) :
      0 ≤ (α δ : ℝ) * δ.val.period := mul_nonneg (Nat.cast_nonneg _) δ.val.period_pos.le
  by_cases hγ : γ ∈ α.support
  · exact Finset.single_le_sum h hγ
  · rw [Finsupp.notMem_support_iff.mp hγ, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg h

/-- Finiteness below a fixed action bound is detected on primitive orbits alone. -/
theorem finite_action_le_iff (L : ℝ) :
    {α : OrbitSet ϕ | action α ≤ L}.Finite ↔
      {γ : ClosedOrbit ϕ | γ.IsPrimitive ∧ γ.period ≤ L}.Finite := by
  classical
  let S := {γ : {γ : ClosedOrbit ϕ // γ.IsPrimitive} | γ.val.period ≤ L}
  have hS : Subtype.val '' S = {γ : ClosedOrbit ϕ | γ.IsPrimitive ∧ γ.period ≤ L} := by
    ext γ
    exact ⟨fun ⟨δ, hd, he⟩ ↦ he ▸ And.intro δ.property hd,
      fun h ↦ ⟨⟨γ, h.1⟩, h.2, rfl⟩⟩
  rw [← hS, Set.finite_image_iff Subtype.val_injective.injOn]
  constructor
  · intro h
    refine Set.Finite.of_injOn ?_
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0)).injOn h
    intro γ hγ
    simpa using (show γ.val.period ≤ L from hγ)
  · intro h
    let bound : OrbitSet ϕ := Finsupp.onFinset h.toFinset (fun γ ↦ ⌊L / γ.val.period⌋₊) (by
      intro γ hn
      rw [Set.Finite.mem_toFinset]
      exact (one_le_div γ.val.period_pos).mp
        ((Nat.one_le_floor_iff _).mp (Nat.one_le_iff_ne_zero.mpr hn)))
    refine (Set.finite_Iic bound).subset ?_
    intro α hα γ
    change α γ ≤ ⌊L / γ.val.period⌋₊
    exact Nat.le_floor ((le_div_iff₀ γ.val.period_pos).mpr ((mul_period_le_action α γ).trans hα))

end OrbitSet

end Flow
