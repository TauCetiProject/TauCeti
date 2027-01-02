/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Dynamics.Flow.ClosedOrbit
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Orbit sets and their action

An orbit set records the multiplicities of primitive closed orbits. For the characteristic
flow of a stable Hamiltonian structure, action is period, so the total action is the sum of
periods with multiplicity. At any cutoff, finiteness for primitive orbits is equivalent to
finiteness for all orbit sets, even before imposing admissibility.

We generalize the orbit sets and action of M. Hutchings, *The embedded contact homology
index revisited*, Definition 2.4, and *Lecture notes on embedded contact homology*,
§1.4, item 3, to real flows.
-/

public section

noncomputable section

namespace Flow

variable {X : Type*} [TopologicalSpace X]

/-- An orbit set is a finite collection of primitive closed orbits with multiplicities. -/
abbrev OrbitSet (ϕ : Flow ℝ X) := {γ : ClosedOrbit ϕ // γ.IsPrimitive} →₀ ℕ

namespace OrbitSet

variable {ϕ : Flow ℝ X}

/-- Total period counted with multiplicity, additive under union with multiplicities. -/
def action : OrbitSet ϕ →+ ℝ :=
  Finsupp.weight fun γ ↦ γ.val.period

/-- Total action is the sum of the periods weighted by their multiplicities. -/
theorem action_apply (α : OrbitSet ϕ) :
    action α = ∑ γ ∈ α.support, (α γ : ℝ) * γ.val.period := by
  simp only [action, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

@[simp]
theorem action_single (γ : {γ : ClosedOrbit ϕ // γ.IsPrimitive}) (n : ℕ) :
    action (ϕ := ϕ) (Finsupp.single γ n) = n * γ.val.period := by
  simp [action, Finsupp.weight_single, nsmul_eq_mul]

/-- Each orbit contributes at most the total action. -/
theorem mul_period_le_action (α : OrbitSet ϕ) (γ : {γ : ClosedOrbit ϕ // γ.IsPrimitive}) :
    α γ * γ.val.period ≤ action α := by
  rw [← action_single]
  exact Finsupp.weight_mono_of_nonneg
    (w := fun δ : {γ : ClosedOrbit ϕ // γ.IsPrimitive} ↦ δ.val.period)
    (fun δ ↦ δ.val.period_pos.le)
    (show Finsupp.single γ (α γ) ≤ α from Finsupp.single_le_iff.mpr le_rfl)

/-- Orbit sets of action at most `L` are finite iff primitive orbits of period at most
`L` are finite. -/
theorem finite_action_le_iff (L : ℝ) :
    {α : OrbitSet ϕ | action α ≤ L}.Finite ↔
      {γ : ClosedOrbit ϕ | γ.IsPrimitive ∧ γ.period ≤ L}.Finite := by
  let S := {γ : {γ : ClosedOrbit ϕ // γ.IsPrimitive} | γ.val.period ≤ L}
  have hS : Subtype.val '' S = {γ : ClosedOrbit ϕ | γ.IsPrimitive ∧ γ.period ≤ L} := by
    ext γ
    exact ⟨fun ⟨δ, hd, he⟩ ↦ he ▸ And.intro δ.property hd,
      fun h ↦ ⟨⟨γ, h.1⟩, h.2, rfl⟩⟩
  rw [← hS, Set.finite_image_iff Subtype.val_injective.injOn]
  exact Finsupp.finite_weight_le_iff (w := fun γ : {γ : ClosedOrbit ϕ // γ.IsPrimitive} ↦
    γ.val.period) (fun γ ↦ γ.val.period_pos)

end OrbitSet

end Flow
