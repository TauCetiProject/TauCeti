/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SmallLog
public import TauCeti.MeasureTheory.Polynomial.CentralBound
public import TauCeti.Algebra.Algebra.Unipotent

import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# The logarithms of a linear group form a commuting family

Use coordinates on the real algebra. Transport each logarithm by conjugation.
The exponential takes addition of commuting elements to multiplication.
-/

@[expose] public section

open Set Module NormedSpace

open MulAction Subgroup Polynomial TauCeti.Polynomial

namespace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal

local instance {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] :
    CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

variable {ι G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] (ρ : G →* Rˣ) (Γ : Subgroup G) (e : R ≃ₗ[ℝ] (ι → ℝ))

/-- Logarithms in linear coordinates. Every commuting subspace
meets the set of logarithms in an additive subgroup. -/
noncomputable def logFamily : LocalLattice.Family ι where
  vectors := e.symm ⁻¹' logSet ρ Γ
  centralizer x :=
    { carrier := {y | Commute (e.symm y) (e.symm x)}
      zero_mem' := by simp
      add_mem' := fun {y z} hy hz ↦ by
        rw [mem_ofPred_eq, map_add]
        exact Commute.add_left hy hz
      smul_mem' := fun t y hy ↦ by
        rw [mem_ofPred_eq, map_smul]
        exact Commute.smul_left hy t }
  refl x := Commute.refl _
  symm _ _ h := Commute.symm h
  group W hW := by
    let L : AddSubgroup (ι → ℝ) :=
      { carrier := e.symm ⁻¹' logSet ρ Γ ∩ W
        zero_mem' := ⟨by rw [mem_preimage, map_zero]; exact zero_mem_logSet, W.zero_mem⟩
        add_mem' := fun {x y} hx hy ↦ ⟨by
          rw [mem_preimage, map_add]
          exact add_mem_logSet hx.1 hy.1 (hW y hy.2 hx.2), W.add_mem hx.2 hy.2⟩
        neg_mem' := fun {x} hx ↦ ⟨by
          rw [mem_preimage, map_neg]
          exact neg_mem_logSet hx.1, W.neg_mem hx.2⟩ }
    exact ⟨L.toIntSubmodule, rfl⟩

/-- Conjugation expressed in the same linear coordinates. -/
noncomputable def logConj (g : G) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  e.toLinearMap ∘ₗ Units.conjLinear ℝ (ρ g) ∘ₗ e.symm.toLinearMap

section

omit [FiniteDimensional ℝ R]

theorem logConj_apply (g : G) (x : ι → ℝ) :
    logConj ρ e g x = e (Units.conjLinear ℝ (ρ g) (e.symm x)) := rfl

@[simp] theorem logConj_inv (g : G) (x : ι → ℝ) :
    logConj ρ e g⁻¹ (logConj ρ e g x) = x := by
  simp only [logConj_apply, LinearEquiv.symm_apply_apply]
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  exact e.apply_symm_apply x

theorem logConj_injective (g : G) : Function.Injective (logConj ρ e g) :=
  Function.LeftInverse.injective (logConj_inv ρ e g)

private theorem commute_conjLinear (a : Rˣ) {x y : R}
    (h : Commute (Units.conjLinear ℝ a x) (Units.conjLinear ℝ a y)) : Commute x y := by
  have he := congrArg (Units.conjLinear ℝ a⁻¹) h.eq
  simpa [Commute, SemiconjBy, Units.conjLinear_apply, mul_assoc] using he

end

variable {X : Type*} [MulAction G X]

/-- Conjugation maps a stabilizer logarithm to a logarithm at the new point. -/
theorem logConj_mem_vectors (g : G) (y : X) {x : ι → ℝ}
    (hx : x ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors) :
    logConj ρ e g x ∈ (logFamily ρ (MulAction.stabilizer G (g • y)) e).vectors := by
  change e.symm (logConj ρ e g x) ∈ logSet ρ (MulAction.stabilizer G (g • y))
  rw [logConj_apply, LinearEquiv.symm_apply_apply]
  rw [Units.conjLinear_apply]
  refine conj_mem_logSet g (Γ := MulAction.stabilizer G y) ?_ hx
  intro a ha
  change a • y = y at ha
  change (g * a * g⁻¹) • g • y = g • y
  rw [mul_smul, inv_smul_smul, mul_smul, ha]

/-- Every logarithm at the new point arises by conjugating a logarithm
of the original stabilizer. -/
theorem exists_logConj_eq (g : G) (y : X) {x : R}
    (hx : x ∈ logSet ρ (MulAction.stabilizer G (g • y))) :
    ∃ z ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors, logConj ρ e g z = e x := by
  have hm : e x ∈ (logFamily ρ (MulAction.stabilizer G (g • y)) e).vectors := by
    change e.symm (e x) ∈ logSet ρ _
    rwa [LinearEquiv.symm_apply_apply]
  have h := logConj_mem_vectors ρ e g⁻¹ (g • y) hm
  rw [inv_smul_smul] at h
  exact ⟨_, h, by simpa only [inv_inv] using logConj_inv ρ e g⁻¹ (e x)⟩

/-- A short logarithm commuting with every short logarithm gives a vector
with the same properties under the conjugation map. -/
theorem exists_short_central_vector [Fintype ι] (g : G) (y : X) {α r : ℝ}
    {x : R} (hx : x ∈ logSet ρ (MulAction.stabilizer G (g • y)))
    (hne : x ≠ 0) (hs : ‖e x‖ < α)
    (hc : ∀ z ∈ logSet ρ (MulAction.stabilizer G (g • y)), ‖e z‖ ≤ r → Commute z x) :
    ∃ v ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors,
      v ≠ 0 ∧ ‖logConj ρ e g v‖ < α ∧
      ∀ w ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors, ‖logConj ρ e g w‖ ≤ r →
        w ∈ (logFamily ρ (MulAction.stabilizer G y) e).centralizer v := by
  obtain ⟨v, hv, he⟩ := exists_logConj_eq ρ e g y hx
  refine ⟨v, hv, ?_, he.symm ▸ hs, ?_⟩
  · intro hv0
    apply hne
    apply e.injective
    rw [← he, hv0, map_zero, map_zero]
  intro w hw hh
  have hm : e.symm (logConj ρ e g w) ∈ logSet ρ (MulAction.stabilizer G (g • y)) :=
    logConj_mem_vectors ρ e g y hw
  have h := hc _ hm (by rwa [LinearEquiv.apply_symm_apply])
  rw [logConj_apply, LinearEquiv.symm_apply_apply] at h
  change Commute (e.symm w) (e.symm v)
  apply commute_conjLinear (ρ g)
  rwa [show Units.conjLinear ℝ (ρ g) (e.symm v) = x from e.injective he]

end TauCeti
