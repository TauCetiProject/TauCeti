/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SmallLog
public import TauCeti.NumberTheory.Height.LocalLattice.Commuting
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Group.Commute.Hom
public import TauCeti.Algebra.Algebra.Unipotent

import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# The logarithms of a linear group form a commuting family

Use coordinates on the real algebra. Transport each logarithm by conjugation.
The exponential takes addition of commuting elements to multiplication.

## References

Small commuting logarithms give the short vectors used to estimate the thin part.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module NormedSpace

open MulAction Subgroup Polynomial TauCeti.Polynomial

namespace MonoidHom

attribute [local instance] TauCeti.normedAlgebraRatOfReal

section

variable {ι G R : Type*} [Group G] [Semiring R] [Algebra ℝ R]
  (ρ : G →* Rˣ) (e : R ≃ₗ[ℝ] (ι → ℝ))

/-- Conjugation expressed in the same linear coordinates. -/
noncomputable def logConj (g : G) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  e.toLinearMap ∘ₗ Units.conjLinear ℝ (ρ g) ∘ₗ e.symm.toLinearMap

theorem logConj_apply (g : G) (x : ι → ℝ) :
    logConj ρ e g x = e (Units.conjLinear ℝ (ρ g) (e.symm x)) := (rfl)

@[simp] theorem logConj_inv (g : G) (x : ι → ℝ) :
    logConj ρ e g⁻¹ (logConj ρ e g x) = x := by
  simp only [logConj_apply, LinearEquiv.symm_apply_apply]
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  exact e.apply_symm_apply x

theorem logConj_injective (g : G) : Function.Injective (logConj ρ e g) :=
  Function.LeftInverse.injective (logConj_inv ρ e g)

end

variable {ι G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] (ρ : G →* Rˣ) (Γ : Subgroup G) (e : R ≃ₗ[ℝ] (ι → ℝ))

omit [CompleteSpace R] in
private theorem mem_coordinateCentralizer_iff {x y : ι → ℝ} :
    y ∈ (Subalgebra.centralizer ℝ {e.symm x}).toSubmodule.comap e.symm.toLinearMap ↔
      Commute (e.symm y) (e.symm x) := by
  simp [Submodule.mem_comap, Subalgebra.mem_centralizer_iff, commute_iff_eq, eq_comm]

/-- Logarithms in linear coordinates. Every commuting subspace
meets the set of logarithms in an additive subgroup. -/
noncomputable def logFamily : LocalLattice.Family ι where
  vectors := e.symm ⁻¹' logSet ρ Γ
  centralizer x := (Subalgebra.centralizer ℝ {e.symm x}).toSubmodule.comap e.symm.toLinearMap
  refl x := (mem_coordinateCentralizer_iff e).mpr (Commute.refl _)
  symm _ _ h := (mem_coordinateCentralizer_iff e).mpr ((mem_coordinateCentralizer_iff e).mp h).symm
  group W hW := by
    let L : AddSubgroup (ι → ℝ) :=
      { carrier := e.symm ⁻¹' logSet ρ Γ ∩ W
        zero_mem' := ⟨by rw [mem_preimage, map_zero]; exact zero_mem_logSet, W.zero_mem⟩
        add_mem' := fun {x y} hx hy ↦ ⟨by
          rw [mem_preimage, map_add]
          exact add_mem_logSet hx.1 hy.1 ((mem_coordinateCentralizer_iff e).mp
            (hW y hy.2 hx.2)), W.add_mem hx.2 hy.2⟩
        neg_mem' := fun {x} hx ↦ ⟨by
          rw [mem_preimage, map_neg]
          exact neg_mem_logSet hx.1, W.neg_mem hx.2⟩ }
    exact ⟨L.toIntSubmodule, rfl⟩

theorem mem_logFamily_vectors {x : ι → ℝ} :
    x ∈ (logFamily ρ Γ e).vectors ↔ e.symm x ∈ logSet ρ Γ := Iff.rfl

theorem mem_logFamily_centralizer {x y : ι → ℝ} :
    y ∈ (logFamily ρ Γ e).centralizer x ↔ Commute (e.symm y) (e.symm x) :=
  mem_coordinateCentralizer_iff e

variable {X : Type*} [MulAction G X]

/-- Conjugation maps a stabilizer logarithm to a logarithm at the new point. -/
theorem logConj_mem_vectors (g : G) (y : X) {x : ι → ℝ}
    (hx : x ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors) :
    logConj ρ e g x ∈ (logFamily ρ (MulAction.stabilizer G (g • y)) e).vectors := by
  rw [mem_logFamily_vectors] at hx ⊢
  rw [logConj_apply, LinearEquiv.symm_apply_apply]
  rw [Units.conjLinear_apply]
  refine conj_mem_logSet g (Γ := MulAction.stabilizer G y) ?_ hx
  intro a ha
  rw [MulAction.mem_stabilizer_iff] at ha ⊢
  rw [mul_smul, inv_smul_smul, mul_smul, ha]

/-- Every logarithm at the new point arises by conjugating a logarithm
of the original stabilizer. -/
theorem exists_logConj_eq (g : G) (y : X) {x : R}
    (hx : x ∈ logSet ρ (MulAction.stabilizer G (g • y))) :
    ∃ z ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors, logConj ρ e g z = e x := by
  have hm : e x ∈ (logFamily ρ (MulAction.stabilizer G (g • y)) e).vectors := by
    rwa [mem_logFamily_vectors, LinearEquiv.symm_apply_apply]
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
    (mem_logFamily_vectors _ _ _).mp (logConj_mem_vectors ρ e g y hw)
  have h := hc _ hm (by rwa [LinearEquiv.apply_symm_apply])
  rw [logConj_apply, LinearEquiv.symm_apply_apply] at h
  rw [mem_logFamily_centralizer]
  have hv' : Units.conjLinear ℝ (ρ g) (e.symm v) = x := e.injective (by
    rwa [← logConj_apply])
  rw [← hv'] at h
  simp only [Units.conjLinear_apply] at h
  exact Commute.of_map
    (MulDistribMulAction.toMulEquiv R (ConjAct.toConjAct (ρ g))).injective h

end MonoidHom
