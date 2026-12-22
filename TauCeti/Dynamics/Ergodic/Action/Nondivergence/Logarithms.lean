/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Logarithm.Subgroup
public import TauCeti.NumberTheory.Height.LocalLattice.Commuting
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Group.Units.Basic
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.RepresentationTheory.Intertwining.Transport

import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Stabilizer logarithms as a `LocalLattice.Family`

The vectors of `MonoidHom.logFamily` are the coordinates of subgroup logarithms.
They form an additive group on each commuting subspace. Conjugation transports
stabilizer logarithms in both directions. `MonoidHom.exists_short_central_vector`
uses this transport to express a short logarithm in the coordinates of the
original stabilizer and to preserve commutation with all short logarithms.

## References

Small commuting logarithms give the short vectors used to estimate the thin part.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module NormedSpace

open MulAction Subgroup TauCeti

/-- Conjugation by a unit preserves and reflects commutation. -/
theorem Commute.units_conj_iff {M : Type*} [Monoid M] (u : Mˣ) {a b : M} :
    Commute ((u : M) * a * ↑u⁻¹) ((u : M) * b * ↑u⁻¹) ↔ Commute a b := by
  have he (x y : M) :
      (u : M) * x * ↑u⁻¹ * ((u : M) * y * ↑u⁻¹) = (u : M) * (x * y) * ↑u⁻¹ := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [commute_iff_eq, commute_iff_eq, he, he, (u⁻¹).mul_left_inj, u.mul_right_inj]

namespace MonoidHom

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {ι G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] (ρ : G →* Rˣ) (Γ : Subgroup G) (e : R ≃ₗ[ℝ] (ι → ℝ))

/-- Logarithms in linear coordinates. Every commuting subspace
meets the set of logarithms in an additive subgroup. -/
noncomputable def logFamily : LocalLattice.Family ι where
  vectors := e.symm ⁻¹' logSet ρ Γ
  centralizer x := (Subalgebra.centralizer ℝ {e.symm x}).toSubmodule.comap e.symm.toLinearMap
  refl x :=
    (Subalgebra.mem_centralizer_singleton_iff (R := ℝ)).mpr (Commute.refl (e.symm x))
  symm x y h := (Subalgebra.mem_centralizer_singleton_iff (R := ℝ)).mpr
    ((Subalgebra.mem_centralizer_singleton_iff (R := ℝ) (x := e.symm y)
      (y := e.symm x)).mp h).symm
  group W hW := by
    let L : AddSubgroup (ι → ℝ) :=
      { carrier := e.symm ⁻¹' logSet ρ Γ ∩ W
        zero_mem' := ⟨by rw [mem_preimage, map_zero]; exact zero_mem_logSet, W.zero_mem⟩
        add_mem' := fun {x y} hx hy ↦ ⟨by
          rw [mem_preimage, map_add]
          exact add_mem_logSet hx.1 hy.1 ((Subalgebra.mem_centralizer_singleton_iff
            (R := ℝ) (x := e.symm y) (y := e.symm x)).mp (hW y hy.2 hx.2)).symm,
          W.add_mem hx.2 hy.2⟩
        neg_mem' := fun {x} hx ↦ ⟨by
          rw [mem_preimage, map_neg]
          exact neg_mem_logSet hx.1, W.neg_mem hx.2⟩ }
    exact ⟨L.toIntSubmodule, rfl⟩

@[simp] theorem mem_logFamily_vectors {x : ι → ℝ} :
    x ∈ (logFamily ρ Γ e).vectors ↔ e.symm x ∈ logSet ρ Γ := Iff.rfl

@[simp] theorem mem_logFamily_centralizer {x y : ι → ℝ} :
    y ∈ (logFamily ρ Γ e).centralizer x ↔ Commute (e.symm y) (e.symm x) :=
  (Subalgebra.mem_centralizer_singleton_iff (R := ℝ) (x := e.symm x)
    (y := e.symm y)).trans ⟨Commute.symm, Commute.symm⟩

variable {X : Type*} [MulAction G X]

/-- Conjugation maps a stabilizer logarithm to a logarithm at the new point. -/
theorem transport_conjLinear_mem_logFamily_vectors (g : G) (y : X) {x : ι → ℝ}
    (hx : x ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors) :
    Representation.transport ((Units.conjLinear ℝ).comp ρ) e g x ∈
      (logFamily ρ (MulAction.stabilizer G (g • y)) e).vectors := by
  rw [mem_logFamily_vectors] at hx ⊢
  rw [Representation.transport_apply, MonoidHom.comp_apply, LinearEquiv.symm_apply_apply]
  rw [Units.conjLinear_apply]
  refine conj_mem_logSet g (Γ := MulAction.stabilizer G y) ?_ hx
  intro a ha
  rw [MulAction.mem_stabilizer_iff] at ha ⊢
  rw [mul_smul, inv_smul_smul, mul_smul, ha]

/-- Every logarithm at the new point arises by conjugating a logarithm
of the original stabilizer. -/
theorem exists_transport_conjLinear_eq (g : G) (y : X) {x : R}
    (hx : x ∈ logSet ρ (MulAction.stabilizer G (g • y))) :
    ∃ z ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors,
      Representation.transport ((Units.conjLinear ℝ).comp ρ) e g z = e x := by
  have hm : e x ∈ (logFamily ρ (MulAction.stabilizer G (g • y)) e).vectors := by
    rwa [mem_logFamily_vectors, LinearEquiv.symm_apply_apply]
  have h := transport_conjLinear_mem_logFamily_vectors ρ e g⁻¹ (g • y) hm
  rw [inv_smul_smul] at h
  exact ⟨_, h, Representation.self_inv_apply
    (Representation.transport ((Units.conjLinear ℝ).comp ρ) e) g (e x)⟩

/-- A short logarithm commuting with every short logarithm gives a vector
with the same properties under the conjugation map. -/
theorem exists_short_central_vector [Fintype ι] (g : G) (y : X) {α r : ℝ}
    {x : R} (hx : x ∈ logSet ρ (MulAction.stabilizer G (g • y)))
    (hne : x ≠ 0) (hs : ‖e x‖ < α)
    (hc : ∀ z ∈ logSet ρ (MulAction.stabilizer G (g • y)), ‖e z‖ ≤ r → Commute z x) :
    ∃ v ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors,
      v ≠ 0 ∧ ‖Representation.transport ((Units.conjLinear ℝ).comp ρ) e g v‖ < α ∧
      ∀ w ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors,
        ‖Representation.transport ((Units.conjLinear ℝ).comp ρ) e g w‖ ≤ r →
        w ∈ (logFamily ρ (MulAction.stabilizer G y) e).centralizer v := by
  obtain ⟨v, hv, he⟩ := exists_transport_conjLinear_eq ρ e g y hx
  refine ⟨v, hv, ?_, he.symm ▸ hs, ?_⟩
  · intro hv0
    apply hne
    apply e.injective
    rw [← he, hv0, map_zero, map_zero]
  intro w hw hh
  have hm : e.symm (Representation.transport ((Units.conjLinear ℝ).comp ρ) e g w) ∈
      logSet ρ (MulAction.stabilizer G (g • y)) :=
    (mem_logFamily_vectors _ _ _).mp (transport_conjLinear_mem_logFamily_vectors ρ e g y hw)
  have h := hc _ hm (by rwa [LinearEquiv.apply_symm_apply])
  rw [Representation.transport_apply, MonoidHom.comp_apply, LinearEquiv.symm_apply_apply] at h
  rw [mem_logFamily_centralizer]
  have hv' : Units.conjLinear ℝ (ρ g) (e.symm v) = x := e.injective (by
    rw [Representation.transport_apply, MonoidHom.comp_apply] at he
    exact he)
  rw [← hv'] at h
  simp only [Units.conjLinear_apply] at h
  exact (Commute.units_conj_iff (ρ g)).mp h

end MonoidHom
