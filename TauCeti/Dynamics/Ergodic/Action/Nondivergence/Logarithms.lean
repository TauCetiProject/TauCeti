/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyWithCentralizers.Logarithms
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.RepresentationTheory.Intertwining.Transport

import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Transport of stabilizer logarithms under conjugation

The vectors of `MonoidHom.logFamily` are the coordinates of subgroup logarithms.
They form an additive group on each commuting subspace. Conjugation transports
stabilizer logarithms in both directions.
`MonoidHom.exists_short_vector_commuting_with_short_vectors` uses this transport
to express a short logarithm in the coordinates of the
original stabilizer and to preserve commutation with all short logarithms.

## References

Small commuting logarithms give the short vectors used to estimate the thin part.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

namespace MonoidHom

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {ι G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] (ρ : G →* Rˣ) (e : R ≃ₗ[ℝ] (ι → ℝ))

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
theorem exists_short_vector_commuting_with_short_vectors [Fintype ι] (g : G) (y : X) {α r : ℝ}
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
  simpa only [Units.conjLinear_eq_smul, TauCeti.commute_smul_smul_iff] using h

end MonoidHom
