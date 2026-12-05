/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact

/-!
# Examples: contact scattering and reversal of two spheres in the plane

Two spheres of diameter `ε = 1` in `ℝ²` at positions `x₀ = (1, 0)` and `x₁ = 0` touch, with contact
normal `ν₀₁ = (1, 0)`. For the outgoing velocities `v₀ = (1, 0)`, `v₁ = 0`:

* the contact scattering exchanges the velocities, `σ_M V = (0, (1, 0))`;
* the reversal is `ℛ(X, V) = (X, (0, (−1, 0)))`, again outgoing: its normal relative velocity is
  `⟨v₀ − v₁, ν₀₁⟩ = 1 > 0`;
* the naive reversal `(X, V) ↦ (X, −V)` gives the velocities `((−1, 0), 0)`, which are incoming
  (normal relative velocity `−1 < 0`), so it is not a state of a right-continuous trajectory.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

/-- The unit vector `(1, 0)` of `ℝ²`. -/
abbrev e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Two spheres in `ℝ²` at `x₀ = (1, 0)` and `x₁ = 0` with velocities `v₀ = (1, 0)` and `v₁ = 0`. -/
def outgoing : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(e₀, e₀), (0, 0)]

theorem norm_e₀ : ‖e₀‖ = 1 := by simp

theorem inner_e₀_self : inner ℝ e₀ e₀ = 1 := by simp

/-- `{0, 1}` is a contact pair. -/
theorem mk_mem_contactPairs_outgoing : s(0, 1) ∈ contactPairs 1 outgoing := by
  rw [mk_mem_contactPairs]
  refine ⟨by decide, ?_⟩
  simp [outgoing, dist_eq_norm]

/-- Two labels always form a contact matching: the only possible pair is `{0, 1}`. -/
theorem isContactMatching_outgoing : IsContactMatching 1 outgoing := by
  have h : ∀ p ∈ contactPairs (1 : ℝ) outgoing, p = s(0, 1) := by
    intro p hp
    induction p using Sym2.ind with
    | mk i j =>
      have hij := (mk_mem_contactPairs.1 hp).1
      fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]
  rw [isContactMatching_iff]
  intro p hp q hq hpq
  exact absurd ((h p hp).trans (h q hq).symm) hpq

/-- The contact normal is `ν₀₁ = (1, 0)`. -/
theorem contactNormal_outgoing :
    contactNormal 2 1 (outgoing 0).1 (outgoing 1).1 = e₀ := by
  simp [outgoing]

/-- **Check: the contact scattering exchanges the velocities**, `σ_M V = (0, (1, 0))`. -/
theorem contactScatter_outgoing :
    (contactScatter 2 1 outgoing 0).2 = 0 ∧ (contactScatter 2 1 outgoing 1).2 = e₀ := by
  have h := contactScatter_pair (d := 2) isContactMatching_outgoing mk_mem_contactPairs_outgoing
  rw [contactNormal_outgoing, scatter_apply] at h
  simp only [outgoing, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    inner_e₀_self, one_smul, sub_self, zero_add, Prod.mk.injEq] at h
  exact h

/-- **Check: the reversal**, `ℛ(X, V) = (X, (0, (−1, 0)))`. -/
theorem reversal_outgoing :
    reversal 2 1 outgoing 0 = (e₀, 0) ∧ reversal 2 1 outgoing 1 = (0, -e₀) := by
  obtain ⟨h₀, h₁⟩ := contactScatter_outgoing
  refine ⟨?_, ?_⟩
  · rw [reversal_apply, h₀, neg_zero]
    simp [outgoing]
  · rw [reversal_apply, h₁]
    simp [outgoing]

/-- **Check: the reversed state is again outgoing**: its normal relative velocity is `1 > 0`. -/
theorem normalVelocity_reversal_outgoing :
    normalVelocity 2 1 (reversal 2 1 outgoing) 0 1 = 1 := by
  obtain ⟨h₀, h₁⟩ := reversal_outgoing
  simp [normalVelocity_def, h₀, h₁]

/-- The configuration is outgoing: its normal relative velocity is `1 > 0`. -/
theorem normalVelocity_outgoing : normalVelocity 2 1 outgoing 0 1 = 1 := by
  simp [normalVelocity_def, outgoing]

/-- **Non-example: the naive reversal** `(X, V) ↦ (X, −V)` makes the state incoming: its normal
relative velocity is `−1 < 0`. -/
theorem normalVelocity_neg_outgoing :
    normalVelocity 2 1 (fun i ↦ ((outgoing i).1, -(outgoing i).2)) 0 1 = -1 := by
  simp [normalVelocity_def, outgoing]

end TauCeti.Examples.HardSphere
