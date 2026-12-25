/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Legendre.Image

/-!
# A quadratic velocity interaction

Adding `g ‖v‖²` to the unit kinetic density changes the relation between velocity and momentum.
The effective mass `1 + 2g` can even vanish. On the Legendre image the error in the free
substitution formula is exactly `4g² H`, including at the singular coupling. This computation
uses no inverse until the final comparison on the whole phase space.
-/

public section

noncomputable section

open InnerProductSpace Set
open scoped RealInnerProductSpace

namespace TauCeti

section Density

variable {E : Type*} [Norm E]

/-- The unit kinetic term with a quadratic velocity interaction of strength `g`. -/
def quadraticVelocity (g : ℝ) (x : E × E) : ℝ :=
  ‖x.2‖ ^ 2 / 2 + g * ‖x.2‖ ^ 2

theorem quadraticVelocity_apply (g : ℝ) (x : E × E) :
    quadraticVelocity g x = ‖x.2‖ ^ 2 / 2 + g * ‖x.2‖ ^ 2 :=
  (rfl)

private theorem quadraticVelocity_eq (g : ℝ) :
    quadraticVelocity (E := E) g = fun x ↦ (1 + 2 * g) / 2 * ‖x.2‖ ^ 2 - (0 : E → ℝ) x.1 := by
  funext x
  rw [quadraticVelocity_apply, Pi.zero_apply]
  ring

end Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The interacting momentum, including the zero-mass case. -/
theorem linearLegendreMap_quadraticVelocity (g : ℝ) (x : E × E) :
    linearLegendreMap (quadraticVelocity g) x = (x.1, (1 + 2 * g) • innerSL ℝ x.2) := by
  rw [quadraticVelocity_eq, linearLegendreMap_kinetic_sub_potential]

/-- The energy is half the momentum-velocity pairing. -/
theorem linearLagrangianEnergy_quadraticVelocity (g : ℝ) (x : E × E) :
    linearLagrangianEnergy (quadraticVelocity g) x =
      (linearLegendreMap (quadraticVelocity g) x).2 x.2 / 2 := by
  rw [linearLagrangianEnergy_apply, linearLegendreMap_quadraticVelocity, quadraticVelocity_apply]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  ring

/-- Symmetry of the quadratic kinetic pairing gives descent for every coupling. -/
theorem linearLagrangianEnergy_quadraticVelocity_factorsThrough (g : ℝ) :
    Function.FactorsThrough (linearLagrangianEnergy (quadraticVelocity (E := E) g))
      (linearLegendreMap (quadraticVelocity g)) := by
  intro x y h
  rw [linearLagrangianEnergy_quadraticVelocity, linearLagrangianEnergy_quadraticVelocity,
    ← h]
  have hxy : (linearLegendreMap (quadraticVelocity g) y).2 x.2 =
      (linearLegendreMap (quadraticVelocity g) x).2 y.2 := by
    simp only [linearLegendreMap_quadraticVelocity, smul_apply, innerSL_apply_apply,
      real_inner_comm y.2 x.2]
  rw [← h] at hxy
  rw [hxy]

variable (g : ℝ)

/-- A division-free relation between the physical momentum and the Hamiltonian. -/
theorem norm_sq_eq_mul_primaryHamiltonian_quadraticVelocity
    (z : range (linearLegendreMap (quadraticVelocity (E := E) g))) :
    ‖z.val.2‖ ^ 2 =
      2 * (1 + 2 * g) *
        primaryHamiltonian (linearLagrangianEnergy_quadraticVelocity_factorsThrough g) z := by
  obtain ⟨_, x, rfl⟩ := z
  have he := primaryHamiltonian_rangeFactorization
    (linearLagrangianEnergy_quadraticVelocity_factorsThrough g) x
  rw [linearLagrangianEnergy_quadraticVelocity] at he
  change ‖(linearLegendreMap (quadraticVelocity g) x).2‖ ^ 2 =
    2 * (1 + 2 * g) * primaryHamiltonian _ (rangeFactorization _ x)
  rw [he, linearLegendreMap_quadraticVelocity]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, innerSL_apply_norm,
    smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

/-- At zero momentum the energy vanishes, even when the kinetic coefficient vanishes. -/
theorem primaryHamiltonian_quadraticVelocity_eq_zero_iff
    (z : range (linearLegendreMap (quadraticVelocity (E := E) g))) :
    primaryHamiltonian (linearLagrangianEnergy_quadraticVelocity_factorsThrough g) z = 0 ↔
      z.val.2 = 0 := by
  constructor
  · intro hz
    have he := norm_sq_eq_mul_primaryHamiltonian_quadraticVelocity g z
    rw [hz, mul_zero] at he
    simpa using he
  · obtain ⟨_, x, rfl⟩ := z
    intro hz
    change (linearLegendreMap (quadraticVelocity g) x).2 = 0 at hz
    exact (primaryHamiltonian_rangeFactorization _ x).trans (by
      simp only [linearLagrangianEnergy_quadraticVelocity, hz, zero_apply, zero_div])

/-- Exact error in evaluating the interaction at the free velocity. At a free momentum p the
squared norm of that velocity is `‖p‖²`. -/
theorem primaryHamiltonian_quadraticVelocity_sub_free
    (z : range (linearLegendreMap (quadraticVelocity (E := E) g))) :
    let H := primaryHamiltonian (linearLagrangianEnergy_quadraticVelocity_factorsThrough g) z
    H - (‖z.val.2‖ ^ 2 / 2 - g * ‖z.val.2‖ ^ 2) = 4 * g ^ 2 * H := by
  dsimp only
  rw [norm_sq_eq_mul_primaryHamiltonian_quadraticVelocity g z]
  ring

/-- At a nonzero admissible momentum the free substitution is correct only for zero
coupling. -/
theorem primaryHamiltonian_quadraticVelocity_eq_free_iff
    (z : range (linearLegendreMap (quadraticVelocity (E := E) g))) :
    primaryHamiltonian (linearLagrangianEnergy_quadraticVelocity_factorsThrough g) z =
        ‖z.val.2‖ ^ 2 / 2 - g * ‖z.val.2‖ ^ 2 ↔ g = 0 ∨ z.val.2 = 0 := by
  rw [← sub_eq_zero, primaryHamiltonian_quadraticVelocity_sub_free]
  simp [primaryHamiltonian_quadraticVelocity_eq_zero_iff]

/-- When the kinetic coefficient is nonzero, every momentum is reachable and the
Hamiltonian computed with the interacting velocity has the rescaled kinetic coefficient. -/
theorem quadraticVelocity_inverse [CompleteSpace E] (hg : 1 + 2 * g ≠ 0)
    (z : E × StrongDual ℝ E) :
    let w := fun p : E × StrongDual ℝ E ↦ (1 + 2 * g)⁻¹ • (toDual ℝ E).symm p.2
    linearLegendreMap (quadraticVelocity g) (z.1, w z) = z ∧
      legendreHamiltonian (quadraticVelocity g) w z = ‖z.2‖ ^ 2 / (2 * (1 + 2 * g)) := by
  rw [quadraticVelocity_eq]
  exact ⟨linearLegendreMap_kinetic_sub_potential_toDual_symm hg 0 z, by
    simpa using legendreHamiltonian_kinetic_sub_potential hg 0 z⟩

end TauCeti
