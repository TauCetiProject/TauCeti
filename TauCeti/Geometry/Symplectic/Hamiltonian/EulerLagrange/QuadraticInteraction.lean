/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Legendre.Image

/-!
# A quadratic velocity interaction on the Legendre image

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
def quadraticInteractionLagrangian (g : ℝ) (x : E × E) : ℝ :=
  ‖x.2‖ ^ 2 / 2 + g * ‖x.2‖ ^ 2

theorem quadraticInteractionLagrangian_apply (g : ℝ) (x : E × E) :
    quadraticInteractionLagrangian g x = ‖x.2‖ ^ 2 / 2 + g * ‖x.2‖ ^ 2 :=
  (rfl)

/-- The interaction changes the kinetic mass to `1 + 2 * g`, with zero potential. -/
theorem quadraticInteractionLagrangian_eq_kinetic_sub_potential (g : ℝ) :
    quadraticInteractionLagrangian (E := E) g =
      fun x ↦ (1 + 2 * g) / 2 * ‖x.2‖ ^ 2 - (0 : E → ℝ) x.1 := by
  funext x
  rw [quadraticInteractionLagrangian_apply, Pi.zero_apply]
  ring

end Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The interacting momentum, including the zero-mass case. -/
theorem linearLegendreMap_quadraticInteractionLagrangian (g : ℝ) (x : E × E) :
    linearLegendreMap (quadraticInteractionLagrangian g) x =
      (x.1, (1 + 2 * g) • innerSL ℝ x.2) := by
  rw [quadraticInteractionLagrangian_eq_kinetic_sub_potential,
    linearLegendreMap_kinetic_sub_potential]

/-- The energy is half the momentum-velocity pairing. -/
theorem linearLagrangianEnergy_quadraticInteractionLagrangian (g : ℝ) (x : E × E) :
    linearLagrangianEnergy (quadraticInteractionLagrangian g) x =
      (linearLegendreMap (quadraticInteractionLagrangian g) x).2 x.2 / 2 := by
  rw [quadraticInteractionLagrangian_eq_kinetic_sub_potential,
    linearLagrangianEnergy_kinetic_sub_potential,
    linearLegendreMap_kinetic_sub_potential]
  simp only [Pi.zero_apply, add_zero, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  ring

/-- The energy descends for every coupling, even at vanishing effective mass. -/
theorem factorsThrough_linearLagrangianEnergy_quadraticInteractionLagrangian (g : ℝ) :
    Function.FactorsThrough (linearLagrangianEnergy (quadraticInteractionLagrangian (E := E) g))
      (linearLegendreMap (quadraticInteractionLagrangian g)) := by
  rw [quadraticInteractionLagrangian_eq_kinetic_sub_potential]
  exact factorsThrough_linearLagrangianEnergy_kinetic_sub_potential _ _

variable (g : ℝ)

/-- A division-free relation between the physical momentum and the Hamiltonian. -/
theorem norm_sq_eq_mul_legendreImageHamiltonian_quadraticInteractionLagrangian
    (z : range (linearLegendreMap (quadraticInteractionLagrangian (E := E) g))) :
    ‖z.val.2‖ ^ 2 =
      2 * (1 + 2 * g) *
        legendreImageHamiltonian
          (factorsThrough_linearLagrangianEnergy_quadraticInteractionLagrangian g) z := by
  obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
  rw [legendreImageHamiltonian_rangeFactorization, subtypeVal_rangeFactorization,
    quadraticInteractionLagrangian_eq_kinetic_sub_potential,
    norm_sq_linearLegendreMap_kinetic_sub_potential,
    Pi.zero_apply, sub_zero]

/-- On the Legendre image the Hamiltonian vanishes exactly at zero momentum, for every
coupling `g`, including `g = -1/2`. -/
@[simp]
theorem legendreImageHamiltonian_quadraticInteractionLagrangian_eq_zero_iff
    (z : range (linearLegendreMap (quadraticInteractionLagrangian (E := E) g))) :
    legendreImageHamiltonian
        (factorsThrough_linearLagrangianEnergy_quadraticInteractionLagrangian g) z = 0 ↔
      z.val.2 = 0 := by
  constructor
  · intro hz
    have he := norm_sq_eq_mul_legendreImageHamiltonian_quadraticInteractionLagrangian g z
    rw [hz, mul_zero] at he
    simpa using he
  · obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
    rw [subtypeVal_rangeFactorization, legendreImageHamiltonian_rangeFactorization,
      linearLagrangianEnergy_quadraticInteractionLagrangian]
    intro hz
    rw [hz, zero_apply, zero_div]

/-- Exact error in evaluating the interaction at the free velocity. At a free momentum p the
squared norm of that velocity is `‖p‖²`. -/
theorem legendreImageHamiltonian_quadraticInteractionLagrangian_sub_eq_mul
    (z : range (linearLegendreMap (quadraticInteractionLagrangian (E := E) g))) :
    legendreImageHamiltonian
        (factorsThrough_linearLagrangianEnergy_quadraticInteractionLagrangian g) z -
        (‖z.val.2‖ ^ 2 / 2 - g * ‖z.val.2‖ ^ 2) =
      4 * g ^ 2 * legendreImageHamiltonian
        (factorsThrough_linearLagrangianEnergy_quadraticInteractionLagrangian g) z := by
  rw [norm_sq_eq_mul_legendreImageHamiltonian_quadraticInteractionLagrangian g z]
  ring

/-- At a nonzero admissible momentum the free substitution is correct only for zero
coupling. -/
@[simp]
theorem legendreImageHamiltonian_quadraticInteractionLagrangian_eq_sub_iff
    (z : range (linearLegendreMap (quadraticInteractionLagrangian (E := E) g))) :
    legendreImageHamiltonian
        (factorsThrough_linearLagrangianEnergy_quadraticInteractionLagrangian g) z =
        ‖z.val.2‖ ^ 2 / 2 - g * ‖z.val.2‖ ^ 2 ↔ g = 0 ∨ z.val.2 = 0 := by
  rw [← sub_eq_zero, legendreImageHamiltonian_quadraticInteractionLagrangian_sub_eq_mul]
  simp

/-- The Riesz velocity solves the momentum equation when the effective mass is nonzero. -/
theorem linearLegendreMap_quadraticInteractionLagrangian_toDual_symm [CompleteSpace E]
    (hg : 1 + 2 * g ≠ 0) (z : E × StrongDual ℝ E) :
    linearLegendreMap (quadraticInteractionLagrangian g)
      (z.1, (1 + 2 * g)⁻¹ • (toDual ℝ E).symm z.2) = z := by
  rw [quadraticInteractionLagrangian_eq_kinetic_sub_potential]
  exact linearLegendreMap_kinetic_sub_potential_toDual_symm hg 0 z

/-- The Hamiltonian computed using the interacting velocity on the whole phase space. -/
theorem legendreHamiltonian_quadraticInteractionLagrangian [CompleteSpace E]
    (hg : 1 + 2 * g ≠ 0) (z : E × StrongDual ℝ E) :
    legendreHamiltonian (quadraticInteractionLagrangian g)
      (fun p ↦ (1 + 2 * g)⁻¹ • (toDual ℝ E).symm p.2) z = ‖z.2‖ ^ 2 / (2 * (1 + 2 * g)) := by
  rw [quadraticInteractionLagrangian_eq_kinetic_sub_potential]
  simpa using legendreHamiltonian_kinetic_sub_potential hg 0 z

end TauCeti
