/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Logic.Function.FactorsThrough

/-!
# Energy on the image of the Legendre map

Fix the spatial jets and any external parameters of a first-order field density. The time
velocity may fail to be determined by the momentum. The energy still gives a Hamiltonian on
the primary constraint set precisely when it is constant on the fibres of the Legendre map.

* `TauCeti.legendreImageHamiltonian` has domain `Set.range (linearLegendreMap L)`. It agrees with
  `TauCeti.legendreHamiltonian` for every choice of a velocity solving the momentum equation.
* `TauCeti.factorsThrough_linearLagrangianEnergy_of_convex` gives a sufficient condition.
  On a convex velocity fibre the derivative of the Lagrangian is the fixed momentum, so the
  mean value inequality makes the energy constant there.

This construction concerns the values of a Hamiltonian. Smoothness of the image, a symplectic
reduction and Hamiltonian evolution require further hypotheses.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {L : E × E → ℝ}

/-- The energy descends to a unique function on the primary constraint set exactly when it
takes the same value at every pair of velocities giving the same phase point. -/
theorem existsUnique_rangeFactorization_eq_linearLagrangianEnergy_iff :
    (∃! H : range (linearLegendreMap L) → ℝ,
      ∀ x, H (rangeFactorization (linearLegendreMap L) x) = linearLagrangianEnergy L x) ↔
    Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L) :=
  Function.existsUnique_rangeFactorization_iff_factorsThrough _ _

/-- The Hamiltonian on the Legendre image. This is the descended energy, with no
constraint multipliers and no extension to momenta outside the image. -/
def legendreImageHamiltonian
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L)) :
    range (linearLegendreMap L) → ℝ :=
  (existsUnique_rangeFactorization_eq_linearLagrangianEnergy_iff.mpr h).exists.choose

/-- Pullback of the Hamiltonian along the Legendre map. -/
@[simp]
theorem legendreImageHamiltonian_rangeFactorization
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L)) (x : E × E) :
    legendreImageHamiltonian h (rangeFactorization (linearLegendreMap L) x) =
      linearLagrangianEnergy L x :=
  (existsUnique_rangeFactorization_eq_linearLagrangianEnergy_iff.mpr h).exists.choose_spec x

/-- A function on the Legendre image is determined by its pullback to velocities. -/
theorem eq_legendreImageHamiltonian_iff
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    {H : range (linearLegendreMap L) → ℝ} :
    H = legendreImageHamiltonian h ↔
      ∀ x, H (rangeFactorization (linearLegendreMap L) x) = linearLagrangianEnergy L x := by
  constructor
  · rintro rfl
    exact legendreImageHamiltonian_rangeFactorization h
  · intro hH
    exact (existsUnique_rangeFactorization_eq_linearLagrangianEnergy_iff.mpr h).unique hH
      (legendreImageHamiltonian_rangeFactorization h)

/-- Evaluate the Hamiltonian at an explicit image point, for any membership proof. -/
@[simp]
theorem legendreImageHamiltonian_mk
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (x : E × E) (hx : linearLegendreMap L x ∈ range (linearLegendreMap L)) :
    legendreImageHamiltonian h ⟨linearLegendreMap L x, hx⟩ = linearLagrangianEnergy L x := by
  rw [show (⟨linearLegendreMap L x, hx⟩ : range (linearLegendreMap L)) =
      rangeFactorization (linearLegendreMap L) x from Subtype.ext
        (subtypeVal_rangeFactorization _ _).symm, legendreImageHamiltonian_rangeFactorization]

/-- Any lift of the momentum at the given phase point computes the same Hamiltonian.
The lift need not recover the original velocity. -/
theorem legendreImageHamiltonian_eq_legendreHamiltonian
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (z : range (linearLegendreMap L)) {w : E × StrongDual ℝ E → E}
    (hw : linearLegendreMap L (z.val.1, w z) = z.val) :
    legendreImageHamiltonian h z = legendreHamiltonian L w z := by
  have hz : rangeFactorization (linearLegendreMap L) (z.val.1, w z) = z := Subtype.ext hw
  exact (congrArg (legendreImageHamiltonian h) hz.symm).trans
    ((legendreImageHamiltonian_rangeFactorization h _).trans (by
      rw [linearLagrangianEnergy_apply, hw, legendreHamiltonian_apply]))

/-- If the velocities giving a fixed momentum form a convex set, differentiability in the
velocity suffices for the energy to descend. Neither a velocity Hessian nor an inverse of
the Legendre map is required. -/
theorem factorsThrough_linearLagrangianEnergy_of_convex
    (hd : ∀ q, Differentiable ℝ fun v ↦ L (q, v))
    (hc : ∀ q p, Convex ℝ {v | (linearLegendreMap L (q, v)).2 = p}) :
    Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L) := by
  rintro ⟨q, u⟩ ⟨r, v⟩ h
  have hq : q = r := by simpa using congrArg Prod.fst h
  subst r
  obtain ⟨p, hu⟩ : ∃ p, (linearLegendreMap L (q, u)).2 = p := ⟨_, rfl⟩
  have hv : (linearLegendreMap L (q, v)).2 = p := (congrArg Prod.snd h.symm).trans hu
  have hb := (hc q p).norm_image_sub_le_of_norm_fderiv_le'
    (f := fun t ↦ L (q, t)) (φ := p) (C := 0) (fun w _ ↦ hd q w)
    (fun w hw ↦ by
      have e : fderiv ℝ (fun t ↦ L (q, t)) w = p :=
        (linearLegendreMap_snd L (q, w)).symm.trans hw
      rw [e, sub_self, norm_zero])
    hu hv
  rw [zero_mul, norm_le_zero_iff, map_sub] at hb
  rw [linearLagrangianEnergy_apply, linearLagrangianEnergy_apply, hu, hv]
  dsimp only
  linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The momentum norm recovers the kinetic energy times twice the mass. The identity
holds on the whole Legendre image with no completeness or nonzero mass assumption. -/
theorem norm_sq_eq_mul_legendreImageHamiltonian_kinetic_sub_potential
    (m : ℝ) (U : F → ℝ) (z : range (linearLegendreMap (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1))) :
    ‖z.val.2‖ ^ 2 = 2 * m *
      (legendreImageHamiltonian
        (factorsThrough_linearLagrangianEnergy_kinetic_sub_potential m U) z - U z.val.1) := by
  obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
  rw [legendreImageHamiltonian_rangeFactorization, subtypeVal_rangeFactorization,
    linearLegendreMap_fst, norm_sq_linearLegendreMap_kinetic_sub_potential]

end TauCeti
