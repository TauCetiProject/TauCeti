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
  On each nontrivial convex velocity fibre, differentiability and the mean value inequality
  make the energy constant. A singleton fibre needs no differentiability assumption.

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
theorem existsUnique_comp_rangeFactorization_eq_linearLagrangianEnergy_iff :
    (∃! H : range (linearLegendreMap L) → ℝ,
      H ∘ rangeFactorization (linearLegendreMap L) = linearLagrangianEnergy L) ↔
    Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L) :=
  Function.existsUnique_comp_rangeFactorization_eq_iff_factorsThrough _ _

/-- The Hamiltonian on the Legendre image. This is the descended energy, with no
constraint multipliers and no extension to momenta outside the image. -/
def legendreImageHamiltonian
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L)) :
    range (linearLegendreMap L) → ℝ :=
  (existsUnique_comp_rangeFactorization_eq_linearLagrangianEnergy_iff.mpr h).exists.choose

/-- Pullback of the Hamiltonian along the Legendre map. -/
@[simp]
theorem legendreImageHamiltonian_rangeFactorization
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L)) (x : E × E) :
    legendreImageHamiltonian h (rangeFactorization (linearLegendreMap L) x) =
      linearLagrangianEnergy L x :=
  congrFun
    (existsUnique_comp_rangeFactorization_eq_linearLagrangianEnergy_iff.mpr h).exists.choose_spec x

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
    exact (existsUnique_comp_rangeFactorization_eq_linearLagrangianEnergy_iff.mpr h).unique
      (funext hH) (funext (legendreImageHamiltonian_rangeFactorization h))

/-- Evaluate the Hamiltonian at an explicit image point, for any membership proof. -/
@[simp]
theorem legendreImageHamiltonian_mk
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (x : E × E) (hx : linearLegendreMap L x ∈ range (linearLegendreMap L)) :
    legendreImageHamiltonian h ⟨linearLegendreMap L x, hx⟩ = linearLagrangianEnergy L x := by
  have he : rangeFactorization (linearLegendreMap L) x = ⟨linearLegendreMap L x, hx⟩ :=
    (rangeFactorization_eq_iff _ _).mpr rfl
  rw [← he, legendreImageHamiltonian_rangeFactorization]

/-- A single velocity lifting the given phase point suffices to compute the Hamiltonian. -/
theorem legendreImageHamiltonian_eq_of_lift
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (z : range (linearLegendreMap L)) {v : E}
    (hv : linearLegendreMap L (z.val.1, v) = z.val) :
    legendreImageHamiltonian h z = z.val.2 v - L (z.val.1, v) := by
  have hz := (rangeFactorization_eq_iff (z.val.1, v) z).mpr hv
  exact (congrArg (legendreImageHamiltonian h) hz.symm).trans
    ((legendreImageHamiltonian_rangeFactorization h _).trans (by
      rw [linearLagrangianEnergy_apply, hv]))

/-- Any choice of velocity solving the momentum equation computes the same Hamiltonian.
The lift need not recover the original velocity. -/
theorem legendreImageHamiltonian_eq_legendreHamiltonian
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (z : range (linearLegendreMap L)) {w : E × StrongDual ℝ E → E}
    (hw : linearLegendreMap L (z.val.1, w z) = z.val) :
    legendreImageHamiltonian h z = legendreHamiltonian L w z := by
  rw [legendreHamiltonian_apply]
  exact legendreImageHamiltonian_eq_of_lift h z hw

/-- On convex momentum fibres, differentiability in the velocity is only needed on
fibres containing two distinct velocities. On a singleton, the energy is already constant. -/
theorem factorsThrough_linearLagrangianEnergy_of_convex
    (hd : ∀ q p, {w | (linearLegendreMap L (q, w)).2 = p}.Nontrivial →
      ∀ v, (linearLegendreMap L (q, v)).2 = p → DifferentiableAt ℝ (fun w ↦ L (q, w)) v)
    (hc : ∀ q p, Convex ℝ {v | (linearLegendreMap L (q, v)).2 = p}) :
    Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L) := by
  rintro ⟨q, u⟩ ⟨r, v⟩ h
  have hq : q = r := by simpa using congrArg Prod.fst h
  subst r
  by_cases huv : u = v
  · subst v
    rfl
  obtain ⟨p, hu⟩ : ∃ p, (linearLegendreMap L (q, u)).2 = p := ⟨_, rfl⟩
  have hv : (linearLegendreMap L (q, v)).2 = p := (congrArg Prod.snd h.symm).trans hu
  have hb := (hc q p).norm_image_sub_le_of_norm_fderiv_le'
    (f := fun t ↦ L (q, t)) (φ := p) (C := 0) (hd q p ⟨u, hu, v, hv, huv⟩)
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
theorem norm_sq_snd_eq_mul_sub_of_kinetic_sub_potential
    (m : ℝ) (U : F → ℝ) (z : range (linearLegendreMap (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1))) :
    ‖z.val.2‖ ^ 2 = 2 * m *
      (legendreImageHamiltonian
        (factorsThrough_linearLagrangianEnergy_kinetic_sub_potential m U) z - U z.val.1) := by
  obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
  rw [legendreImageHamiltonian_rangeFactorization, subtypeVal_rangeFactorization,
    linearLegendreMap_fst, norm_sq_linearLegendreMap_snd_kinetic_sub_potential]

/-- On the Legendre image of a particle of any real mass, its Hamiltonian equals the
potential precisely when the momentum vanishes. -/
theorem legendreImageHamiltonian_kinetic_sub_potential_eq_potential_iff
    (m : ℝ) (U : F → ℝ) (z : range (linearLegendreMap (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1))) :
    legendreImageHamiltonian
        (factorsThrough_linearLagrangianEnergy_kinetic_sub_potential m U) z = U z.val.1 ↔
      z.val.2 = 0 := by
  constructor
  · intro hz
    have he := norm_sq_snd_eq_mul_sub_of_kinetic_sub_potential m U z
    rw [hz, sub_self, mul_zero] at he
    simpa using he
  · obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
    rw [subtypeVal_rangeFactorization, legendreImageHamiltonian_rangeFactorization,
      linearLegendreMap_fst]
    intro hz
    rw [← sub_eq_zero, linearLagrangianEnergy_sub_eq_half_pairing_kinetic_sub_potential,
      hz, zero_apply, zero_div]

end TauCeti
