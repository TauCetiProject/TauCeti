/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Legendre.Image
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Velocity-independent interactions on the primary constraint set

For `K(q,v) = L(q,v) + U(q)`, the Legendre maps agree. This preserves every inverse where it
exists, as well as the full set of velocities over each admissible momentum in the singular
case. Conversely, for densities differentiable in the velocity, equality of the Legendre maps
forces the difference to depend only on the configuration.

If the energy descends for one density it descends for both. On their common Legendre image
the Hamiltonians differ by `−U(q)`. The integral version allows the Lagrangians, interaction
and phase points to vary over a spatial slice, for instance through the spatial jets of a field.
-/

public section

open Set MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L K : E × E → ℝ}

/-- Adding a velocity-independent density does not change the Legendre map, even at points
of nondifferentiability. -/
theorem linearLegendreMap_add_comp_fst (L : E × E → ℝ) (U : E → ℝ) :
    linearLegendreMap (fun x ↦ L x + U x.1) = linearLegendreMap L := by
  funext x
  refine Prod.ext (by simp) ?_
  rw [linearLegendreMap_snd, linearLegendreMap_snd]
  exact fderiv_add_const (f := fun v ↦ L (x.1, v)) (U x.1)

/-- For densities differentiable in the time velocity, equality of momenta characterizes
velocity-independent interactions. No regularity in the configuration is needed. -/
theorem linearLegendreMap_eq_iff_exists_add_comp_fst
    (hK : ∀ q, Differentiable ℝ fun v ↦ K (q, v))
    (hL : ∀ q, Differentiable ℝ fun v ↦ L (q, v)) :
    linearLegendreMap K = linearLegendreMap L ↔
      ∃ U : E → ℝ, K = fun x ↦ L x + U x.1 := by
  constructor
  · intro h
    have shift (q : E) := isOpen_univ.exists_eq_add_of_fderiv_eq isPreconnected_univ
      (hK q).differentiableOn (hL q).differentiableOn (fun v _ ↦ by
        have he := congrArg Prod.snd (congrFun h (q, v))
        rw [linearLegendreMap_snd, linearLegendreMap_snd] at he
        exact he)
    choose U hU using shift
    refine ⟨U, ?_⟩
    funext ⟨q, v⟩
    exact hU q (mem_univ v)
  · rintro ⟨U, rfl⟩
    exact linearLegendreMap_add_comp_fst L U

/-- The interaction identity for the usual Hamiltonian formula with the same velocity map.
Any inverse of the original momentum map remains an inverse by
`TauCeti.linearLegendreMap_add_comp_fst`. -/
theorem legendreHamiltonian_add_comp_fst (L : E × E → ℝ) (U : E → ℝ)
    (w : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) :
    legendreHamiltonian (fun x ↦ L x + U x.1) w z = legendreHamiltonian L w z - U z.1 := by
  rw [legendreHamiltonian_apply, legendreHamiltonian_apply, sub_add_eq_sub_sub]

/-- Interaction energy before passing to the image. -/
theorem linearLagrangianEnergy_add_comp_fst (L : E × E → ℝ) (U : E → ℝ) (x : E × E) :
    linearLagrangianEnergy (fun y ↦ L y + U y.1) x = linearLagrangianEnergy L x - U x.1 := by
  rw [linearLagrangianEnergy_apply, linearLagrangianEnergy_apply,
    linearLegendreMap_add_comp_fst, sub_add_eq_sub_sub]

/-- The interaction preserves and reflects single-valuedness on the constraint set. -/
theorem linearLagrangianEnergy_add_comp_fst_factorsThrough_iff (L : E × E → ℝ) (U : E → ℝ) :
    Function.FactorsThrough (linearLagrangianEnergy (fun x ↦ L x + U x.1))
        (linearLegendreMap (fun x ↦ L x + U x.1)) ↔
      Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L) := by
  rw [linearLegendreMap_add_comp_fst]
  simp only [Function.FactorsThrough, linearLagrangianEnergy_add_comp_fst]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply forall_congr'
  intro h
  have he : x.1 = y.1 := by simpa using congrArg Prod.fst h
  rw [he, sub_left_inj]

/-- At the same admissible phase point the Hamiltonian interaction is the negative of the
Lagrangian interaction. This also holds for a singular kinetic term. -/
theorem legendreImageHamiltonian_add_comp_fst
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (U : E → ℝ) (z : range (linearLegendreMap L)) :
    legendreImageHamiltonian ((linearLagrangianEnergy_add_comp_fst_factorsThrough_iff L U).mpr h)
      ⟨z.val, by rw [linearLegendreMap_add_comp_fst]; exact z.property⟩ =
      legendreImageHamiltonian h z - U z.val.1 := by
  obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
  simp only [subtypeVal_rangeFactorization]
  let K := fun x ↦ L x + U x.1
  have he : linearLegendreMap K x = linearLegendreMap L x :=
    congrFun (linearLegendreMap_add_comp_fst L U) x
  have hz : (⟨linearLegendreMap L x, he ▸ mem_range_self x⟩ : range (linearLegendreMap K)) =
      rangeFactorization (linearLegendreMap K) x := Subtype.ext he.symm
  rw [hz, legendreImageHamiltonian_rangeFactorization, legendreImageHamiltonian_rangeFactorization,
    linearLegendreMap_fst]
  exact linearLagrangianEnergy_add_comp_fst L U x

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {L : X → E × E → ℝ} (U : X → E → ℝ)
variable (h : ∀ x, Function.FactorsThrough (linearLagrangianEnergy (L x)) (linearLegendreMap (L x)))
variable (z : ∀ x, range (linearLegendreMap (L x)))

/-- An integrable Hamiltonian remains integrable after an integrable interaction
independent of the velocity. -/
theorem integrable_legendreImageHamiltonian_add_comp_fst
    (h₀ : Integrable (fun x ↦ legendreImageHamiltonian (h x) (z x)) μ)
    (hU : Integrable (fun x ↦ U x (z x).val.1) μ) :
    Integrable (fun x ↦ legendreImageHamiltonian
      ((linearLagrangianEnergy_add_comp_fst_factorsThrough_iff (L x) (U x)).mpr (h x))
      ⟨(z x).val, by rw [linearLegendreMap_add_comp_fst]; exact (z x).property⟩) μ := by
  refine (h₀.sub hU).congr (.of_forall fun x ↦ ?_)
  exact (legendreImageHamiltonian_add_comp_fst (h x) (U x) (z x)).symm

/-- The integrated Hamiltonian decreases by the integral of the added density.
The phase field takes values in the pointwise Legendre image. -/
theorem integral_legendreImageHamiltonian_add_comp_fst
    (h₀ : Integrable (fun x ↦ legendreImageHamiltonian (h x) (z x)) μ)
    (hU : Integrable (fun x ↦ U x (z x).val.1) μ) :
    (∫ x, legendreImageHamiltonian
      ((linearLagrangianEnergy_add_comp_fst_factorsThrough_iff (L x) (U x)).mpr (h x))
      ⟨(z x).val, by rw [linearLegendreMap_add_comp_fst]; exact (z x).property⟩ ∂μ) =
      (∫ x, legendreImageHamiltonian (h x) (z x) ∂μ) - ∫ x, U x (z x).val.1 ∂μ := by
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (integral_sub h₀ hU)
  exact legendreImageHamiltonian_add_comp_fst (h x) (U x) (z x)

end Integral

end TauCeti
