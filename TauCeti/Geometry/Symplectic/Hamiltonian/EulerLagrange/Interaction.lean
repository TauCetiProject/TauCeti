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
    refine ⟨fun q ↦ K (q, 0) - L (q, 0), ?_⟩
    funext ⟨q, v⟩
    have hd (w) : fderiv ℝ ((fun u ↦ K (q, u)) - fun u ↦ L (q, u)) w = 0 := by
      have he := congrArg Prod.snd (congrFun h (q, w))
      rw [linearLegendreMap_snd, linearLegendreMap_snd] at he
      rw [fderiv_sub (hK q w) (hL q w), sub_eq_zero]
      exact he
    have he := is_const_of_fderiv_eq_zero ((hK q).sub (hL q)) hd v 0
    exact (sub_eq_iff_eq_add'.mp he)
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
theorem primaryHamiltonian_add_comp_fst
    (h : Function.FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (U : E → ℝ) (z : range (linearLegendreMap L)) :
    primaryHamiltonian ((linearLagrangianEnergy_add_comp_fst_factorsThrough_iff L U).mpr h)
      ⟨z.val, by rw [linearLegendreMap_add_comp_fst]; exact z.property⟩ =
      primaryHamiltonian h z - U z.val.1 := by
  obtain ⟨_, x, rfl⟩ := z
  let K := fun x ↦ L x + U x.1
  have he : linearLegendreMap K x = linearLegendreMap L x :=
    congrFun (linearLegendreMap_add_comp_fst L U) x
  have hz : (⟨linearLegendreMap L x, he ▸ mem_range_self x⟩ : range (linearLegendreMap K)) =
      rangeFactorization (linearLegendreMap K) x := Subtype.ext he.symm
  rw [hz, primaryHamiltonian_rangeFactorization]
  change _ = primaryHamiltonian h (rangeFactorization (linearLegendreMap L) x) -
    U (linearLegendreMap L x).1
  rw [primaryHamiltonian_rangeFactorization, linearLegendreMap_fst]
  exact linearLagrangianEnergy_add_comp_fst L U x

/-- Comparison of the integrated Hamiltonians at a phase field valued in the pointwise
Legendre image. Integrability of the perturbed Hamiltonian follows from the two inputs. -/
theorem integral_primaryHamiltonian_add_comp_fst {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : X → E × E → ℝ} (U : X → E → ℝ)
    (h : ∀ x, Function.FactorsThrough (linearLagrangianEnergy (L x)) (linearLegendreMap (L x)))
    (z : ∀ x, range (linearLegendreMap (L x)))
    (h₀ : Integrable (fun x ↦ primaryHamiltonian (h x) (z x)) μ)
    (hU : Integrable (fun x ↦ U x (z x).val.1) μ) :
    let H := fun x ↦ primaryHamiltonian
      ((linearLagrangianEnergy_add_comp_fst_factorsThrough_iff (L x) (U x)).mpr (h x))
      ⟨(z x).val, by rw [linearLegendreMap_add_comp_fst]; exact (z x).property⟩
    Integrable H μ ∧ (∫ x, H x ∂μ) =
      (∫ x, primaryHamiltonian (h x) (z x) ∂μ) - ∫ x, U x (z x).val.1 ∂μ := by
  intro H
  have he : H = fun x ↦ primaryHamiltonian (h x) (z x) - U x (z x).val.1 :=
    funext fun x ↦ primaryHamiltonian_add_comp_fst (h x) (U x) (z x)
  rw [he]
  exact ⟨h₀.sub hU, integral_sub h₀ hU⟩

end TauCeti
