/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Divergence
public import TauCeti.Geometry.Variational.Maxwell.Sector
import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Tactic.Ring

/-!
# Electric energy relative to a Coulomb reference

Write the electric part of the Hamiltonian density as `‖F‖²/2 - A₀ div F` and subtract
its value at the reference pair. In the difference, the terms linear in the electric
perturbation combine into a divergence. This uses the same scalar potential for the
multiplier and for the electric background. The Gauss term multiplying the perturbation
of the scalar potential remains.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped ContDiff RealInnerProductSpace Real

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b : ContDiffBump (0 : ℝ³)) (c : ℝ)

/-- The charge density of the reference as a Schwartz function. -/
def referenceCharge : 𝓢(ℝ³, ℝ) :=
  (hasCompactSupport_trace_fderiv_electricField b c).toSchwartzMap (by
    have h := (traceCLM ℝ ℝ³).contDiff (n := ∞) |>.comp
      ((contDiff_electricField b c).fderiv_right (m := ∞) le_rfl)
    simpa only [Function.comp_def, traceCLM_apply] using h)

theorem referenceCharge_apply (x : ℝ³) :
    referenceCharge b c x = LinearMap.trace ℝ ℝ³ (fderiv ℝ (electricField b c) x : ℝ³ →ₗ[ℝ] ℝ³) :=
  (rfl)

theorem referenceCharge_add_divergenceCLM_apply (u : 𝓢(ℝ³, ℝ³)) (x : ℝ³) :
    (referenceCharge b c + divergenceCLM ℝ³ u) x =
      LinearMap.trace ℝ ℝ³ (fderiv ℝ (electricField b c + ⇑u) x : ℝ³ →ₗ[ℝ] ℝ³) := by
  simp only [add_apply, referenceCharge_apply, divergenceCLM_apply, trace_fderiv_electricField_add]

@[simp]
theorem referenceCharge_zero : referenceCharge b 0 = 0 := by
  refine SchwartzMap.ext fun x ↦ ?_
  simp [referenceCharge_apply]

theorem referenceCharge_eq_zero_of_lt_norm {x : ℝ³} (hx : b.rOut < ‖x‖) :
    referenceCharge b c x = 0 := by
  rw [referenceCharge_apply, trace_fderiv_electricField_eq_zero_of_lt_norm b c hx]

theorem integral_referenceCharge_add_divergenceCLM (u : 𝓢(ℝ³, ℝ³)) :
    ∫ x, (referenceCharge b c + divergenceCLM ℝ³ u) x = 4 * π * c := by
  simp_rw [referenceCharge_add_divergenceCLM_apply]
  exact integral_trace_fderiv_of_mem_sector ((mem_sector_iff b c).mpr ⟨u, rfl⟩)

/-- Changes in the electric field and in the scalar multiplier, respectively. -/
abbrev Perturbation := 𝓢(ℝ³, ℝ³) × 𝓢(ℝ³, ℝ)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Electric Hamiltonian density `‖F‖²/2 − a div F` on a finite-dimensional real normed space. -/
def electricHamiltonianDensity (F : E → E) (a : E → ℝ) (x : E) : ℝ :=
  ‖F x‖ ^ 2 / 2 - a x * traceCLM ℝ E (fderiv ℝ F x)

theorem electricHamiltonianDensity_apply (F : E → E) (a : E → ℝ) (x : E) :
    electricHamiltonianDensity F a x =
      ‖F x‖ ^ 2 / 2 - a x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by
  rw [electricHamiltonianDensity, traceCLM_apply]

end

/-- Pointwise difference of the two densities, before integration. -/
def relativeDensity (z : Perturbation) (x : ℝ³) : ℝ :=
  electricHamiltonianDensity (electricField b c + ⇑z.1) (potential b c + ⇑z.2) x -
    electricHamiltonianDensity (electricField b c) (potential b c) x

theorem relativeDensity_apply (z : Perturbation) (x : ℝ³) :
    relativeDensity b c z x =
      electricHamiltonianDensity (electricField b c + ⇑z.1) (potential b c + ⇑z.2) x -
        electricHamiltonianDensity (electricField b c) (potential b c) x :=
  (rfl)

@[simp]
theorem relativeDensity_zero : relativeDensity b c 0 = 0 := by
  funext x
  simp [relativeDensity_apply]

/-- For perturbations `(u, φ)` and reference pair `(E₀, Φ₀)`, the relative density is
`‖u‖²/2 − φ (div E₀ + div u) − div (Φ₀ u)`. The vector field `Φ₀ u` is Schwartz. -/
theorem relativeDensity_eq_sub_divergence (z : Perturbation) (x : ℝ³) :
    relativeDensity b c z x = ‖z.1 x‖ ^ 2 / 2 -
      z.2 x * (referenceCharge b c + divergenceCLM ℝ³ z.1) x -
      divergenceCLM ℝ³ (smulLeftCLM ℝ³ (potential b c) z.1) x := by
  rw [relativeDensity_apply, electricHamiltonianDensity_apply, electricHamiltonianDensity_apply,
    Pi.add_apply, Pi.add_apply, norm_add_sq_real, referenceCharge_add_divergenceCLM_apply,
    trace_fderiv_electricField_add, divergenceCLM_smulLeftCLM_apply
      (hasTemperateGrowth_potential b c), divergenceCLM_apply, electricField_apply,
    inner_neg_left, inner_gradient_left]
  ring

end TauCeti.Maxwell
