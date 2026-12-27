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

The electric Hamiltonian density is `‖F‖²/2 − A₀ div F`. Subtracting its value at the
reference pair `(E₀, Φ₀)`, where `E₀ = −∇Φ₀`, gives the relative density. For a perturbation
`(u, φ)`, the terms linear in `u` alone combine into `−div (Φ₀ u)`. The multiplier
perturbation `φ` couples to the total charge density `div (E₀ + u)`.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped ContDiff RealInnerProductSpace Real

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b : ContDiffBump (0 : ℝ³)) (c : ℝ)

/-- The charge density of the reference as a Schwartz function. -/
def referenceChargeDensity : 𝓢(ℝ³, ℝ) :=
  (hasCompactSupport_trace_fderiv_referenceField b c).toSchwartzMap (by
    have h := (traceCLM ℝ ℝ³).contDiff (n := ∞) |>.comp
      ((contDiff_referenceField b c).fderiv_right (m := ∞) le_rfl)
    simpa only [Function.comp_def, traceCLM_apply] using h)

theorem referenceChargeDensity_apply (x : ℝ³) :
    referenceChargeDensity b c x =
      LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c) x : ℝ³ →ₗ[ℝ] ℝ³) :=
  (rfl)

theorem referenceChargeDensity_add_divergenceCLM_apply (u : 𝓢(ℝ³, ℝ³)) (x : ℝ³) :
    (referenceChargeDensity b c + divergenceCLM ℝ³ u) x =
      LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c + ⇑u) x : ℝ³ →ₗ[ℝ] ℝ³) := by
  simp only [add_apply, referenceChargeDensity_apply, divergenceCLM_apply,
    trace_fderiv_referenceField_add]

@[simp]
theorem referenceChargeDensity_zero : referenceChargeDensity b 0 = 0 := by
  refine SchwartzMap.ext fun x ↦ ?_
  simp [referenceChargeDensity_apply]

theorem referenceChargeDensity_eq_zero_of_lt_norm {x : ℝ³} (hx : b.rOut < ‖x‖) :
    referenceChargeDensity b c x = 0 := by
  rw [referenceChargeDensity_apply, trace_fderiv_referenceField_eq_zero_of_lt_norm b c hx]

/-- Adding a Schwartz perturbation to the reference field leaves the total charge at `4πc`. -/
theorem integral_referenceChargeDensity_add_divergenceCLM (u : 𝓢(ℝ³, ℝ³)) :
    ∫ x, (referenceChargeDensity b c + divergenceCLM ℝ³ u) x = 4 * π * c := by
  simp_rw [referenceChargeDensity_add_divergenceCLM_apply]
  exact integral_trace_fderiv_of_mem_fluxSector ((mem_fluxSector_iff b c).mpr ⟨u, rfl⟩)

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

/-- For `z = (u, φ)`, the value of `electricHamiltonianDensity` at `(E₀ + u, Φ₀ + φ)`
minus its value at the reference pair `(E₀, Φ₀)`, evaluated at `x`. -/
def relativeDensity (z : ReferencePerturbation) (x : ℝ³) : ℝ :=
  electricHamiltonianDensity (referenceField b c + ⇑z.1) (referencePotential b c + ⇑z.2) x -
    electricHamiltonianDensity (referenceField b c) (referencePotential b c) x

theorem relativeDensity_apply (z : ReferencePerturbation) (x : ℝ³) :
    relativeDensity b c z x =
      electricHamiltonianDensity (referenceField b c + ⇑z.1) (referencePotential b c + ⇑z.2) x -
        electricHamiltonianDensity (referenceField b c) (referencePotential b c) x :=
  (rfl)

@[simp]
theorem relativeDensity_zero : relativeDensity b c 0 = 0 := by
  funext x
  simp [relativeDensity_apply]

/-- For perturbations `(u, φ)` and reference pair `(E₀, Φ₀)`, the relative density is
`‖u‖²/2 − φ (div E₀ + div u) − div (Φ₀ u)`. The vector field `Φ₀ u` is Schwartz. -/
theorem relativeDensity_eq_sub_divergence (z : ReferencePerturbation) (x : ℝ³) :
    relativeDensity b c z x = ‖z.1 x‖ ^ 2 / 2 -
      z.2 x * (referenceChargeDensity b c + divergenceCLM ℝ³ z.1) x -
      divergenceCLM ℝ³ (smulLeftCLM ℝ³ (referencePotential b c) z.1) x := by
  rw [relativeDensity_apply, electricHamiltonianDensity_apply, electricHamiltonianDensity_apply,
    Pi.add_apply, Pi.add_apply, norm_add_sq_real, referenceChargeDensity_add_divergenceCLM_apply,
    trace_fderiv_referenceField_add, divergenceCLM_smulLeftCLM_apply
      (hasTemperateGrowth_referencePotential b c), divergenceCLM_apply, referenceField_apply,
    inner_neg_left, inner_gradient_left]
  ring

end TauCeti.Maxwell
