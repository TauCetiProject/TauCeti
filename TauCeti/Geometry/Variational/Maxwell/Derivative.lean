/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Maxwell.Energy
import TauCeti.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel

/-!
# First variation of the electric Hamiltonian

Compute the derivative in the Schwartz topology. The energy itself factors through
the L² representatives of the electric perturbation, multiplier perturbation and
divergence. Integrating by parts in the derivative puts both Euler coefficients
back in Schwartz space.
-/

public section

noncomputable section

open MeasureTheory Filter SchwartzMap ContinuousLinearMap
open scoped RealInnerProductSpace Gradient

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b : ContDiffBump (0 : ℝ³)) (c : ℝ)

private def electricL2 : Perturbation →L[ℝ] Lp ℝ³ 2 (volume : Measure ℝ³) :=
  (toLpCLM ℝ ℝ³ 2 volume).comp (fst ℝ _ _)

private def multiplierL2 : Perturbation →L[ℝ] Lp ℝ 2 (volume : Measure ℝ³) :=
  (toLpCLM ℝ ℝ 2 volume).comp (snd ℝ _ _)

private def divergenceL2 : Perturbation →L[ℝ] Lp ℝ 2 (volume : Measure ℝ³) :=
  (toLpCLM ℝ ℝ 2 volume).comp ((divergenceCLM ℝ³).comp (fst ℝ _ _))

/-- Pair the electric Euler coefficient and the negative Gauss density with a test pair. -/
def firstVariation (z : Perturbation) : Perturbation →L[ℝ] ℝ :=
  (innerSL ℝ ((z.1 + gradientCLM ℝ³ z.2).toLp 2 volume)).comp electricL2 -
    (innerSL ℝ ((referenceCharge b c + divergenceCLM ℝ³ z.1).toLp 2 volume)).comp multiplierL2

theorem firstVariation_apply (z w : Perturbation) :
    firstVariation b c z w = (∫ x, ⟪z.1 x + ∇ z.2 x, w.1 x⟫) -
      ∫ x, w.2 x * LinearMap.trace ℝ ℝ³
        (fderiv ℝ (electric b c + ⇑z.1) x : ℝ³ →ₗ[ℝ] ℝ³) := by
  rw [firstVariation, sub_apply, comp_apply, comp_apply]
  simp only [electricL2, multiplierL2, comp_apply, coe_fst', coe_snd', toLpCLM_apply]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm (w.2.toLp 2 volume) _,
    (z.1 + gradientCLM ℝ³ z.2).toLp_of_ne_zero two_ne_zero,
    L2.toLp_inner_of_ae_eq _ (w.1.coeFn_toLp two_ne_zero volume),
    w.2.toLp_of_ne_zero two_ne_zero, L2.toLp_inner_of_ae_eq _
      ((referenceCharge b c + divergenceCLM ℝ³ z.1).coeFn_toLp two_ne_zero volume)]
  simp only [Real.inner_apply, add_apply, gradientCLM_apply, ← charge_add_divergenceCLM_apply]

private theorem firstVariation_eq_inner (z w : Perturbation) :
    firstVariation b c z w = ⟪electricL2 z, electricL2 w⟫ -
      (⟪multiplierL2 z, divergenceL2 w⟫ +
        ⟪multiplierL2 w, (referenceCharge b c).toLp 2 volume + divergenceL2 z⟫) := by
  rw [firstVariation, sub_apply, comp_apply, comp_apply, innerSL_apply_apply, innerSL_apply_apply]
  simp only [electricL2, multiplierL2, divergenceL2, comp_apply, coe_fst', coe_snd',
    ← toLpCLM_apply (𝕜 := ℝ), map_add, inner_add_left]
  simp only [toLpCLM_apply, inner_toLp_divergenceCLM]
  rw [inner_add_right, real_inner_comm (w.2.toLp 2 volume) _,
    real_inner_comm (w.2.toLp 2 volume) ((divergenceCLM ℝ³ z.1).toLp 2 volume)]
  abel

/-- Simultaneously vary the electric field and the scalar multiplier. -/
theorem hasFDerivAt_energy (z : Perturbation) :
    HasFDerivAt (energy b c) (firstVariation b c z) z := by
  let I := ContinuousLinearMap.id ℝ (Lp ℝ³ 2 (volume : Measure ℝ³))
  let q := (referenceCharge b c).toLp 2 volume
  have hK := (I.hasFDerivAt_norm_sq_div_two (electricL2 z)).comp z electricL2.hasFDerivAt
  let M := multiplierL2.prod divergenceL2
  let p := (0, q) + M z
  have hM : HasFDerivAt (fun y ↦ (0, q) + M y) M z :=
    M.hasFDerivAt.const_add (0, q)
  have hP := (isBoundedBilinearMap_inner (𝕜 := ℝ)).hasFDerivAt p |>.comp z hM
  refine ((hK.sub hP).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards with y
    rw [energy_eq_norm_sub_inner]
    simp only [I, M, q, electricL2, multiplierL2, divergenceL2, Function.comp_apply,
      id_apply, Pi.sub_apply, comp_apply, coe_fst', coe_snd', ← toLpCLM_apply (𝕜 := ℝ),
      map_add, ContinuousLinearMap.prod_apply, Prod.fst_add, Prod.snd_add, zero_add]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [firstVariation_eq_inner, sub_apply, comp_apply, comp_apply,
      IsBoundedBilinearMap.deriv_apply]
    simp only [p, M, ContinuousLinearMap.prod_apply, Prod.fst_add, Prod.snd_add, zero_add]
    rfl

end TauCeti.Maxwell
