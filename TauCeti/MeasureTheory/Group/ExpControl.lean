/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ChartComparison
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Right translations in exponential coordinates

The derivative of the exponential map at zero is the identity.
This gives both Lipschitz bounds on one neighborhood of zero.
Two small exponential coordinates give a uniform bound for their quotient.
-/

public section

open Set Filter TopologicalSpace NormedSpace
open scoped Topology NNReal

namespace MeasureTheory

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private theorem exp_bounds :
    ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ y ∈ U, ‖exp x - exp y‖ ≤ 2 * ‖x - y‖ ∧
      ‖x - y‖ ≤ 2 * ‖exp x - exp y‖ := by
  obtain ⟨U, hu, ht⟩ := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).approximates_deriv_on_nhds
    (c := 1 / 2) (Or.inr (by norm_num))
  refine ⟨U, hu, fun x hx y hy ↦ ?_⟩
  have hl := (abs_norm_sub_norm_le _ _).trans (ht x hx y hy)
  norm_num at hl
  obtain ⟨h₁, h₂⟩ := abs_le.mp hl
  constructor <;> linarith [norm_nonneg (x - y)]

/-- Exponential coordinates on a linear group satisfy a uniform translation bound. -/
theorem exists_controlsTranslations_exp {G : Type*} [Monoid G]
    {V : Submodule ℝ E} {φ : V → G} {ρ : G →* E}
    (he : ∀ x, ρ (φ x) = exp (x : E)) :
    ∃ U ∈ 𝓝 (0 : V), ∃ K : ℝ≥0, ControlsTranslations φ U K := by
  obtain ⟨W, hw, hW⟩ := exp_bounds (E := E)
  have h₁ : (Subtype.val : V → E) ⁻¹' W ∈ 𝓝 (0 : V) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hw
  let f : V × V → E := fun p ↦ exp (-(p.1 : E)) * exp (p.2 : E)
  have hf : Continuous f := (exp_continuous.comp
    (continuous_subtypeVal.comp continuous_fst).neg).mul
      (exp_continuous.comp (continuous_subtypeVal.comp continuous_snd))
  let C := ‖f (0, 0)‖ + 1
  have ht : {p | ‖f p‖ < C} ∈ 𝓝 ((0 : V), (0 : V)) :=
    hf.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  obtain ⟨U, hu, U', hu', hs⟩ := mem_nhds_prod_iff.mp ht
  refine ⟨_, inter_mem h₁ (inter_mem hu hu'), 4 * C.toNNReal, ?_⟩
  rintro g x ⟨hx, hxu, -⟩ y ⟨hy, -⟩ z ⟨hz, -, hzu⟩ w ⟨hw', -⟩ hzx hwy
  have hg : ‖ρ g‖ ≤ (C.toNNReal : ℝ) := by
    have hb : ‖f (x, z)‖ < C := hs (mk_mem_prod hxu hzu)
    have heq : f (x, z) = ρ g := by
      change exp (-(x : E)) * exp (z : E) = _
      rw [← he z, hzx, map_mul, he, ← mul_assoc, ← exp_add_of_commute (Commute.refl _).neg_left,
        neg_add_cancel, exp_zero, one_mul]
    exact heq ▸ hb.le.trans (Real.le_coe_toNNReal _)
  have hm : exp (z : E) - exp (w : E) = (exp (x : E) - exp (y : E)) * ρ g := by
    rw [← he, ← he, ← he, ← he, hzx, hwy, map_mul, map_mul, sub_mul]
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(z : E) - (w : E)‖ ≤ _ * ‖(x : E) - (y : E)‖
  calc
    _ ≤ 2 * ‖exp (z : E) - exp (w : E)‖ := (hW _ hz _ hw').2
    _ ≤ 2 * (‖exp (x : E) - exp (y : E)‖ * ‖ρ g‖) := by rw [hm]; gcongr; exact norm_mul_le _ _
    _ ≤ 2 * (2 * ‖(x : E) - (y : E)‖ * (C.toNNReal : ℝ)) := by
      gcongr
      exact (hW _ hx _ hy).1
    _ = _ := by push_cast; ring

end MeasureTheory
