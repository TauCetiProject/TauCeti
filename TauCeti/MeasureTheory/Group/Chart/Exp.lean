/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Chart.Comparison
public import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.Lipschitz
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Right translations in exponential coordinates

Exponential coordinates through a monoid homomorphism satisfy `ControlsTranslations`
on some neighborhood of zero. This supplies the translation estimate for
`mulEquivHaarChar_eq_abs_det` in an exponential chart.
-/

public section

open Set Filter TopologicalSpace NormedSpace
open scoped Topology NNReal

namespace MeasureTheory

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

-- Mathlib states its exponential identities for Banach algebras over ℚ.
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Exponential coordinates on a linear group satisfy a uniform translation bound. -/
theorem exists_controlsTranslations_exp {G : Type*} [Monoid G]
    {V : Submodule ℝ E} {φ : V → G} {ρ : G →* E}
    (he : ∀ x, ρ (φ x) = exp (x : E)) :
    ∃ U ∈ 𝓝 (0 : V), ∃ K : ℝ≥0, ControlsTranslations φ U K := by
  obtain ⟨W, hw, hW⟩ := exists_exp_bounds_nhds_zero (E := E)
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
  apply controlsTranslations_iff.mpr
  rintro g x ⟨hx, hxu, -⟩ y ⟨hy, -⟩ z ⟨hz, -, hzu⟩ w ⟨hw', -⟩ hzx hwy
  have hmul (u v : V) (h : φ v = φ u * g) : exp (v : E) = exp (u : E) * ρ g := by
    simpa only [map_mul, he] using congrArg ρ h
  have hg : ‖ρ g‖ ≤ (C.toNNReal : ℝ) := by
    have hb : ‖f (x, z)‖ < C := hs (mk_mem_prod hxu hzu)
    have hinv : exp (-(x : E)) * exp (x : E) = 1 := by
      rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
    have heq : f (x, z) = ρ g := by
      simp only [f, hmul x z hzx, ← mul_assoc, hinv, one_mul]
    exact heq ▸ hb.le.trans (Real.le_coe_toNNReal _)
  have hm : exp (z : E) - exp (w : E) = (exp (x : E) - exp (y : E)) * ρ g := by
    rw [hmul x z hzx, hmul y w hwy, sub_mul]
  rw [dist_eq_norm, dist_eq_norm]
  simp only [← Submodule.norm_coe, Submodule.coe_sub]
  calc
    _ ≤ 2 * ‖exp (z : E) - exp (w : E)‖ := (hW _ hz _ hw').2
    _ ≤ 2 * (‖exp (x : E) - exp (y : E)‖ * ‖ρ g‖) := by rw [hm]; gcongr; exact norm_mul_le _ _
    _ ≤ 2 * (2 * ‖(x : E) - (y : E)‖ * (C.toNNReal : ℝ)) := by
      gcongr
      exact (hW _ hx _ hy).1
    _ = _ := by push_cast; ring

end MeasureTheory
