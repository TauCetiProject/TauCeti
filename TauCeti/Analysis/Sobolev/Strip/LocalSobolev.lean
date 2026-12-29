/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The Sobolev inequality on balls of the plane

For `1 ≤ p` and `1 / p ≤ 1 / q + 1 / 2`, the `L^q` norm of a `C¹` map `ξ` of the plane over a ball
of radius `1` is at most a constant times the `Lᵖ` norm of its jet `(ξ, ∂ₛξ, ∂ₜξ)` over the ball of
radius `2` with the same centre, and the constant does not depend on the centre
(`TauCeti.StripSobolev.exists_eLpNorm_restrict_ball_le`). No decay or periodicity of `ξ` is
assumed.

The Gagliardo–Nirenberg–Sobolev inequality of Mathlib concerns compactly supported maps, so it is
applied to the product of the translate `ξ (· + a)` with a bump function supported in the ball of
radius `2` and equal to `1` on the ball of radius `1`. The exponent is first lowered to some
`r < 2` with `1 / r - 1 / 2 ≤ 1 / q`, by Hölder's inequality on the bounded ball.

The cylinder `ℝ × S¹` is covered by translates of such balls, which gives its Sobolev embedding in
`TauCeti.Analysis.Sobolev.Cylinder.SobolevEmbedding`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev spaces*, 2nd ed., Academic Press (2003), Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For `1 ≤ p` and `1 / p ≤ 1 / q + 1 / 2` there is an exponent `1 ≤ r < 2` with `r ≤ p` and
`1 / r - 1 / 2 ≤ 1 / q`, to which the Gagliardo–Nirenberg–Sobolev inequality in the plane
applies. -/
private theorem exists_exponent_lt_two {p q : ℝ≥0} (hp : 1 ≤ p) (hq : q ≠ 0)
    (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) :
    ∃ r : ℝ≥0, 1 ≤ r ∧ r < 2 ∧ r ≤ p ∧ (r : ℝ)⁻¹ - 2⁻¹ ≤ (q : ℝ)⁻¹ := by
  have hq₀ : 0 < q⁻¹ := inv_pos.2 (pos_iff_ne_zero.2 hq)
  have hm : 0 < min 1 (q⁻¹ + 2⁻¹) := by positivity
  refine ⟨(min 1 (q⁻¹ + 2⁻¹))⁻¹, (one_le_inv₀ hm).2 (min_le_left _ _), ?_, ?_, ?_⟩
  · rw [inv_lt_comm₀ hm two_pos]
    exact lt_min (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num) (lt_add_of_pos_left _ hq₀)
  · rw [inv_le_comm₀ hm (zero_lt_one.trans_le hp)]
    exact le_min (inv_le_one_of_one_le₀ hp) hpq
  · rw [NNReal.coe_inv, inv_inv, sub_le_iff_le_add]
    exact_mod_cast min_le_right _ _

/-- **The Sobolev inequality on balls of the plane.** For `1 ≤ p` and `1 / p ≤ 1 / q + 1 / 2` the
`L^q` norm of a `C¹` map over a ball of radius `1` is at most a constant times the `Lᵖ` norm of
its jet over the ball of radius `2` with the same centre, with a constant independent of the
centre. -/
theorem exists_eLpNorm_restrict_ball_le {p q : ℝ≥0} (hp : 1 ≤ p) (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) :
    ∃ C : ℝ≥0, ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 1 ξ → ∀ a : ℝ × ℝ,
      eLpNorm ξ q (volume.restrict (ball a 1)) ≤
        C * eLpNorm (jet ξ) p (volume.restrict (ball a 2)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun ξ hξ a ↦ by simp [eLpNorm_exponent_zero hξ.continuous.aestronglyMeasurable]⟩
  obtain ⟨r, hr₁, hr₂, hrp, hrq⟩ := exists_exponent_lt_two hp hq hpq
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨K, hK⟩ := (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  set A : ℝ≥0 := eLpNormLESNormFDerivOfLeConst V volume (ball (0 : ℝ × ℝ) 2) r q
  obtain ⟨b, hb⟩ := exists_eLpNorm_restrict_le_mul_eLpNorm_restrict (E := V × V × V)
    (μ := (volume : Measure (ℝ × ℝ))) (V := ball 0 2) measure_ball_lt_top.ne subset_rfl
    (ENNReal.coe_le_coe.2 hrp)
  refine ⟨A * ((K + 2).toNNReal * b), fun ξ hξ a ↦ ?_⟩
  have hη : ContDiff ℝ 1 fun z ↦ ξ (z + a) := hξ.comp (contDiff_id.add contDiff_const)
  set u : ℝ × ℝ → V := fun z ↦ χ z • ξ (z + a)
  have hu : ContDiff ℝ 1 u := hχ.smul hη
  have hχs : tsupport χ ⊆ ball 0 2 :=
    χ.tsupport_eq.trans_subset (closedBall_subset_ball (by norm_num))
  calc eLpNorm ξ q (volume.restrict (ball a 1))
      = eLpNorm (fun z ↦ ξ (z + a)) q (volume.restrict (ball 0 1)) := by
        simpa using (eLpNorm_comp_add_right_restrict_preimage (mu := volume) (p := q) ξ a
          (ball a 1)).symm
    _ = eLpNorm u q (volume.restrict (ball 0 1)) := by
        refine eLpNorm_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ ?_)
        simp only [u, χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
    _ ≤ eLpNorm u q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ A * eLpNorm (fderiv ℝ u) r volume :=
        eLpNorm_le_eLpNorm_fderiv_of_le volume hu
          ((subset_tsupport u).trans ((tsupport_smul_subset_left _ _).trans hχs)) hr₁
          (by simpa using hr₂) (by simpa using hrq) isBounded_ball
    _ ≤ A * (ENNReal.ofReal (K + 2) *
          eLpNorm (fun z ↦ jet ξ (z + a)) r (volume.restrict (ball 0 2))) := by
        gcongr
        refine eLpNorm_fderiv_smul_le_of_tsupport_subset hχ
          (fun z ↦ (abs_of_nonneg χ.nonneg).trans_le χ.le_one) hK measurableSet_ball hχs hη
          (fun z ↦ norm_le_norm_jet ξ (z + a)) (fun z ↦ ?_) r
        rw [fderiv_comp_add_right a]
        exact norm_fderiv_le_two_mul_norm_jet ξ _
    _ ≤ A * (ENNReal.ofReal (K + 2) *
          (b * eLpNorm (fun z ↦ jet ξ (z + a)) p (volume.restrict (ball 0 2)))) :=
        mul_le_mul_right (mul_le_mul_right (hb _) _) _
    _ = _ := by
        rw [show eLpNorm (fun z ↦ jet ξ (z + a)) p (volume.restrict (ball 0 2)) =
            eLpNorm (jet ξ) p (volume.restrict (ball a 2)) by
          simpa using eLpNorm_comp_add_right_restrict_preimage (mu := volume) (p := p) (jet ξ) a
            (ball a 2), ENNReal.ofReal]
        push_cast
        simp only [mul_assoc]

end TauCeti.StripSobolev
