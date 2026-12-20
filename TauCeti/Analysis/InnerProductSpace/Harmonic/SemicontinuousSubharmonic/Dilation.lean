/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Subharmonic functions under translations and dilations

Let `E` be a finite-dimensional real inner product space. For `c ≠ 0`, the map `z ↦ x + c • z`
carries the sphere of radius `r` about `z` onto the sphere of radius `|c| r` about `x + c • z`, so
it preserves the sub-mean-value inequality on spheres that defines upper semicontinuous
subharmonic functions with values in `[-∞, ∞)` (`TauCeti.ESubharmonicOn`). For `c < 0` the
parametrization of the image sphere by the unit sphere is composed with `θ ↦ -θ`, which preserves
the surface measure (`MeasureTheory.Measure.isNegInvariant_toSphere`).

This is the normalization `z ↦ a + R • z` between a ball `B(a, R)` and the unit ball, for the
upper semicontinuous subharmonic functions of the Riesz representation on balls. It parallels
`TauCeti.harmonicOnNhd_comp_const_add_smul_iff` for harmonic functions; the transformation of the
distributional Laplacian is `TauCeti.integral_laplacian_smul_comp_const_add_smul_eq`.

## Main declarations

* `TauCeti.ESubharmonicOn.comp_const_add_smul`: if `u` is subharmonic on `U`, then
  `z ↦ u (x + c • z)` is subharmonic on the preimage of `U`.
* `TauCeti.eSubharmonicOn_comp_const_add_smul_iff`: for `c ≠ 0`, the converse holds as well.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E}

/-- **Subharmonicity is preserved by translations and dilations.** If `u` is subharmonic on `U`,
then `z ↦ u (x + c • z)` is subharmonic on the preimage of `U`: for `c ≠ 0` the sphere of radius
`r` about `z` is carried onto the sphere of radius `|c| r` about `x + c • z`, and for `c = 0` the
function is constant. -/
theorem ESubharmonicOn.comp_const_add_smul (hu : ESubharmonicOn u U) (x : E) (c : ℝ) :
    ESubharmonicOn (fun z ↦ u (x + c • z)) ((fun z ↦ x + c • z) ⁻¹' U) := by
  -- For `c = 0` the function is the constant `u x` on `univ` or on `∅`.
  rcases eq_or_ne c 0 with rfl | hc
  · by_cases hx : x ∈ U
    · simpa [hx] using eSubharmonicOn_const (U := univ) (hu.ne_top x hx)
    · simpa [hx] using (eSubharmonicOn_bot (E := E) (U := ∅)).congr (eqOn_empty _ fun _ ↦ u x)
  have hA : Continuous fun z : E ↦ x + c • z := by fun_prop
  refine ⟨hu.upperSemicontinuousOn.comp hA.continuousOn (mapsTo_preimage _ _),
    fun z hz ↦ hu.ne_top _ hz, fun z r hr hzr ↦ ?_⟩
  -- The closed ball of radius `|c| r` about `x + c • z` is the image of `closedBall z r`.
  have hball : closedBall (x + c • z) (|c| * r) ⊆ U := by
    intro y hy
    have hy' : x + c • (c⁻¹ • (y - x)) = y := by
      rw [smul_inv_smul₀ hc, add_sub_cancel]
    rw [← hy']
    refine hzr ?_
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have h : c⁻¹ • (y - x) - z = c⁻¹ • (y - (x + c • z)) := by
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hc, sub_sub]
    rw [h, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hc)]
    exact hy
  have h := hu.mul_le_erealIntegral_toSphere _ _ (mul_pos (abs_pos.2 hc) hr) hball
  refine h.trans_eq ?_
  rcases hc.lt_or_gt with hneg | hpos
  · -- For `c < 0`, the parametrization is composed with `θ ↦ -θ`, which preserves the surface
    -- measure.
    have hneg' (f : sphere (0 : E) 1 → EReal) :
        erealIntegral (volume : Measure E).toSphere (fun θ ↦ f (-θ)) =
          erealIntegral (volume : Measure E).toSphere f := by
      rw [erealIntegral_def, erealIntegral_def, lintegral_neg_eq_self fun θ ↦ (f θ).toENNReal,
        lintegral_neg_eq_self fun θ ↦ (-f θ).toENNReal]
    rw [← hneg' fun θ ↦ u (x + c • (z + r • (θ : E)))]
    congr 1
    ext θ
    simp only [coe_neg_sphere, smul_add, smul_neg, smul_smul, abs_of_neg hneg, add_assoc,
      neg_mul, neg_smul]
  · congr 1
    ext θ
    simp [abs_of_pos hpos, smul_add, smul_smul, add_assoc]

/-- **Subharmonicity is invariant under translations and nonzero dilations.** For `c ≠ 0`, the
function `z ↦ u (x + c • z)` is subharmonic on the preimage of `U` exactly when `u` is subharmonic
on `U`. For `c = 0` only the implication from `ESubharmonicOn u U` holds
(`ESubharmonicOn.comp_const_add_smul`): the composite is then constant. -/
theorem eSubharmonicOn_comp_const_add_smul_iff (x : E) {c : ℝ} (hc : c ≠ 0) :
    ESubharmonicOn (fun z ↦ u (x + c • z)) ((fun z ↦ x + c • z) ⁻¹' U) ↔ ESubharmonicOn u U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_const_add_smul x c⟩
  -- Undo the change of variables with `y ↦ -c⁻¹ • x + c⁻¹ • y`.
  have hinv (y : E) : x + c • (-(c⁻¹ • x) + c⁻¹ • y) = y := by
    rw [smul_add, smul_neg, smul_inv_smul₀ hc, smul_inv_smul₀ hc, add_neg_cancel_left]
  have := h.comp_const_add_smul (-(c⁻¹ • x)) c⁻¹
  simp only [hinv, preimage_preimage, preimage_id'] at this
  exact this

end TauCeti
