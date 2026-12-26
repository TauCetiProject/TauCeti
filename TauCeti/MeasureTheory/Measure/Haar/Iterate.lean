/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Haar measure under iterates of a continuous group automorphism

The Haar factor gives the measures of images and preimages under each iterate.
The set can be arbitrary because the measure is regular.
`MeasureTheory.quasiMeasurePreserving_mulEquiv_of_regular` shows that the preimage
of a null set is null. This also applies when the automorphism changes Haar measure.
An automorphism of finite order does not change it
(`MeasureTheory.mulEquivHaarChar_eq_one_of_iterate_eq_id`,
`MeasureTheory.measurePreserving_mulEquiv_of_iterate_eq_id`, with additive forms).
For an arbitrary Haar measure, regular or not, it preserves the integrals of continuous compactly
supported functions (`MeasureTheory.integral_comp_mulEquiv_of_iterate_eq_id`), because two Haar
measures integrate such functions in the same way up to a scalar
(`MeasureTheory.Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport`).

## References

The results on automorphisms of finite order are adapted from
`New.measurePreserving_of_involutive_mulEquiv` in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the automorphism is an involution.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A continuous group automorphism preserves null sets under preimage
for a regular Haar measure. -/
theorem quasiMeasurePreserving_mulEquiv_of_regular (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] (D : G ≃ₜ* G) : QuasiMeasurePreserving D m m := by
  refine ⟨D.continuous.measurable.aemeasurable, ?_⟩
  have ht := mulEquivHaarChar_smul_map m D
  rw [ENNReal.smul_def] at ht
  have hu := Measure.absolutelyContinuous_smul (μ := m.map D)
    (ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos D).ne')
  rwa [ht] at hu

/-- The `n`th power of the Haar factor times the measure of the preimage under the
`n`th iterate equals the measure of the original set. -/
@[to_additive addEquivAddHaarChar_pow_mul_preimage_iterate /-- The `n`th power of the additive Haar
factor times the measure of the preimage under the `n`th iterate equals the measure of the original
set. -/]
theorem mulEquivHaarChar_pow_mul_preimage_iterate (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] (D : G ≃ₜ* G) (X : Set G) (n : ℕ) :
    (mulEquivHaarChar D : ℝ≥0∞) ^ n * m (D^[n] ⁻¹' X) = m X := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := mulEquivHaarChar_smul_preimage m (X := D^[n] ⁻¹' X) D
    rw [ENNReal.smul_def, smul_eq_mul] at hs
    rw [Function.iterate_succ, Set.preimage_comp, pow_succ, mul_assoc, hs, ih]

/-- The image under the `n`th iterate has measure equal to the original
measure times the `n`th power of the Haar factor. -/
theorem measure_image_iterate_mulEquiv (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] (D : G ≃ₜ* G) (X : Set G) (n : ℕ) :
    m (D^[n] '' X) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m X := by
  simpa only [Set.preimage_image_eq _ (D.injective.iterate n)] using
    (mulEquivHaarChar_pow_mul_preimage_iterate m D (D^[n] '' X) n).symm

/-- A continuous group automorphism of finite order has Haar factor `1`. -/
@[to_additive addEquivAddHaarChar_eq_one_of_iterate_eq_id /-- A continuous additive group
automorphism of finite order has additive Haar factor `1`. -/]
theorem mulEquivHaarChar_eq_one_of_iterate_eq_id (D : G ≃ₜ* G) {n : ℕ} (hn : n ≠ 0)
    (hD : D^[n] = id) : mulEquivHaarChar D = 1 := by
  let K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have h := mulEquivHaarChar_pow_mul_preimage_iterate Measure.haar D (K : Set G) n
  rw [hD, Set.preimage_id] at h
  have h_one : (mulEquivHaarChar D : ℝ≥0∞) ^ n = 1 :=
    (ENNReal.mul_eq_right (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).1 h
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 (by exact_mod_cast h_one)

/-- A continuous group automorphism of finite order preserves every regular Haar measure. -/
@[to_additive /-- A continuous additive group
automorphism of finite order preserves every regular additive Haar measure. -/]
theorem measurePreserving_mulEquiv_of_iterate_eq_id
    (m : Measure G) [m.IsHaarMeasure] [m.Regular] (D : G ≃ₜ* G) {n : ℕ} (hn : n ≠ 0)
    (hD : D^[n] = id) : MeasurePreserving D m m := by
  refine ⟨D.continuous.measurable, ?_⟩
  simpa only [mulEquivHaarChar_eq_one_of_iterate_eq_id D hn hD, one_smul] using
    mulEquivHaarChar_smul_map m D

omit [LocallyCompactSpace G] in
/-- The real-valued case of `MeasureTheory.integral_comp_mulEquiv_of_iterate_eq_id`. -/
private theorem integral_comp_mulEquiv_of_iterate_eq_id_real (μ : Measure G) [μ.IsHaarMeasure]
    (D : G ≃ₜ* G) {n : ℕ} (hn : n ≠ 0) (hD : D^[n] = id) {f : G → ℝ} (hf : Continuous f)
    (h'f : HasCompactSupport f) : ∫ x, f (D x) ∂μ = ∫ x, f x ∂μ := by
  rcases h'f.eq_zero_or_locallyCompactSpace_of_group hf with rfl | _
  · simp
  -- Both sides integrate against a multiple of the regular Haar measure `Measure.haar`, which `D`
  -- preserves.
  rw [Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ Measure.haar
      (f := fun x ↦ f (D x)) (hf.comp D.continuous) (h'f.comp_homeomorph D.toHomeomorph),
    Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ Measure.haar hf h'f,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    (measurePreserving_mulEquiv_of_iterate_eq_id Measure.haar D hn hD).integral_comp
      D.toHomeomorph.measurableEmbedding]

omit [LocallyCompactSpace G] in
/-- A continuous group automorphism of finite order preserves the integral of every continuous
compactly supported function, for every Haar measure. Unlike
`MeasureTheory.measurePreserving_mulEquiv_of_iterate_eq_id`, this asks for no regularity of the
measure. -/
theorem integral_comp_mulEquiv_of_iterate_eq_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure G) [μ.IsHaarMeasure] (D : G ≃ₜ* G) {n : ℕ} (hn : n ≠ 0)
    (hD : D^[n] = id) {f : G → E} (hf : Continuous f) (h'f : HasCompactSupport f) :
    ∫ x, f (D x) ∂μ = ∫ x, f x ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  -- Both integrals are tested against the continuous linear functionals on `E`.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L ↦ ?_
  have hDf : Integrable (fun x ↦ f (D x)) μ :=
    (hf.comp D.continuous).integrable_of_hasCompactSupport (h'f.comp_homeomorph D.toHomeomorph)
  rw [← L.integral_comp_comm hDf, ← L.integral_comp_comm (hf.integrable_of_hasCompactSupport h'f)]
  exact integral_comp_mulEquiv_of_iterate_eq_id_real μ D hn hD (L.continuous.comp hf)
    (h'f.comp_left L.map_zero)

end MeasureTheory

open MeasureTheory

namespace ContinuousMulEquiv

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (m : Measure H) [m.IsHaarMeasure] [m.Regular]

/-- An automorphism scales the Haar measures of all sets by the same factor. -/
theorem measure_image_div_measure_image (d : H ≃ₜ* H) (S B : Set H) :
    m (d '' S) / m (d '' B) = m S / m B := by
  rw [m.measure_image_eq_mulEquivHaarChar_mul d S, m.measure_image_eq_mulEquivHaarChar_mul d B,
    ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr
      (mulEquivHaarChar_pos d).ne') ENNReal.coe_ne_top]

/-- A Haar measure ratio recovers the measure of an image from the measure
of the image of a reference set of positive finite volume. -/
theorem div_mul_measure_image (d : H ≃ₜ* H) (S B : Set H)
    (h₀ : m (d '' B) ≠ 0) (ht : m (d '' B) ≠ ∞) :
    m S / m B * m (d '' B) = m (d '' S) := by
  rw [← measure_image_div_measure_image m d S B, ENNReal.div_mul_cancel h₀ ht]

end ContinuousMulEquiv
