/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.AxB
public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Algebra.Order.Group.Pointwise.Interval
import TauCeti.MeasureTheory.Measure.Real

/-!
# Haar measures of the positive affine group

In the coordinates `(a, b)` of `TauCeti.AxB`, the right Haar measure is the product of
multiplicative Haar measure `da / a` on the half-line and Lebesgue measure `db`. Left translation
by `(a, b)` dilates the second factor by `a`, so weighting the product by the reciprocal of
the first coordinate gives left Haar measure. Both measures give zero mass to the region
where the first coordinate is nonpositive.

We use the convention of `MeasureTheory.Measure.modularCharacter`. Pushing the left Haar
measure forward by right multiplication by `(a, b)` multiplies it by `a`. This factor determines
the normalization of translation operators on the corresponding function spaces.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§1.2.6 (1)–(3) and Example 5.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- Right Haar measure in affine coordinates, extended by zero off the half-plane. -/
def axbRightHaar : Measure (ℝ × ℝ) := multHaar.prod volume

theorem axbRightHaar_def : axbRightHaar = multHaar.prod volume := (rfl)

/-- Left Haar measure in affine coordinates, extended by zero off the half-plane. -/
def axbLeftHaar : Measure (ℝ × ℝ) :=
  axbRightHaar.withDensity fun p ↦ ENNReal.ofReal p.1⁻¹

theorem axbLeftHaar_def :
    axbLeftHaar = axbRightHaar.withDensity fun p ↦ ENNReal.ofReal p.1⁻¹ := (rfl)

/-- The right density in the half-plane is `1 / a`. -/
theorem axbRightHaar_eq_withDensity :
    axbRightHaar = (volume.restrict {p : ℝ × ℝ | 0 < p.1}).withDensity
      fun p ↦ ENNReal.ofReal p.1⁻¹ := by
  rw [axbRightHaar_def, multHaar_def, prod_withDensity_left (by fun_prop),
    Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  simp [Set.prod_univ, preimage]

/-- The left density in the half-plane is `1 / a²`. -/
theorem axbLeftHaar_eq_withDensity :
    axbLeftHaar = (volume.restrict {p : ℝ × ℝ | 0 < p.1}).withDensity
      fun p ↦ ENNReal.ofReal (p.1 ^ 2)⁻¹ := by
  rw [axbLeftHaar_def, axbRightHaar_eq_withDensity, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_fst)]
    with p (hp : 0 < p.1)
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), ← sq, inv_pow]

instance : SigmaFinite axbRightHaar := by rw [axbRightHaar_def]; infer_instance
instance : SigmaFinite axbLeftHaar := by rw [axbLeftHaar_def]; infer_instance

variable {a : ℝ}

/-- Right translation by `(a, b)` preserves right Haar measure `da db / a`. -/
theorem map_mul_right_axbRightHaar (ha : 0 < a) (b : ℝ) :
    axbRightHaar.map (fun p ↦ (p.1 * a, p.1 * b + p.2)) = axbRightHaar := by
  have h : MeasurePreserving (· * a) multHaar multHaar :=
    ⟨by fun_prop, by simpa only [mul_comm] using map_multHaar_mul_left ha⟩
  rw [axbRightHaar_def]
  exact (h.skew_product (g := fun x y ↦ x * b + y) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun x ↦ map_add_left_eq_self volume (x * b))).map_eq

/-- Pushing right Haar measure forward by left translation scales it by `1 / a`. -/
theorem map_mul_left_axbRightHaar (ha : 0 < a) (b : ℝ) :
    axbRightHaar.map (fun p ↦ (a * p.1, a * p.2 + b)) = ENNReal.ofReal a⁻¹ • axbRightHaar := by
  have h : MeasurePreserving (a * ·) multHaar multHaar :=
    ⟨by fun_prop, map_multHaar_mul_left ha⟩
  have h' : MeasurePreserving (fun y ↦ a * y + b) volume (ENNReal.ofReal a⁻¹ • volume) :=
    ⟨by fun_prop, by rw [map_volume_mul_add ha.ne', abs_of_pos (inv_pos.mpr ha)]⟩
  rw [axbRightHaar_def, ← Measure.prod_smul_right]
  exact (h.prod h').map_eq

/-- Both translations dilate the first coordinate by `a`, contributing the same correction
to the pushforward when passing from right to left Haar measure. -/
private theorem map_axbLeftHaar (ha : 0 < a) {f : ℝ × ℝ → ℝ × ℝ} (hf : Measurable f)
    (hfst : ∀ p, (f p).1 = a * p.1) :
    axbLeftHaar.map f = ENNReal.ofReal a •
      (axbRightHaar.map f).withDensity (fun p ↦ ENNReal.ofReal p.1⁻¹) := by
  rw [axbLeftHaar_def, ← Measure.map_withDensity_comp hf.aemeasurable (by fun_prop),
    ← Measure.map_smul _ hf.aemeasurable, ← withDensity_smul _ (by fun_prop)]
  congr 2
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hfst,
    ← ENNReal.ofReal_mul ha.le, mul_inv, mul_inv_cancel_left₀ ha.ne']

/-- Left translation preserves `da db / a²`. -/
theorem map_mul_left_axbLeftHaar (ha : 0 < a) (b : ℝ) :
    axbLeftHaar.map (fun p ↦ (a * p.1, a * p.2 + b)) = axbLeftHaar := by
  rw [map_axbLeftHaar ha (by fun_prop) (fun _ ↦ rfl), map_mul_left_axbRightHaar ha,
    withDensity_smul_measure, smul_smul, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_smul, axbLeftHaar_def]

/-- Pushing left Haar measure forward by right translation scales it by `a`. -/
theorem map_mul_right_axbLeftHaar (ha : 0 < a) (b : ℝ) :
    axbLeftHaar.map (fun p ↦ (p.1 * a, p.1 * b + p.2)) = ENNReal.ofReal a • axbLeftHaar := by
  rw [map_axbLeftHaar ha (by fun_prop) (fun p ↦ mul_comm p.1 a), map_mul_right_axbRightHaar ha,
    axbLeftHaar_def]

/-- Left Haar mass of a rectangle. In particular, `[1, 2] × [0, 1]` has mass `1/2`,
whereas its right translate by `(2, 0)` has mass `1/4`. -/
theorem axbLeftHaar_Icc_prod {c : ℝ} (ha : 0 < a) (hc : 0 < c) (s : Set ℝ) :
    axbLeftHaar (Icc a c ×ˢ s) = ENNReal.ofReal (a⁻¹ - c⁻¹) * volume s := by
  have h : MeasurePreserving Inv.inv multHaar multHaar := ⟨measurable_inv, map_multHaar_inv⟩
  have hpre : Inv.inv ⁻¹' Icc c⁻¹ a⁻¹ = Icc a c := by
    rw [← inv_involutive.image_eq_preimage_symm, image_inv_Icc_of_pos (inv_pos.mpr hc)
      (inv_pos.mpr ha), inv_inv, inv_inv]
  rw [axbLeftHaar_def, axbRightHaar_def,
    ← prod_withDensity_left (f := fun x : ℝ ↦ ENNReal.ofReal x⁻¹) (by fun_prop),
    Measure.prod_prod, withDensity_apply _ measurableSet_Icc, ← hpre,
    h.setLIntegral_comp_preimage measurableSet_Icc ENNReal.measurable_ofReal]
  have hsub : Icc c⁻¹ a⁻¹ ⊆ Ioi 0 := fun _ hx ↦ (inv_pos.mpr hc).trans_le hx.1
  simpa only [mul_one, setLIntegral_one, Real.volume_Icc] using
    congrArg (· * volume s) (setLIntegral_eq_setLIntegral_multHaar measurableSet_Icc hsub
      (fun _ ↦ 1)).symm

/-- Exactly the translations with trivial dilation preserve left Haar measure on the right. -/
theorem map_mul_right_axbLeftHaar_eq_self_iff (ha : 0 < a) (b : ℝ) :
    axbLeftHaar.map (fun p ↦ (p.1 * a, p.1 * b + p.2)) = axbLeftHaar ↔ a = 1 := by
  rw [map_mul_right_axbLeftHaar ha]
  constructor
  · intro h
    have hbox : axbLeftHaar (Icc 2⁻¹ 1 ×ˢ Icc 0 1) = 1 := by
      rw [axbLeftHaar_Icc_prod (by norm_num) one_pos, Real.volume_Icc]
      norm_num
    have he := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ (Icc 2⁻¹ 1 ×ˢ Icc 0 1)) h
    simp only [smul_apply, smul_eq_mul, hbox, mul_one] at he
    simpa [ha.le] using congrArg ENNReal.toReal he
  · rintro rfl
    simp

/-- Likewise, only elements of dilation one preserve right Haar measure on the left. -/
theorem map_mul_left_axbRightHaar_eq_self_iff (ha : 0 < a) (b : ℝ) :
    axbRightHaar.map (fun p ↦ (a * p.1, a * p.2 + b)) = axbRightHaar ↔ a = 1 := by
  constructor
  · intro h
    apply (map_mul_right_axbLeftHaar_eq_self_iff ha b).mp
    have hleft := map_mul_left_axbLeftHaar ha b
    rw [map_axbLeftHaar ha (by fun_prop) (fun _ ↦ rfl), h] at hleft
    rw [map_mul_right_axbLeftHaar ha, axbLeftHaar_def]
    exact hleft
  · rintro rfl
    rw [map_mul_left_axbRightHaar one_pos]
    simp

/-- Left translation preserves `da db / a²` and right translation preserves `da db / a`.
Right translation by `(a, b)` changes the left measure whenever `a ≠ 1`. -/
theorem axb_haar :
    (∀ a b : ℝ, 0 < a →
      Measure.map (fun p : ℝ × ℝ ↦ (a * p.1, a * p.2 + b)) axbLeftHaar = axbLeftHaar) ∧
    (∀ a b : ℝ, 0 < a →
      Measure.map (fun p : ℝ × ℝ ↦ (p.1 * a, p.1 * b + p.2)) axbRightHaar = axbRightHaar) ∧
    ∀ a b : ℝ, 0 < a → a ≠ 1 →
      Measure.map (fun p : ℝ × ℝ ↦ (p.1 * a, p.1 * b + p.2)) axbLeftHaar ≠ axbLeftHaar :=
  ⟨fun _ b ha ↦ map_mul_left_axbLeftHaar ha b, fun _ b ha ↦ map_mul_right_axbRightHaar ha b,
    fun _ b ha hne h ↦ hne ((map_mul_right_axbLeftHaar_eq_self_iff ha b).mp h)⟩

namespace AxB

/-- The Borel measurable structure in affine coordinates. -/
instance : MeasurableSpace AxB := borel AxB

instance : BorelSpace AxB := ⟨rfl⟩

/-- The left Haar normalization `da db / a²` on the positive affine group. -/
instance : MeasureSpace AxB :=
  ⟨(volume.comap coords).withDensity fun g ↦ ENNReal.ofReal (g.a ^ 2)⁻¹⟩

theorem volume_eq : (volume : Measure AxB) =
    (volume.comap coords).withDensity fun g ↦ ENNReal.ofReal (g.a ^ 2)⁻¹ := (rfl)

/-- In the plane the group's volume has the left Haar density. -/
theorem map_coords_volume : volume.map coords = axbLeftHaar := by
  have h := isOpenEmbedding_coords.measurableEmbedding
  rw [volume_eq, axbLeftHaar_eq_withDensity, ← range_coords, ← h.map_comap,
    ← h.map_withDensity_comp]
  simp only [Function.comp_def, coords_apply]

/-- Compute a pushforward of group volume using the corresponding map of the plane. -/
private theorem map_coords_map {f : AxB → AxB} {F : ℝ × ℝ → ℝ × ℝ}
    (hcomp : coords ∘ f = F ∘ coords) (hf : Measurable f) (hF : Measurable F) :
    (volume.map f).map coords = axbLeftHaar.map F := by
  have h := isOpenEmbedding_coords.continuous.measurable
  rw [Measure.map_map h hf, hcomp, ← Measure.map_map hF h, map_coords_volume]

/-- The group measure is left invariant, finite on compact sets and positive on nonempty
open sets. -/
instance : (volume : Measure AxB).IsHaarMeasure where
  map_mul_left_eq_self g := by
    apply isOpenEmbedding_coords.measurableEmbedding.map_injective
    rw [map_coords_map (coords_mul_left g) (measurable_const_mul g) (by fun_prop),
      map_mul_left_axbLeftHaar g.a_pos, map_coords_volume]
  lt_top_of_isCompact K hK := by
    have : IsFiniteMeasureOnCompacts (volume.comap coords) :=
      .comap' _ isOpenEmbedding_coords.continuous isOpenEmbedding_coords.measurableEmbedding
    have : IsLocallyFiniteMeasure (volume : Measure AxB) := by
      rw [volume_eq]
      exact .withDensity_ofReal ((continuous_a.pow 2).inv₀ fun g ↦ pow_ne_zero _ g.a_pos.ne')
    exact hK.measure_lt_top
  open_pos U hU hne := by
    have : (volume.comap coords).IsOpenPosMeasure :=
      .comap _ isOpenEmbedding_coords
    have hac : volume.comap coords ≪ (volume : Measure AxB) := by
      rw [volume_eq]
      exact withDensity_absolutelyContinuous' (by fun_prop)
        (ae_of_all _ fun g ↦ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos g.a_pos 2))).ne')
    exact hac.isOpenPosMeasure.open_pos U hU hne

/-- The modular character of the positive affine group is its dilation factor. -/
@[simp]
theorem coe_modularCharacter (g : AxB) : (Measure.modularCharacter g : ℝ) = g.a := by
  have h := isOpenEmbedding_coords.measurableEmbedding
  have hmap : volume.map (· * g) = g.a.toNNReal • (volume : Measure AxB) := by
    apply h.map_injective
    rw [map_coords_map (coords_mul_right g) (measurable_mul_const g) (by fun_prop),
      Measure.map_smul _ h.measurable.aemeasurable, map_coords_volume,
      map_mul_right_axbLeftHaar g.a_pos, ← ENNReal.ofNNReal_toNNReal, Measure.coe_nnreal_smul]
  rw [modularCharacter_apply, Measure.modularCharacterFun_eq_haarScalarFactor volume]
  simp [hmap, g.a_pos.le]

/-- Inversion carries the left normalization to precisely `da db / a` in coordinates. -/
theorem map_coords_inv_volume : (volume : Measure AxB).inv.map coords = axbRightHaar := by
  have h : (fun g : AxB ↦ (Measure.modularCharacter g : ℝ≥0∞)) =
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) ∘ coords := by
    funext g
    simp only [Function.comp_apply, coords_apply, ← coe_modularCharacter g,
      ENNReal.ofReal_coe_nnreal]
  rw [Measure.inv_eq_withDensity_modularCharacter, h,
    isOpenEmbedding_coords.measurableEmbedding.map_withDensity_comp, map_coords_volume,
    axbLeftHaar_def, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine Eq.trans (withDensity_congr_ae ?_) withDensity_one
  rw [axbRightHaar_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos_multHaar] with p hp
  simp only [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
    inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

end AxB

end TauCeti
