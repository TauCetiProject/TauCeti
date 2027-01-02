/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Lebesgue measure on the nonnegative half-line

`TauCeti.nnvolume` is the pullback of real Lebesgue measure to `ℝ≥0`. Its pushforward
under the inclusion into `ℝ` is Lebesgue measure restricted to `[0,∞)`. It is locally
finite and atomless; in particular, counting `(0,t]` or `[0,t]` gives the same length.
Pushing any measure finite on compact subsets of the half-line to `ℝ` gives finite mass to
every closed initial interval (`MeasureTheory.Measure.map_coe_nnreal_Iic_ne_top`).
A measure on `ℝ` carried by `[0,∞)` is recovered from its pushforward to `ℝ≥0` under
`Real.toNNReal` (`MeasureTheory.Measure.map_coe_map_toNNReal_of_ae_nonneg`), so integrals against
the two measures agree (`MeasureTheory.integral_map_toNNReal_of_ae_nonneg`).

This explicit reference measure is useful for intensities of temporal random measures,
without installing a global `MeasureSpace ℝ≥0` instance. More generally, pulling any measure on
`ℝ` restricted to a nonnegative half-open interval `(a, b]` back to `ℝ≥0` commutes with
restriction (`MeasureTheory.Measure.comap_coe_nnreal_restrict_Ioc`). The product of `nnvolume`
with an s-finite measure `Q` gives a rectangle `(s, t] × A` the mass `(t - s) Q(A)`
(`MeasureTheory.Measure.nnvolume_prod_Ioc`, and for real masses
`MeasureTheory.Measure.measureReal_nnvolume_prod_Ioc`), so integrating a function of the second
coordinate over that rectangle gives `t - s` times its integral over `A`
(`MeasureTheory.Measure.setIntegral_nnvolume_prod_Ioc_fun_snd`). Restricting that product to times
`u ≥ s` and shifting them by `-s` gives it back
(`MeasureTheory.Measure.map_prodMap_sub_restrict_Ici_nnvolume_prod`).

Translations preserve the measure of every set (`TauCeti.nnvolume_image_const_add`).
Translation by `s` maps `TauCeti.nnvolume` to its restriction to `[s, ∞)`
(`TauCeti.map_const_add_nnvolume`), so a property holds at `s + r` for almost every `r` exactly when
it holds at almost every time of `[s, ∞)` (`TauCeti.ae_nnvolume_const_add_iff`), and
`∫ f (u - s) du` over `(s, t]` is `∫ f r dr` over `(0, t - s]`
(`TauCeti.setLIntegral_Ioc_comp_sub_right_nnvolume`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- Pushing a measure finite on compact subsets of the half-line to `ℝ` gives finite
mass to every closed initial interval. -/
theorem map_coe_nnreal_Iic_ne_top (μ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts μ] (r : ℝ) :
    μ.map ((↑) : ℝ≥0 → ℝ) (Iic r) ≠ ∞ := by
  rw [map_apply measurable_coe_nnreal_real measurableSet_Iic]
  refine ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := r.toNNReal)).measure_ne_top
    (measure_mono ?_)
  intro p hp
  exact ⟨bot_le, by exact_mod_cast hp.trans (Real.le_coe_toNNReal r)⟩

/-- A measure on `ℝ` carried by `[0, ∞)` is unchanged by pushing it forward to `ℝ≥0` along
`Real.toNNReal` and then back to `ℝ` along the inclusion. -/
theorem map_coe_map_toNNReal_of_ae_nonneg {ν : Measure ℝ} (hν : ∀ᵐ x ∂ν, 0 ≤ x) :
    (ν.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ν := by
  have h : ((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal =ᵐ[ν] id := hν.mono fun x hx ↦ Real.coe_toNNReal x hx
  rw [map_map measurable_coe_nnreal_real measurable_real_toNNReal, map_congr h, map_id]

/-- Pulling a measure on `ℝ` restricted to `(a, b]` back to `ℝ≥0` is the restriction of its
pullback to `(a, b]`. -/
theorem comap_coe_nnreal_restrict_Ioc (μ : Measure ℝ) (a b : ℝ≥0) :
    (μ.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ) =
      (μ.comap ((↑) : ℝ≥0 → ℝ)).restrict (Ioc a b) := by
  rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_restrict]
  -- The preimage is definitionally `Ioc a b`: the order on `ℝ≥0` is inherited from `ℝ`.
  congr 1

end MeasureTheory.Measure

/-- For a measure carried by `Ici 0`, integrating a function on `ℝ` is unchanged by pushing
the measure forward along `Real.toNNReal` and restricting the function to `ℝ≥0`. -/
theorem MeasureTheory.integral_map_toNNReal_of_ae_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure ℝ} (hν : ∀ᵐ x ∂ν, 0 ≤ x) (f : ℝ → E) :
    ∫ x : ℝ≥0, f x ∂(ν.map Real.toNNReal) = ∫ x, f x ∂ν := by
  rw [← NNReal.isClosedEmbedding_coe.integral_map f, Measure.map_coe_map_toNNReal_of_ae_nonneg hν]

namespace TauCeti

/-- Lebesgue measure on `ℝ≥0`, obtained by pulling back real Lebesgue measure. -/
noncomputable def nnvolume : Measure ℝ≥0 :=
  (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)

/-- The defining pullback formula for half-line Lebesgue measure. -/
theorem nnvolume_def : nnvolume = (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ) := (rfl)

/-- Half-line Lebesgue measure is real Lebesgue measure on the image, even for
nonmeasurable sets. -/
theorem nnvolume_apply (s : Set ℝ≥0) : nnvolume s = volume (((↑) : ℝ≥0 → ℝ) '' s) :=
  NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply volume s

/-- Inclusion carries half-line Lebesgue measure to real Lebesgue measure restricted
to the nonnegative half-line. -/
@[simp]
theorem map_coe_nnvolume : nnvolume.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ici 0) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (NNReal.range_coe ▸ measurableSet_Ici)
  rw [nnvolume_def, he.map_comap, NNReal.range_coe]

/-- Compact sets have finite half-line Lebesgue measure. -/
instance : IsFiniteMeasureOnCompacts nnvolume :=
  IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe
    (NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici))

/-- Half-line Lebesgue measure has no atoms, including at zero. -/
instance : NullSingletonClass nnvolume := by
  refine ⟨fun x => ?_⟩
  simp [nnvolume_apply]

/-- The length of a closed initial interval is its right endpoint. -/
@[simp]
theorem nnvolume_Iic (t : ℝ≥0) : nnvolume (Iic t) = (t : ℝ≥0∞) := by
  rw [nnvolume_apply, NNReal.image_coe_Iic, Real.volume_Icc]
  simp

/-- The half-line has infinite length. -/
@[simp]
theorem nnvolume_univ : nnvolume univ = ∞ := by
  simp [nnvolume_apply, NNReal.range_coe]

/-- The length of an initial interval with an extended endpoint, including infinity. -/
@[simp]
theorem nnvolume_setOf_coe_le (t : ℝ≥0∞) :
    nnvolume {u : ℝ≥0 | (u : ℝ≥0∞) ≤ t} = t := by
  induction t using ENNReal.recTopCoe with
  | top => simp
  | coe t => simpa only [ENNReal.coe_le_coe, Iic_def] using nnvolume_Iic t

/-- A half-open interval has its usual length; the formula is zero for reversed endpoints. -/
@[simp]
theorem nnvolume_Ioc (s t : ℝ≥0) : nnvolume (Ioc s t) = ((t - s : ℝ≥0) : ℝ≥0∞) := by
  rw [nnvolume_apply, NNReal.image_coe_Ioc, Real.volume_Ioc]
  simp [ENNReal.ofReal_sub]

/-- A constant-rate half-line intensity assigns rate times length to a half-open interval. -/
theorem smul_nnvolume_Ioc (r s t : ℝ≥0) :
    ((r : ℝ≥0∞) • nnvolume) (Ioc s t) = ((r * (t - s) : ℝ≥0) : ℝ≥0∞) := by
  simp only [smul_apply, nnvolume_Ioc, smul_eq_mul, ENNReal.coe_mul]

/-- Changing either endpoint convention leaves the length unchanged. -/
@[simp]
theorem nnvolume_Icc (s t : ℝ≥0) : nnvolume (Icc s t) = ((t - s : ℝ≥0) : ℝ≥0∞) := by
  rw [nnvolume_apply, NNReal.image_coe_Icc, Real.volume_Icc]
  simp [ENNReal.ofReal_sub]

/-- Open intervals have their usual length, also when the left endpoint is zero. -/
@[simp]
theorem nnvolume_Ioo (s t : ℝ≥0) : nnvolume (Ioo s t) = ((t - s : ℝ≥0) : ℝ≥0∞) := by
  rw [nnvolume_apply, NNReal.image_coe_Ioo, Real.volume_Ioo]
  simp [ENNReal.ofReal_sub]

/-- Left-closed, right-open intervals have their usual length. -/
@[simp]
theorem nnvolume_Ico (s t : ℝ≥0) : nnvolume (Ico s t) = ((t - s : ℝ≥0) : ℝ≥0∞) := by
  rw [nnvolume_apply, NNReal.image_coe_Ico, Real.volume_Ico]
  simp [ENNReal.ofReal_sub]

/-- Translation by `s` preserves the half-line Lebesgue measure of every set, measurable or not. -/
@[simp]
theorem nnvolume_image_const_add (s : ℝ≥0) (A : Set ℝ≥0) :
    nnvolume ((s + ·) '' A) = nnvolume A := by
  have himage : ((↑) : ℝ≥0 → ℝ) '' ((s + ·) '' A) = ((s : ℝ) + ·) '' (((↑) : ℝ≥0 → ℝ) '' A) := by
    simp only [image_image, NNReal.coe_add]
  rw [nnvolume_apply, nnvolume_apply, himage, image_add_left, measure_preimage_add]

/-- Translation by `s` carries half-line Lebesgue measure to its restriction to `[s, ∞)`. -/
theorem map_const_add_nnvolume (s : ℝ≥0) :
    nnvolume.map (s + ·) = nnvolume.restrict (Ici s) := by
  ext A hA
  rw [Measure.map_apply (measurable_const_add s) hA, Measure.restrict_apply hA, nnvolume_apply,
    nnvolume_apply, ← measure_preimage_add volume (s : ℝ) (_ '' (A ∩ Ici s))]
  congr 1
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(s + r : ℝ≥0), ⟨hr, mem_Ici.2 le_self_add⟩, NNReal.coe_add s r⟩
  · rintro ⟨y, ⟨hy, hsy⟩, hyx⟩
    refine ⟨(y - s : ℝ≥0), ?_, by rw [NNReal.coe_sub hsy, hyx, add_sub_cancel_left]⟩
    rwa [mem_preimage, add_tsub_cancel_of_le (mem_Ici.1 hsy)]

/-- Translating the variable: a property holds at `s + r` for almost every `r` exactly when it holds
at almost every time from `s` on. -/
theorem ae_nnvolume_const_add_iff (s : ℝ≥0) {p : ℝ≥0 → Prop} :
    (∀ᵐ r ∂nnvolume, p (s + r)) ↔ ∀ᵐ t ∂nnvolume, s ≤ t → p t := by
  rw [← (NNReal.measurableEmbedding_const_add s).ae_map_iff, map_const_add_nnvolume,
    ae_restrict_iff' measurableSet_Ici]
  simp only [mem_Ici]

/-- Translating the variable: the integral of `u ↦ f (u - s)` over `(s, t]` is that of `f` over
`(0, t - s]`. For `t ≤ s` both integrals are `0`. -/
theorem setLIntegral_Ioc_comp_sub_right_nnvolume (f : ℝ≥0 → ℝ≥0∞) (s t : ℝ≥0) :
    ∫⁻ u in Ioc s t, f (u - s) ∂nnvolume = ∫⁻ r in Ioc 0 (t - s), f r ∂nnvolume := by
  have he := NNReal.measurableEmbedding_const_add s
  have hpre : (s + ·) ⁻¹' Ioc s t = Ioc 0 (t - s) := by
    ext r
    simp only [mem_preimage, mem_Ioc, lt_add_iff_pos_right]
    refine and_congr_right fun hr ↦ ⟨fun h ↦ le_tsub_of_add_le_left h, fun h ↦ ?_⟩
    exact (le_tsub_iff_left (tsub_pos_iff_lt.1 (hr.trans_le h)).le).1 h
  have hrestrict : nnvolume.restrict (Ioc s t) =
      (nnvolume.restrict (Ioc 0 (t - s))).map (s + ·) := by
    rw [← hpre, ← he.restrict_map, map_const_add_nnvolume, Measure.restrict_restrict
      measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)]
  rw [hrestrict, he.lintegral_map]
  simp only [add_tsub_cancel_left]

end TauCeti

namespace MeasureTheory.Measure

/-- The product of half-line Lebesgue measure with an s-finite measure `Q` gives the rectangle
`(s, t] × A` the mass `(t - s) Q(A)`. -/
theorem nnvolume_prod_Ioc {E : Type*} [MeasurableSpace E] (Q : Measure E) [SFinite Q]
    (s t : ℝ≥0) (A : Set E) :
    (TauCeti.nnvolume.prod Q) (Ioc s t ×ˢ A) = ((t - s : ℝ≥0) : ℝ≥0∞) * Q A := by
  rw [Measure.prod_prod, TauCeti.nnvolume_Ioc]

/-- The product of half-line Lebesgue measure with an s-finite measure `Q` gives the rectangle
`(s, t] × A` the real mass `(t - s) Q(A)`, with truncated subtraction, so the mass is `0` for
`t ≤ s`. -/
theorem measureReal_nnvolume_prod_Ioc {E : Type*} [MeasurableSpace E] (Q : Measure E) [SFinite Q]
    (s t : ℝ≥0) (A : Set E) :
    (TauCeti.nnvolume.prod Q).real (Ioc s t ×ˢ A) = (t - s : ℝ≥0) * Q.real A := by
  rw [measureReal_def, measureReal_def, nnvolume_prod_Ioc, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Over a rectangle `(s, t] × A`, integrating a function of the second coordinate against the
product of half-line Lebesgue measure with an s-finite measure `Q` gives `t - s` times its
integral over `A` against `Q`. -/
theorem setIntegral_nnvolume_prod_Ioc_fun_snd {X E : Type*} [MeasurableSpace X] (Q : Measure X)
    [SFinite Q] [NormedAddCommGroup E] [NormedSpace ℝ E] (g : X → E) (s t : ℝ≥0) (A : Set X) :
    ∫ p in Ioc s t ×ˢ A, g p.2 ∂(TauCeti.nnvolume.prod Q) =
      ((t - s : ℝ≥0) : ℝ) • ∫ x in A, g x ∂Q := by
  rw [← Measure.prod_restrict, integral_fun_snd, measureReal_def, Measure.restrict_apply_univ,
    TauCeti.nnvolume_Ioc, ENNReal.coe_toReal]

/-- Restricting the product of half-line Lebesgue measure with an s-finite measure `Q` to times
`u ≥ s` and shifting those times by `-s` gives back the product. -/
theorem map_prodMap_sub_restrict_Ici_nnvolume_prod {E : Type*} [MeasurableSpace E] (Q : Measure E)
    [SFinite Q] (s : ℝ≥0) :
    ((TauCeti.nnvolume.prod Q).restrict (Ici s ×ˢ univ)).map (Prod.map (· - s) id) =
      TauCeti.nnvolume.prod Q := by
  have hsub : Measurable fun u : ℝ≥0 ↦ u - s := by fun_prop
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← TauCeti.map_const_add_nnvolume,
    ← Measure.map_id (μ := Q), Measure.map_prod_map _ _ (measurable_const_add s) measurable_id,
    Measure.map_map (hsub.prodMap measurable_id) ((measurable_const_add s).prodMap measurable_id)]
  have hid : (Prod.map (· - s) id ∘ Prod.map (s + ·) id : ℝ≥0 × E → ℝ≥0 × E) = id := by
    ext p <;> simp
  rw [hid, Measure.map_id, Measure.map_id]

end MeasureTheory.Measure
