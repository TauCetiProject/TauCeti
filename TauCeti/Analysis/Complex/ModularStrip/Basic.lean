/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.PhragmenLindelof
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Bounded holomorphic functions on the lower modular strip

The two boundary norms control the whole strip. This lets both conjugate and
independent boundary data pass to uniform limits. The sign convention puts the
second boundary at imaginary part −1. Boundary uniqueness uses the Schwarz reflection
principle and the norm estimate uses the Phragmén–Lindelöf principle.
-/

open Complex Set Filter
open scoped Topology

namespace TauCeti.Modular

local notation "D" => im ⁻¹' Icc (-1) 0
local notation "D₀" => im ⁻¹' Ioo (-1) 0

/-- Bounded holomorphic strip functions with continuous boundary values. -/
public structure IsLowerStrip (f : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn f D
  isBounded_image : Bornology.IsBounded (f '' D)
  differentiableOn : DifferentiableOn ℂ f D₀

namespace IsLowerStrip

variable {f g : ℂ → ℂ}

/-- Subtraction preserves the strip bounds and regularity. -/
public theorem sub (hf : IsLowerStrip f) (hg : IsLowerStrip g) :
    IsLowerStrip (f - g) where
  continuousOn := hf.continuousOn.sub hg.continuousOn
  isBounded_image := (hf.isBounded_image.sub hg.isBounded_image).subset
    (image_subset_iff.mpr fun z hz => ⟨f z, mem_image_of_mem f hz,
      g z, mem_image_of_mem g hz, rfl⟩)
  differentiableOn := hf.differentiableOn.sub hg.differentiableOn

/-- Addition preserves the strip bounds and regularity. -/
public theorem add (hf : IsLowerStrip f) (hg : IsLowerStrip g) :
    IsLowerStrip (f + g) where
  continuousOn := hf.continuousOn.add hg.continuousOn
  isBounded_image := (hf.isBounded_image.add hg.isBounded_image).subset
    (image_subset_iff.mpr fun z hz => ⟨f z, mem_image_of_mem f hz,
      g z, mem_image_of_mem g hz, rfl⟩)
  differentiableOn := hf.differentiableOn.add hg.differentiableOn

/-- Multiply a strip function by a constant. -/
public theorem const_mul (hf : IsLowerStrip f) (c : ℂ) :
    IsLowerStrip (fun z => c * f z) where
  continuousOn := continuousOn_const.mul hf.continuousOn
  isBounded_image := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_image
    refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (mem_image_of_mem f hz)) (norm_nonneg _)
  differentiableOn := hf.differentiableOn.const_mul c

/-- Agreement on the real axis gives agreement on the closed strip. -/
public theorem eqOn_of_apply_ofReal (hf : ContinuousOn f D) (hf₀ : DifferentiableOn ℂ f D₀)
    (hc : ContinuousOn g D)
    (hd : DifferentiableOn ℂ g D₀) (he : ∀ t : ℝ, f t = g t) : EqOn f g D := by
  have hle : (-1 : ℝ) ≤ 0 := by norm_num
  have h := eqOn_zero_im_preimage_uIcc_of_zero_on_real_axis (c := -1) (f := f - g)
    (by rw [uIcc_of_ge hle]; exact hf.sub hc)
    (by rw [uIoo_of_ge hle]; exact hf₀.sub hd)
    (fun t => by simp [he])
  rw [uIcc_of_ge hle] at h
  exact fun _ hz => sub_eq_zero.mp (h hz)

/-- A common bound on the two edges controls the closed strip. -/
public theorem norm_le (hf : IsLowerStrip f) {C : ℝ}
    (ha : ∀ t : ℝ, ‖f t‖ ≤ C) (hb : ∀ t : ℝ, ‖f (t - I)‖ ≤ C)
    {z : ℂ} (hz : z ∈ D) : ‖f z‖ ≤ C := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_image
  refine PhragmenLindelof.horizontal_strip
    ⟨hf.differentiableOn, hf.continuousOn.mono ?_⟩
    ⟨0, div_pos Real.pi_pos (by norm_num), 0, ?_⟩ ?_ ?_ hz.1 hz.2
  · rw [closure_preimage_im, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
  · simp only [zero_mul, Real.exp_zero]
    refine Asymptotics.IsBigO.of_bound B (eventually_inf_principal.mpr <|
      .of_forall fun w hw => ?_)
    simpa using hB _ (mem_image_of_mem f (preimage_mono Ioo_subset_Icc_self hw))
  · intro w hw
    rw [← re_add_im w, hw, ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg]
    exact hb _
  · intro w hw
    rw [← re_add_im w, hw, ofReal_zero, zero_mul, add_zero]
    exact ha _

/-- Uniformly Cauchy strip functions have a limit in the same class. -/
public theorem exists_of_cauchy {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, IsLowerStrip (F n)) (hC : UniformCauchySeqOn F atTop D) :
    ∃ f, IsLowerStrip f ∧ ∀ z ∈ D, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
  classical
  let f := fun z => limUnder atTop (fun n => F n z)
  have hlim (z : ℂ) (hz : z ∈ im ⁻¹' Icc (-1) 0) :
      Tendsto (fun n => F n z) atTop (𝓝 (f z)) :=
    (hC.cauchySeq hz).tendsto_limUnder
  have h := hC.tendstoUniformlyOn_of_tendsto hlim
  refine ⟨f, ⟨h.continuousOn (Frequently.of_forall fun n => (hF n).continuousOn),
    ?_, ?_⟩, hlim⟩
  · obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one).exists
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hF n).isBounded_image
    refine isBounded_iff_forall_norm_le.mpr ⟨1 + B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    apply (norm_le_norm_sub_add (f z) (F n z)).trans
    exact add_le_add (by simpa only [dist_eq_norm] using (hn z hz).le)
      (hB _ (mem_image_of_mem _ hz))
  · exact (h.mono (preimage_mono Ioo_subset_Icc_self)).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun n => (hF n).differentiableOn) (isOpen_Ioo.preimage continuous_im)

end IsLowerStrip

end TauCeti.Modular
