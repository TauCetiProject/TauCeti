/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Bounded holomorphic functions on a horizontal strip

`IsStripFunction c f` allows either sign of the height `c`, including the degenerate
strip at height zero. The two boundary norms control the whole strip. Functions
are determined by their values on the real edge. Uniformly Cauchy families with values
in a Banach space converge uniformly to strip functions.

KMS functions for a C⋆-action are strip functions with prescribed boundary values.
The norm estimate turns uniform control of differences on the two edges into uniform
control throughout the strip. This lets existence of KMS functions pass from a dense
set of coefficients to its closure.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §§3–4, in particular the closure argument of Theorem 3.9.
-/

public section

open Complex Filter Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `IsStripFunction c f` means that `f` is continuous and bounded on the closed strip
between imaginary parts `0` and `c`, and holomorphic on the open strip between them. -/
@[mk_iff isStripFunction_def]
structure IsStripFunction (c : ℝ) (f : ℂ → E) : Prop where
  continuousOn : ContinuousOn f (im ⁻¹' uIcc 0 c)
  isBounded_image : Bornology.IsBounded (f '' (im ⁻¹' uIcc 0 c))
  differentiableOn : DifferentiableOn ℂ f (im ⁻¹' uIoo 0 c)

namespace IsStripFunction

variable {c : ℝ} {f g : ℂ → E}

/-- Constant functions are strip functions at every height. -/
@[simp]
theorem const (v : E) : IsStripFunction c (fun _ => v) where
  continuousOn := continuousOn_const
  isBounded_image := (Bornology.isBounded_singleton (x := v)).subset
    (image_subset_iff.mpr fun _ _ => rfl)
  differentiableOn := differentiableOn_const _

/-- The zero function is a strip function at every height. -/
@[simp]
theorem zero : IsStripFunction c (0 : ℂ → E) := const 0

/-- Changing the values outside the closed strip preserves the strip conditions. -/
theorem congr (hf : IsStripFunction c f) (h : EqOn g f (im ⁻¹' uIcc 0 c)) :
    IsStripFunction c g where
  continuousOn := hf.continuousOn.congr h
  isBounded_image := h.image_eq.symm ▸ hf.isBounded_image
  differentiableOn := hf.differentiableOn.congr (h.mono (preimage_mono Ioo_subset_Icc_self))

/-- The difference of two strip functions is a strip function. -/
theorem sub (hf : IsStripFunction c f) (hg : IsStripFunction c g) :
    IsStripFunction c (f - g) where
  continuousOn := hf.continuousOn.sub hg.continuousOn
  isBounded_image := (hf.isBounded_image.sub hg.isBounded_image).subset
    (image_subset_iff.mpr fun _ hz => sub_mem_sub (mem_image_of_mem _ hz) (mem_image_of_mem _ hz))
  differentiableOn := hf.differentiableOn.sub hg.differentiableOn

/-- The sum of two strip functions is a strip function. -/
theorem add (hf : IsStripFunction c f) (hg : IsStripFunction c g) :
    IsStripFunction c (f + g) where
  continuousOn := hf.continuousOn.add hg.continuousOn
  isBounded_image := (hf.isBounded_image.add hg.isBounded_image).subset
    (image_subset_iff.mpr fun _ hz => add_mem_add (mem_image_of_mem _ hz) (mem_image_of_mem _ hz))
  differentiableOn := hf.differentiableOn.add hg.differentiableOn

/-- Scaling by a constant preserves boundedness and holomorphy on the strip. -/
theorem const_smul {R : Type*} [Monoid R] [DistribMulAction R E] [SMulCommClass ℂ R E]
    [ContinuousConstSMul R E] (hf : IsStripFunction c f) (a : R) :
    IsStripFunction c (fun z => a • f z) where
  continuousOn := hf.continuousOn.const_smul a
  isBounded_image := by
    rw [show (fun z => a • f z) = (a • (1 : E →L[ℂ] E)) ∘ f from rfl, image_comp]
    exact (a • (1 : E →L[ℂ] E)).lipschitzWith.isBounded_image hf.isBounded_image
  differentiableOn := hf.differentiableOn.const_smul a

/-- The negative of a strip function is a strip function. -/
theorem neg (hf : IsStripFunction c f) : IsStripFunction c (-f) := by
  simpa only [zero_sub] using (zero.sub hf)

/-- Strip functions agreeing on the real axis agree on the whole closed strip. -/
theorem eqOn (hf : IsStripFunction c f) (hg : IsStripFunction c g)
    (he : ∀ t : ℝ, f t = g t) : EqOn f g (im ⁻¹' uIcc 0 c) :=
  eqOn_im_preimage_uIcc_of_eq_on_real_axis hf.continuousOn hf.differentiableOn
    hg.continuousOn hg.differentiableOn he

/-- A common bound on the two edges controls the norm on the closed strip. -/
theorem norm_le (hf : IsStripFunction c f) {C : ℝ}
    (h₀ : ∀ t : ℝ, ‖f t‖ ≤ C) (hc : ∀ t : ℝ, ‖f (t + c * I)‖ ≤ C)
    {z : ℂ} (hz : z ∈ im ⁻¹' uIcc 0 c) : ‖f z‖ ≤ C := by
  have h {w : ℂ} (hw : w.im = 0 ∨ w.im = c) : ‖f w‖ ≤ C := by
    rw [← re_add_im w]
    rcases hw with hw | hw
    · simpa only [hw, ofReal_zero, zero_mul, add_zero] using h₀ w.re
    · rw [hw]
      exact hc _
  -- Unfold the unordered intervals so either sign of the height uses the same estimate.
  refine PhragmenLindelof.horizontal_strip_of_isBounded (a := 0 ⊓ c) (b := 0 ⊔ c)
    ⟨hf.differentiableOn, hf.continuousOn.mono (closure_minimal
      (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_im))⟩
    (hf.isBounded_image.subset (image_mono (preimage_mono Ioo_subset_Icc_self))) ?_ ?_ hz
  · intro w hw
    apply h
    rw [hw]
    exact (le_total 0 c).imp inf_eq_left.mpr inf_eq_right.mpr
  · intro w hw
    apply h
    rw [hw]
    exact (le_total c 0).imp sup_eq_left.mpr sup_eq_right.mpr

variable [CompleteSpace E] {ι : Type*} {l : Filter ι} {F : ι → ℂ → E}

/-- A uniform limit on the closed strip is again a strip function. -/
theorem of_tendstoUniformlyOn [l.NeBot] (hF : ∀ᶠ i in l, IsStripFunction c (F i))
    (h : TendstoUniformlyOn F f l (im ⁻¹' uIcc 0 c)) : IsStripFunction c f := by
  obtain ⟨hc, hb, hd⟩ := h.continuousOn_isBounded_differentiableOn
    (isOpen_Ioo.preimage continuous_im) (preimage_mono Ioo_subset_Icc_self)
    (hF.mono fun _ hi => ⟨hi.continuousOn, hi.isBounded_image, hi.differentiableOn⟩)
  exact ⟨hc, hb, hd⟩

/-- Uniformly Cauchy families of strip functions converge uniformly on the closed strip. -/
theorem exists_tendstoUniformlyOn_of_uniformCauchySeqOn
    (hF : ∀ᶠ i in l, IsStripFunction c (F i))
    (h : UniformCauchySeqOn F l (im ⁻¹' uIcc 0 c)) :
    ∃ f, IsStripFunction c f ∧ TendstoUniformlyOn F f l (im ⁻¹' uIcc 0 c) := by
  obtain ⟨f, ht, hc, hb, hd⟩ := h.exists_tendstoUniformlyOn_of_differentiableOn
    (isOpen_Ioo.preimage continuous_im) (preimage_mono Ioo_subset_Icc_self)
    (hF.mono fun _ hi => ⟨hi.continuousOn, hi.isBounded_image, hi.differentiableOn⟩)
  exact ⟨f, ⟨hc, hb, hd⟩, ht⟩

end IsStripFunction

end TauCeti
