/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution

/-!
# Forward convolutions on a bounded interval

The forward convolution `posConvolution f g L` of two functions on `ℝ` is
`x ↦ ∫₀^x L (f t) (g (x - t)) dt` for `x > 0`, and `0` for `x ≤ 0`. Its values on `(0, T]` depend
only on the values of `f` and `g` on `(0, T]`, so it is defined, almost everywhere, for functions
that are integrable on `(0, T]` and not necessarily on `(0, ∞)`. This file gives the resulting
calculus on `(0, T]`: integrability, additivity and associativity.

## Main results

* `MeasureTheory.posConvolution_of_pos`, `MeasureTheory.posConvolution_of_nonpos`: the value at
  `x > 0`, and the value `0` at `x ≤ 0`.
* `MeasureTheory.support_posConvolution_subset`, `MeasureTheory.posConvolution_eq_convolution`: the
  support lies in `(0, ∞)`, and for functions supported there it is the convolution.
* `MeasureTheory.posConvolution_of_not_completeSpace`: it is `0` for values in an incomplete space.
* `MeasureTheory.posConvolution_flip`: exchanging the two functions.
* `MeasureTheory.posConvolution_eq_convolution_indicator_Ioc`: on `(-∞, T]` the forward convolution
  is the convolution of the functions cut off to `(0, T]`.
* `MeasureTheory.posConvolution_congr_ae`: at `x ≤ T` it depends only on the values almost
  everywhere on `(0, T]`.
* `MeasureTheory.IntegrableOn.posConvolution`: integrability on `(0, T]`.
* `MeasureTheory.posConvolution_add_left_ae`, `MeasureTheory.posConvolution_add_right_ae`,
  `MeasureTheory.posConvolution_assoc_ae`: additivity and associativity almost everywhere on
  `(0, T]`.
-/

public section

open Function Set
open scoped Convolution

namespace MeasureTheory

variable {E E' E'' F F' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F''] {f f' : ℝ → E} {g g' : ℝ → E'} {k : ℝ → E''}
  {T x : ℝ}

/-- The forward convolution at `x > 0` is `∫₀^x L (f t) (g (x - t)) dν(t)`. -/
theorem posConvolution_of_pos (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F) (ν : Measure ℝ)
    (hx : 0 < x) : posConvolution f g L ν x = ∫ t in 0..x, L (f t) (g (x - t)) ∂ν := by
  rw [posConvolution, indicator_of_mem (mem_Ioi.2 hx)]

/-- The forward convolution vanishes on `(-∞, 0]`. -/
theorem posConvolution_of_nonpos (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) (hx : x ≤ 0) : posConvolution f g L ν x = 0 := by
  rw [posConvolution, indicator_of_notMem (notMem_Ioi.2 hx)]

/-- The forward convolution is supported in `(0, ∞)`. -/
theorem support_posConvolution_subset (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) : support (posConvolution f g L ν) ⊆ Ioi 0 := fun _ hx ↦
  mem_Ioi.2 (not_le.1 fun h ↦ hx (posConvolution_of_nonpos f g L ν h))

/-- For functions supported in `(0, ∞)` the forward convolution is the convolution. -/
theorem posConvolution_eq_convolution (L : E →L[ℝ] E' →L[ℝ] F) (ν : Measure ℝ)
    (hf : support f ⊆ Ioi 0) (hg : support g ⊆ Ioi 0) :
    posConvolution f g L ν = f ⋆[L, ν] g := by
  ext x
  have h0 : ∀ t ∉ Ioc 0 x, L (f t) (g (x - t)) = 0 := fun t ht ↦ by
    by_contra h
    have hft : f t ≠ 0 := fun h' ↦ h (by simp [h'])
    have hgt : g (x - t) ≠ 0 := fun h' ↦ h (by simp [h'])
    exact ht ⟨hf hft, (sub_pos.1 (hg hgt)).le⟩
  rw [convolution_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  rcases le_or_gt x 0 with hx | hx
  · rw [posConvolution_of_nonpos f g L ν hx, Ioc_eq_empty hx.not_gt, setIntegral_empty]
  · rw [posConvolution_of_pos f g L ν hx, intervalIntegral.integral_of_le hx.le]

/-- A forward convolution with values in an incomplete space is `0`, because every Bochner integral
there is. -/
theorem posConvolution_of_not_completeSpace (hF : ¬CompleteSpace F) (f : ℝ → E) (g : ℝ → E')
    (L : E →L[ℝ] E' →L[ℝ] F) (ν : Measure ℝ) : posConvolution f g L ν = 0 := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · rw [posConvolution_of_nonpos f g L ν hx, Pi.zero_apply]
  · rw [posConvolution_of_pos f g L ν hx, intervalIntegral.intervalIntegral_eq_integral_uIoc,
      integral_of_not_completeSpace hF, smul_zero, Pi.zero_apply]

/-- Exchanging the two functions in a forward convolution flips the bilinear map. -/
theorem posConvolution_flip (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F) (ν : Measure ℝ)
    [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [NullSingletonClass ν] :
    posConvolution g f L.flip ν = posConvolution f g L ν := by
  rw [posConvolution_eq_convolution_indicator g f L.flip ν,
    posConvolution_eq_convolution_indicator f g L ν, convolution_flip]

/-- At `x ≤ T` the forward convolution is the convolution of the functions cut off to
`(0, T]`. -/
theorem posConvolution_eq_convolution_indicator_Ioc (f : ℝ → E) (g : ℝ → E')
    (L : E →L[ℝ] E' →L[ℝ] F) (ν : Measure ℝ) [NullSingletonClass ν] (hx : x ≤ T) :
    posConvolution f g L ν x = ((Ioc 0 T).indicator f ⋆[L, ν] (Ioc 0 T).indicator g) x := by
  rw [posConvolution_eq_convolution_indicator f g L ν, convolution_def, convolution_def]
  congr 1 with t
  -- if both `t` and `x - t` are positive, then both are at most `T`
  by_cases ht : 0 < t
  · by_cases hxt : 0 < x - t
    · rw [indicator_of_mem (mem_Ioi.2 ht), indicator_of_mem (mem_Ioi.2 hxt),
        indicator_of_mem (⟨ht, by linarith⟩ : t ∈ Ioc 0 T),
        indicator_of_mem (⟨hxt, by linarith⟩ : x - t ∈ Ioc 0 T)]
    · simp [hxt]
  · simp [ht]

/-- The values of the forward convolution on `(-∞, T]` depend only on the values of the two
functions almost everywhere on `(0, T]`. -/
theorem posConvolution_congr_ae (L : E →L[ℝ] E' →L[ℝ] F)
    (hf : f =ᵐ[volume.restrict (Ioc 0 T)] f') (hg : g =ᵐ[volume.restrict (Ioc 0 T)] g')
    (hx : x ≤ T) : posConvolution f g L volume x = posConvolution f' g' L volume x := by
  rw [posConvolution_eq_convolution_indicator_Ioc f g L volume hx,
    posConvolution_eq_convolution_indicator_Ioc f' g' L volume hx,
    convolution_congr L ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 hf)
      ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 hg)]

/-- The forward convolution of two functions that are integrable on `(0, T]` is integrable on
`(0, T]`. -/
theorem IntegrableOn.posConvolution (hf : IntegrableOn f (Ioc 0 T)) (hg : IntegrableOn g (Ioc 0 T))
    (L : E →L[ℝ] E' →L[ℝ] F) : IntegrableOn (posConvolution f g L volume) (Ioc 0 T) :=
  (((integrable_indicator_iff measurableSet_Ioc).2 hf).integrable_convolution L
    ((integrable_indicator_iff measurableSet_Ioc).2 hg)).integrableOn.congr_fun
    (fun _ hx ↦ (posConvolution_eq_convolution_indicator_Ioc f g L volume hx.2).symm)
    measurableSet_Ioc

/-- The forward convolution of functions that are integrable on `(0, T]` is additive in the first
function, almost everywhere on `(0, T]`. -/
theorem posConvolution_add_left_ae (L : E →L[ℝ] E' →L[ℝ] F) (hf : IntegrableOn f (Ioc 0 T))
    (hf' : IntegrableOn f' (Ioc 0 T)) (hg : IntegrableOn g (Ioc 0 T)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 T), posConvolution (fun t ↦ f t + f' t) g L volume x =
      posConvolution f g L volume x + posConvolution f' g L volume x := by
  rw [← integrable_indicator_iff measurableSet_Ioc] at hf hf' hg
  filter_upwards [ae_restrict_of_ae (hf.ae_convolution_exists L hg),
    ae_restrict_of_ae (hf'.ae_convolution_exists L hg), ae_restrict_mem measurableSet_Ioc]
    with x h h' hx
  simp only [posConvolution_eq_convolution_indicator_Ioc _ _ L volume hx.2]
  rw [← h.add_distrib h', ← indicator_add', Pi.add_def]

/-- The forward convolution of functions that are integrable on `(0, T]` is additive in the second
function, almost everywhere on `(0, T]`. -/
theorem posConvolution_add_right_ae (L : E →L[ℝ] E' →L[ℝ] F) (hf : IntegrableOn f (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T)) (hg' : IntegrableOn g' (Ioc 0 T)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 T), posConvolution f (fun t ↦ g t + g' t) L volume x =
      posConvolution f g L volume x + posConvolution f g' L volume x := by
  rw [← integrable_indicator_iff measurableSet_Ioc] at hf hg hg'
  filter_upwards [ae_restrict_of_ae (hf.ae_convolution_exists L hg),
    ae_restrict_of_ae (hf.ae_convolution_exists L hg'), ae_restrict_mem measurableSet_Ioc]
    with x h h' hx
  simp only [posConvolution_eq_convolution_indicator_Ioc _ _ L volume hx.2]
  rw [← h.distrib_add h', ← indicator_add', Pi.add_def]

omit [NormedSpace ℝ E] in
/-- A function that is integrable on `(0, T]` agrees almost everywhere there with an integrable
function supported in `(0, ∞)`. -/
private theorem IntegrableOn.exists_integrable_support_subset_Ioi (hf : IntegrableOn f (Ioc 0 T)) :
    ∃ u, support u ⊆ Ioi 0 ∧ Integrable u ∧ f =ᵐ[volume.restrict (Ioc 0 T)] u :=
  ⟨(Ioc 0 T).indicator f, support_indicator_subset.trans Ioc_subset_Ioi_self,
    (integrable_indicator_iff measurableSet_Ioc).2 hf,
    (indicator_ae_eq_restrict measurableSet_Ioc.nullMeasurableSet).symm⟩

/-- **Associativity of the forward convolution on a bounded interval**: for functions that are
integrable on `(0, T]`, `(f ⋆ g) ⋆ k = f ⋆ (g ⋆ k)` almost everywhere on `(0, T]`, for bilinear
maps with `L₂ (L a b) c = L₃ a (L₄ b c)`. -/
theorem posConvolution_assoc_ae [CompleteSpace F] [CompleteSpace F'']
    (L : E →L[ℝ] E' →L[ℝ] F) (L₂ : F →L[ℝ] E'' →L[ℝ] F') (L₃ : E →L[ℝ] F'' →L[ℝ] F')
    (L₄ : E' →L[ℝ] E'' →L[ℝ] F'') (hL : ∀ a b c, L₂ (L a b) c = L₃ a (L₄ b c))
    (hf : IntegrableOn f (Ioc 0 T)) (hg : IntegrableOn g (Ioc 0 T))
    (hk : IntegrableOn k (Ioc 0 T)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 T),
      posConvolution (posConvolution f g L volume) k L₂ volume x =
        posConvolution f (posConvolution g k L₄ volume) L₃ volume x := by
  by_cases hF' : CompleteSpace F'
  swap
  · simp [posConvolution_of_not_completeSpace hF']
  -- `u`, `v`, `w` are the three functions cut off to `(0, T]`
  obtain ⟨u, hu, hui, hfu⟩ := hf.exists_integrable_support_subset_Ioi
  obtain ⟨v, hv, hvi, hgv⟩ := hg.exists_integrable_support_subset_Ioi
  obtain ⟨w, hw, hwi, hkw⟩ := hk.exists_integrable_support_subset_Ioi
  have hfg : posConvolution f g L volume =ᵐ[volume.restrict (Ioc 0 T)] u ⋆[L, volume] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [posConvolution_congr_ae L hfu hgv hx.2, posConvolution_eq_convolution L volume hu hv]
  have hgk : posConvolution g k L₄ volume =ᵐ[volume.restrict (Ioc 0 T)] v ⋆[L₄, volume] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [posConvolution_congr_ae L₄ hgv hkw hx.2, posConvolution_eq_convolution L₄ volume hv hw]
  have huv : support (u ⋆[L, volume] v) ⊆ Ioi 0 :=
    posConvolution_eq_convolution L volume hu hv ▸ support_posConvolution_subset u v L volume
  have hvw : support (v ⋆[L₄, volume] w) ⊆ Ioi 0 :=
    posConvolution_eq_convolution L₄ volume hv hw ▸ support_posConvolution_subset v w L₄ volume
  filter_upwards [ae_restrict_of_ae (hui.norm.ae_convolution_exists (.mul ℝ ℝ)
    (hvi.norm.integrable_convolution (.mul ℝ ℝ) hwi.norm)), ae_restrict_mem measurableSet_Ioc]
    with x h hx
  rw [posConvolution_congr_ae L₂ hfg hkw hx.2, posConvolution_eq_convolution L₂ volume huv hw,
    posConvolution_congr_ae L₃ hfu hgk hx.2, posConvolution_eq_convolution L₃ volume hu hvw]
  exact convolution_assoc L L₂ L₃ L₄ hL hui.aestronglyMeasurable hvi.aestronglyMeasurable
    hwi.aestronglyMeasurable (hui.ae_convolution_exists L hvi)
    (hvi.norm.ae_convolution_exists (.mul ℝ ℝ) hwi.norm) h

end MeasureTheory
