/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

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
@[simp] theorem posConvolution_of_nonpos (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) (hx : x ≤ 0) : posConvolution f g L ν x = 0 := by
  rw [posConvolution, indicator_of_notMem (notMem_Ioi.2 hx)]

/-- The forward convolution is supported in `(0, ∞)`. -/
theorem support_posConvolution_subset (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) : support (posConvolution f g L ν) ⊆ Ioi 0 := support_indicator_subset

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
  simp [posConvolution, intervalIntegral.integral_of_not_completeSpace hF, Pi.zero_def]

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
  symm
  rw [posConvolution_eq_convolution_indicator f g L ν, ← Ioi_inter_Iic, inter_comm,
    ← indicator_indicator, ← indicator_indicator,
    convolution_indicator_eq_of_forall_sub_mem L, indicator_convolution_eq_of_forall_sub_mem L]
  · exact fun t ht ↦ (sub_pos.mp (mem_Ioi.mp (support_indicator_subset ht))).le.trans hx
  · intro t ht
    rw [indicator_indicator] at ht
    have ht' : 0 < t := (support_indicator_subset ht).2
    exact (sub_le_self x ht'.le).trans hx

variable {μ : Measure ℝ} [SFinite μ] [μ.IsAddRightInvariant]

-- All singletons have the same mass, and almost every one has mass zero.
local instance : NullSingletonClass μ := by
  obtain ⟨y, hy⟩ := (Measure.ae_measure_singleton_eq_zero (μ := volume) μ).exists
  refine ⟨fun x ↦ ?_⟩
  rw [← measure_preimage_add_right μ (x - y) {x},
    show (· + (x - y)) ⁻¹' {x} = {y} by ext z; simp]
  exact hy

/-- The values of the forward convolution on `(-∞, T]` depend only on the values of the two
functions almost everywhere on `(0, T]`. -/
theorem posConvolution_congr_ae (L : E →L[ℝ] E' →L[ℝ] F)
    (hf : f =ᵐ[μ.restrict (Ioc 0 T)] f') (hg : g =ᵐ[μ.restrict (Ioc 0 T)] g')
    (hx : x ≤ T) : posConvolution f g L μ x = posConvolution f' g' L μ x := by
  rw [posConvolution_eq_convolution_indicator_Ioc f g L μ hx,
    posConvolution_eq_convolution_indicator_Ioc f' g' L μ hx,
    convolution_congr L ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 hf)
      ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 hg)]

variable {ν : Measure ℝ} [SFinite ν] [NullSingletonClass ν]

/-- The forward convolution of two functions that are integrable on `(0, T]` is integrable on
`(0, T]`. -/
theorem IntegrableOn.posConvolution
    (hf : IntegrableOn f (Ioc 0 T) ν) (hg : IntegrableOn g (Ioc 0 T) μ)
    (L : E →L[ℝ] E' →L[ℝ] F) : IntegrableOn (posConvolution f g L ν) (Ioc 0 T) μ :=
  (((integrable_indicator_iff measurableSet_Ioc).2 hf).convolution_integrand L
    ((integrable_indicator_iff measurableSet_Ioc).2 hg)).integral_prod_left.integrableOn.congr_fun
    (fun _ hx ↦ (posConvolution_eq_convolution_indicator_Ioc f g L ν hx.2).symm)
    measurableSet_Ioc

omit [NullSingletonClass ν] in
private theorem ae_convolutionExistsAt_indicator_Ioc (L : E →L[ℝ] E' →L[ℝ] F)
    (hf : IntegrableOn f (Ioc 0 T) ν)
    (hg : IntegrableOn g (Ioc 0 T) μ) :
    ∀ᵐ x ∂μ.restrict (Ioc 0 T),
      ConvolutionExistsAt ((Ioc 0 T).indicator f) ((Ioc 0 T).indicator g) x L ν :=
  ae_restrict_of_ae (((integrable_indicator_iff measurableSet_Ioc).2 hf).ae_convolution_exists L
    ((integrable_indicator_iff measurableSet_Ioc).2 hg))

/-- The forward convolution of functions that are integrable on `(0, T]` is additive in the first
function, almost everywhere on `(0, T]`. -/
theorem posConvolution_add_left_ae (L : E →L[ℝ] E' →L[ℝ] F)
    (hf : IntegrableOn f (Ioc 0 T) ν) (hf' : IntegrableOn f' (Ioc 0 T) ν)
    (hg : IntegrableOn g (Ioc 0 T) μ) :
    ∀ᵐ x ∂μ.restrict (Ioc 0 T), posConvolution (fun t ↦ f t + f' t) g L ν x =
      posConvolution f g L ν x + posConvolution f' g L ν x := by
  filter_upwards [ae_convolutionExistsAt_indicator_Ioc L hf hg,
    ae_convolutionExistsAt_indicator_Ioc L hf' hg, ae_restrict_mem measurableSet_Ioc]
    with x h h' hx
  simp only [posConvolution_eq_convolution_indicator_Ioc _ _ L ν hx.2]
  rw [← h.add_distrib h', ← indicator_add', Pi.add_def]

/-- The forward convolution of functions that are integrable on `(0, T]` is additive in the second
function, almost everywhere on `(0, T]`. -/
theorem posConvolution_add_right_ae (L : E →L[ℝ] E' →L[ℝ] F)
    (hf : IntegrableOn f (Ioc 0 T) ν) (hg : IntegrableOn g (Ioc 0 T) μ)
    (hg' : IntegrableOn g' (Ioc 0 T) μ) :
    ∀ᵐ x ∂μ.restrict (Ioc 0 T), posConvolution f (fun t ↦ g t + g' t) L ν x =
      posConvolution f g L ν x + posConvolution f g' L ν x := by
  filter_upwards [ae_convolutionExistsAt_indicator_Ioc L hf hg,
    ae_convolutionExistsAt_indicator_Ioc L hf hg', ae_restrict_mem measurableSet_Ioc]
    with x h h' hx
  simp only [posConvolution_eq_convolution_indicator_Ioc _ _ L ν hx.2]
  rw [← h.distrib_add h', ← indicator_add', Pi.add_def]

/-- **Associativity of the forward convolution on a bounded interval**: for functions that are
integrable on `(0, T]`, `(f ⋆ g) ⋆ k = f ⋆ (g ⋆ k)` almost everywhere on `(0, T]`, for bilinear
maps with `L₂ (L a b) c = L₃ a (L₄ b c)`. -/
theorem posConvolution_assoc_ae [CompleteSpace F] [CompleteSpace F'']
    (L : E →L[ℝ] E' →L[ℝ] F) (L₂ : F →L[ℝ] E'' →L[ℝ] F') (L₃ : E →L[ℝ] F'' →L[ℝ] F')
    (L₄ : E' →L[ℝ] E'' →L[ℝ] F'') (hL : ∀ a b c, L₂ (L a b) c = L₃ a (L₄ b c))
    (hf : IntegrableOn f (Ioc 0 T) μ) (hg : IntegrableOn g (Ioc 0 T) μ)
    (hk : IntegrableOn k (Ioc 0 T) μ) :
    ∀ᵐ x ∂μ.restrict (Ioc 0 T),
      posConvolution (posConvolution f g L μ) k L₂ μ x =
        posConvolution f (posConvolution g k L₄ μ) L₃ μ x := by
  by_cases hF' : CompleteSpace F'
  swap
  · simp [posConvolution_of_not_completeSpace hF']
  -- `u`, `v`, `w` are the three functions cut off to `(0, T]`
  let u := (Ioc 0 T).indicator f
  let v := (Ioc 0 T).indicator g
  let w := (Ioc 0 T).indicator k
  have hui : Integrable u μ := hf.integrable_indicator measurableSet_Ioc
  have hvi : Integrable v μ := hg.integrable_indicator measurableSet_Ioc
  have hwi : Integrable w μ := hk.integrable_indicator measurableSet_Ioc
  have hu : support u ⊆ Ioi 0 := support_indicator_subset.trans Ioc_subset_Ioi_self
  have hv : support v ⊆ Ioi 0 := support_indicator_subset.trans Ioc_subset_Ioi_self
  have hw : support w ⊆ Ioi 0 := support_indicator_subset.trans Ioc_subset_Ioi_self
  have hs : NullMeasurableSet (Ioc 0 T) μ := measurableSet_Ioc.nullMeasurableSet
  have hfu : f =ᵐ[μ.restrict (Ioc 0 T)] u := (indicator_ae_eq_restrict hs).symm
  have hkw : k =ᵐ[μ.restrict (Ioc 0 T)] w := (indicator_ae_eq_restrict hs).symm
  have hfg : posConvolution f g L μ =ᵐ[μ.restrict (Ioc 0 T)] u ⋆[L, μ] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact posConvolution_eq_convolution_indicator_Ioc f g L μ hx.2
  have hgk : posConvolution g k L₄ μ =ᵐ[μ.restrict (Ioc 0 T)] v ⋆[L₄, μ] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact posConvolution_eq_convolution_indicator_Ioc g k L₄ μ hx.2
  have huv : support (u ⋆[L, μ] v) ⊆ Ioi 0 :=
    posConvolution_eq_convolution L μ hu hv ▸ support_posConvolution_subset u v L μ
  have hvw : support (v ⋆[L₄, μ] w) ⊆ Ioi 0 :=
    posConvolution_eq_convolution L₄ μ hv hw ▸ support_posConvolution_subset v w L₄ μ
  filter_upwards [ae_restrict_of_ae (hui.norm.ae_convolution_exists (.mul ℝ ℝ)
    (hvi.norm.integrable_convolution (.mul ℝ ℝ) hwi.norm)), ae_restrict_mem measurableSet_Ioc]
    with x h hx
  rw [posConvolution_congr_ae L₂ hfg hkw hx.2, posConvolution_eq_convolution L₂ μ huv hw,
    posConvolution_congr_ae L₃ hfu hgk hx.2, posConvolution_eq_convolution L₃ μ hu hvw]
  exact convolution_assoc L L₂ L₃ L₄ hL hui.aestronglyMeasurable hvi.aestronglyMeasurable
    hwi.aestronglyMeasurable (hui.ae_convolution_exists L hvi)
    (hvi.norm.ae_convolution_exists (.mul ℝ ℝ) hwi.norm) h

open ContinuousLinearMap (lsmul) in
/-- If the vector-valued function `f` and scalar kernels `k` and `r` are all integrable on
`(0, T]`, then `(f * k) * r = f * (k * r)` almost everywhere there, even if the target space
is incomplete. -/
theorem posConvolution_smul_assoc_ae {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    {f : ℝ → V} {k r : ℝ → 𝕜}
    (hf : IntegrableOn f (Ioc 0 T) μ) (hk : IntegrableOn k (Ioc 0 T) μ)
    (hr : IntegrableOn r (Ioc 0 T) μ) :
    ∀ᵐ t ∂μ.restrict (Ioc 0 T),
      posConvolution (posConvolution f k (lsmul ℝ 𝕜).flip μ) r (lsmul ℝ 𝕜).flip μ t =
        posConvolution f (posConvolution k r (.mul ℝ 𝕜) μ) (lsmul ℝ 𝕜).flip μ t := by
  by_cases hE : CompleteSpace V
  · exact posConvolution_assoc_ae _ _ _ _ (fun a b c ↦ by simp [mul_smul, smul_comm b c]) hf hk hr
  · simp [posConvolution_of_not_completeSpace hE]

end MeasureTheory
