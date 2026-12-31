/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.HalfLinePrimitive
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Triangle

/-!
# The integral over `(0, ∞)` of a convolution, when one factor converges conditionally

The convolution on the half-line of `f : ℝ → E` and `g : ℝ → E'` with respect to a continuous
bilinear map `L : E → E' → F` is `(f ∗ g)(t) = ∫₀ᵗ L (f u) (g (t - u)) du` for `t > 0` and `0` for
`t ≤ 0`; in Mathlib it is `MeasureTheory.posConvolution f g L`. Mathlib's
`MeasureTheory.integral_posConvolution` gives `∫₀^∞ (f ∗ g) = L (∫₀^∞ f) (∫₀^∞ g)` when both factors
are integrable on `(0, ∞)`. This file proves the same formula when only `f` is integrable there and
the integral of the locally integrable `g` converges as an improper integral, that is, `∫₀ᵀ g` has
a limit as `T → ∞`. The integral of `f ∗ g` then converges as an improper integral. This is the
analogue for integrals of Mertens' theorem on the Cauchy product of two series.

The proof integrates the convolution over `(0, T)`: by Fubini's theorem on a triangle, `∫₀ᵀ (f ∗ g)`
is the value at `T` of the convolution of `f` with the primitive `t ↦ ∫₀ᵗ g`. The primitive is
bounded and has a limit, so dominated convergence applies.

The integrability of one factor cannot be dropped: for the Bessel function `J₀`, whose integral over
`(0, ∞)` converges conditionally to `1`, the convolution `J₀ ∗ J₀` is the sine, and `∫₀ᵀ sin`
has no limit.

## Main results

* `MeasureTheory.LocallyIntegrableOn.posConvolution`: the half-line convolution of two functions
  that are locally integrable on `[0, ∞)` is locally integrable.
* `MeasureTheory.intervalIntegral_posConvolution`: `∫₀ᵀ (f ∗ g)` is the convolution of `f` with the
  primitive of `g`, at `T`.
* `MeasureTheory.tendsto_intervalIntegral_posConvolution_atTop`: the improper integral of `f ∗ g` is
  `L (∫₀^∞ f) (∫₀^∞ g)`, for `f` integrable on `(0, ∞)` and `g` with a convergent improper integral.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 10.4, p. 50, and the example `J₀ ∗ J₀`, p. 56.
* The local integrability is adapted from B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>), file `SFIT/Laplace/Convolution.lean`.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → E'}

/-- Up to time `T` the half-line convolution only sees the values of the factors on `[0, T]`. -/
private theorem posConvolution_indicator_Icc (L : E →L[ℝ] E' →L[ℝ] F) {t T : ℝ} (ht : t ≤ T) :
    posConvolution ((Icc 0 T).indicator f) ((Icc 0 T).indicator g) L volume t =
      posConvolution f g L volume t := by
  rw [posConvolution, posConvolution]
  by_cases ht0 : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht0, indicator_of_mem ht0]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (mem_Ioi.mp ht0).le] at hu
    have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht⟩
    have htu : t - u ∈ Icc 0 T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [indicator_of_mem hu', indicator_of_mem htu]
  · rw [indicator_of_notMem ht0, indicator_of_notMem ht0]

/-- The half-line convolution of two functions that are locally integrable on `[0, ∞)` is locally
integrable on `ℝ`. -/
theorem LocallyIntegrableOn.posConvolution (hf : LocallyIntegrableOn f (Ici 0))
    (hg : LocallyIntegrableOn g (Ici 0)) (L : E →L[ℝ] E' →L[ℝ] F) :
    LocallyIntegrable (posConvolution f g L) := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨T, hT⟩ := hK.bddAbove
  have hint := integrable_posConvolution
    ((hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).integrable_indicator
      (measurableSet_Icc (a := 0) (b := T))).integrableOn
    ((hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).integrable_indicator
      (measurableSet_Icc (a := 0) (b := T))).integrableOn (μ := volume) (ν := volume) L
  exact hint.integrableOn.congr_fun (fun t ht ↦ posConvolution_indicator_Icc L (hT ht))
    hK.measurableSet

/-- **The primitive of a half-line convolution** is the convolution with the primitive:
`∫₀ᵀ (f ∗ g) = (f ∗ G)(T)` with `G(t) = ∫₀ᵗ g`, if `f` and `g` are integrable on `(0, T]`. For
`T ≤ 0` both sides are `0`. -/
theorem intervalIntegral_posConvolution [CompleteSpace E'] {T : ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T)) (L : E →L[ℝ] E' →L[ℝ] F) :
    ∫ t in (0 : ℝ)..T, posConvolution f g L volume t =
      posConvolution f (fun t ↦ ∫ u in (0 : ℝ)..t, g u) L volume T := by
  by_cases hF : CompleteSpace F
  swap
  · simp [posConvolution, intervalIntegral, integral_of_not_completeSpace hF]
  rcases le_or_gt T 0 with hT | hT
  · have h0 (h : ℝ → E') {t : ℝ} (ht : t ≤ 0) : posConvolution f h L volume t = 0 := by
      rw [posConvolution, indicator_of_notMem (notMem_Ioi.mpr ht)]
    rw [h0 _ hT, intervalIntegral.integral_zero_ae (.of_forall fun t ht ↦ h0 g ?_)]
    rw [uIoc_of_ge hT] at ht
    exact ht.2
  -- Replace `f` and `g` by their restrictions to `[0, T]`, which are integrable on `ℝ`.
  set f₀ := (Icc 0 T).indicator f with hf₀_def
  set g₀ := (Icc 0 T).indicator g
  have hf₀ : Integrable f₀ := (integrable_indicator_iff measurableSet_Icc).mpr
    ((integrableOn_Icc_iff_integrableOn_Ioc).mpr hf)
  have hg₀ : Integrable g₀ := (integrable_indicator_iff measurableSet_Icc).mpr
    ((integrableOn_Icc_iff_integrableOn_Ioc).mpr hg)
  have hswap := intervalIntegral.integral_integral_swap_triangle (c := 0) (d := T)
    (g := fun t u ↦ L (f₀ u) (g₀ (t - u))) (hf₀.convolution_integrand L hg₀).integrableOn
  calc ∫ t in (0 : ℝ)..T, posConvolution f g L volume t
      = ∫ t in (0 : ℝ)..T, ∫ u in (0 : ℝ)..t, L (f₀ u) (g₀ (t - u)) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hT.le fun t ht ↦ ?_
        rw [← posConvolution_indicator_Icc L ht.2.le, posConvolution, indicator_of_mem ht.1]
    _ = ∫ u in (0 : ℝ)..T, ∫ t in u..T, L (f₀ u) (g₀ (t - u)) := hswap
    _ = ∫ u in (0 : ℝ)..T, L (f u) (∫ t in (0 : ℝ)..T - u, g t) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hT.le fun u hu ↦ ?_
        rw [(L (f₀ u)).intervalIntegral_comp_comm
            (Integrable.comp_sub_right hg₀ u).intervalIntegrable,
          intervalIntegral.integral_comp_sub_right (fun t ↦ g₀ t), sub_self,
          hf₀_def, indicator_of_mem (Ioo_subset_Icc_self hu)]
        congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [hu.2])] at ht
        exact indicator_of_mem (s := Icc 0 T) ⟨ht.1, by linarith [ht.2, hu.1]⟩ g
    _ = _ := by rw [posConvolution, indicator_of_mem (mem_Ioi.mpr hT)]

/-- **Mertens' theorem for integrals.** If `f` is integrable on `(0, ∞)`, `g` is locally integrable
on `[0, ∞)` and `∫₀ᵀ g → b` as `T → ∞`, then the integral of the half-line convolution
`(f ∗ g)(t) = ∫₀ᵗ L (f u) (g (t - u)) du` over `(0, T)` tends to `L (∫₀^∞ f) b`. -/
theorem tendsto_intervalIntegral_posConvolution_atTop [CompleteSpace E] [CompleteSpace E']
    [CompleteSpace F] {b : E'} (hf : IntegrableOn f (Ioi 0)) (hg : LocallyIntegrableOn g (Ici 0))
    (hb : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 b)) (L : E →L[ℝ] E' →L[ℝ] F) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, posConvolution f g L volume t) atTop
      (𝓝 (L (∫ t in Ioi 0, f t) b)) := by
  -- The primitive `G` of `g` is continuous, bounded on `[0, ∞)` and tends to `b`.
  set G := TauCeti.halfLinePrimitive g
  have hGc : Continuous G := TauCeti.continuous_halfLinePrimitive hg
  have hGb : Tendsto G atTop (𝓝 b) := hb.congr' <| by
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact (TauCeti.halfLinePrimitive_eq_integral_of_nonneg hT).symm
  obtain ⟨C, hC⟩ := hGc.continuousOn.exists_forall_ge_norm_le_of_tendsto (a := 0) hGb
  -- Dominated convergence for `∫₀ᵀ L (f u) (G (T - u)) du`.
  have hlim : Tendsto (fun T : ℝ ↦ ∫ u in Ioi 0, (Ioc 0 T).indicator
      (fun u ↦ L (f u) (G (T - u))) u) atTop (𝓝 (∫ u in Ioi 0, L (f u) b)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖L‖ * ‖f u‖ * C)
      (.of_forall fun T ↦ (L.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable
        (by fun_prop : Continuous fun u ↦ G (T - u)).aestronglyMeasurable).indicator
          measurableSet_Ioc)
      (.of_forall fun T ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
      ((hf.norm.const_mul _).mul_const C)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
      rw [mul_assoc]
      by_cases h : u ∈ Ioc 0 T
      · rw [indicator_of_mem h, ← mul_assoc]
        exact (L.le_opNorm₂ _ _).trans (by gcongr; exact hC _ (sub_nonneg.mpr h.2))
      · rw [indicator_of_notMem h, norm_zero]
        positivity
    · refine ((L (f u)).continuous.tendsto b |>.comp
        (hGb.comp (tendsto_atTop_add_const_right atTop (-u) tendsto_id))).congr' ?_
      filter_upwards [eventually_ge_atTop u] with T hT
      have hu' : u ∈ Ioc 0 T := ⟨hu, hT⟩
      simp [indicator_of_mem hu', sub_eq_add_neg]
  have hval : ∫ u in Ioi 0, L (f u) b = L (∫ t in Ioi 0, f t) b := by
    simpa only [ContinuousLinearMap.flip_apply] using (L.flip b).integral_comp_comm hf
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [intervalIntegral_posConvolution (hf.mono_set Ioc_subset_Ioi_self)
    ((hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self), posConvolution, indicator_of_mem (mem_Ioi.mpr hT),
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le hT.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  simp only [G, TauCeti.halfLinePrimitive_eq_integral_of_nonneg (sub_nonneg.mpr hu.2)]

end MeasureTheory
