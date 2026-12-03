/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Commute
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Evolution of the Oseen operator under the heat semigroup

Applying the heat flow to the velocity produced by the Oseen convolution advances its time
parameter. This is the operator identity used to restart the mild fluid integral equation.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal NNReal Convolution SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In the Hilbert space, Oseen convolution on a tensor field with square-integrable weak
divergence equals the projected heat evolution of that divergence. -/
theorem oseenConvolutionL_eq_lerayProjection_heatSemigroup {t : ℝ≥0} (ht : t ≠ 0)
    {F : E → E →L[ℝ] E} (hF : MemLp F 2 volume) (f : Lp E 2 (volume : Measure E))
    (hdiv : ∀ a, HasWeakDivergenceOn volume ⊤ (fun x ↦ adjoint (F x) a) fun x ↦ ⟪a, f x⟫) :
    oseenConvolutionL (le_refl 2) t (hF.toLp F) =
      lerayProjection volume (heatSemigroup ENNReal.ofNat_ne_top t f) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  apply Lp.ext
  refine (coeFn_oseenConvolutionL _ ht' _).trans ?_
  rw [convolution_congr _ .rfl hF.coeFn_toLp]
  exact (coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution ht hF f hdiv).symm

/-- The heat semigroup advances the Oseen time on tensor fields with square-integrable weak
divergence. -/
theorem heatSemigroup_oseenConvolutionL_of_hasWeakDivergenceOn (s : ℝ≥0) {t : ℝ≥0} (ht : t ≠ 0)
    {F : E → E →L[ℝ] E} (hF : MemLp F 2 volume) (f : Lp E 2 (volume : Measure E))
    (hdiv : ∀ a, HasWeakDivergenceOn volume ⊤ (fun x ↦ adjoint (F x) a) fun x ↦ ⟪a, f x⟫) :
    heatSemigroup ENNReal.ofNat_ne_top s (oseenConvolutionL (le_refl 2) t (hF.toLp F)) =
      oseenConvolutionL (le_refl 2) (s + t : ℝ≥0) (hF.toLp F) := by
  have hst : s + t ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (pos_iff_ne_zero.2 ht)).ne'
  rw [oseenConvolutionL_eq_lerayProjection_heatSemigroup ht hF f hdiv,
    oseenConvolutionL_eq_lerayProjection_heatSemigroup hst hF f hdiv,
    ← lerayProjection_heatSemigroup]
  congr 1
  exact ((heatSemigroup (p := 2) ENNReal.ofNat_ne_top).toStronglyContinuousSemigroup.map_add_apply
    s t f).symm

private theorem exists_hasWeakDivergenceOn_adjoint_schwartz (F : 𝓢(E, E →L[ℝ] E)) :
    ∃ f : Lp E 2 (volume : Measure E),
      ∀ a, HasWeakDivergenceOn volume ⊤ (fun x ↦ adjoint (F x) a) fun x ↦ ⟪a, f x⟫ := by
  let e := stdOrthonormalBasis ℝ E
  let D := SchwartzMap.fderivCLM ℝ E (E →L[ℝ] E) F
  let d : 𝓢(E, E) := ∑ i, SchwartzMap.evalCLM ℝ E E (e i)
    (SchwartzMap.evalCLM ℝ E (E →L[ℝ] E) (e i) D)
  refine ⟨d.toLp 2 volume, fun a ↦ ?_⟩
  let L : (E →L[ℝ] E) →L[ℝ] E := (apply ℝ E a).comp
    (adjoint : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).toContinuousLinearEquiv.toContinuousLinearMap
  have h := (L.contDiff.comp (F.smooth 1)).contDiffOn
    |>.hasWeakDivergenceOn (μ := (volume : Measure E)) (Ω := ⊤)
  refine h.congr_ae .rfl ?_
  rw [show (↑(⊤ : TopologicalSpace.Opens E) : Set E) = Set.univ by rfl, Measure.restrict_univ]
  filter_upwards [d.coeFn_toLp 2 (volume : Measure E)] with x hx
  rw [hx, fderiv_comp x L.differentiableAt F.differentiableAt, L.fderiv,
    LinearMap.trace_eq_sum_inner _ e]
  simp [d, D, L, inner_sum, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply,
    adjoint_inner_right, real_inner_comm]

private theorem oseenConvolutionL_schwartz_ae_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {t : ℝ≥0} (ht : t ≠ 0) (F : 𝓢(E, E →L[ℝ] E)) :
    oseenConvolutionL hpq t (F.toLp p volume) =ᵐ[volume]
      oseenConvolutionL (le_refl 2) t (F.toLp 2 volume) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  refine (coeFn_oseenConvolutionL _ ht' _).trans ?_
  rw [convolution_congr _ .rfl ((F.coeFn_toLp p volume).trans (F.coeFn_toLp 2 volume).symm)]
  exact (coeFn_oseenConvolutionL _ ht' _).symm

/-- **Heat evolution of Oseen convolution.** For every matrix field in `Lᵖ`,
`1 ≤ p ≤ q < ∞`, heat evolution for time `s` of the Oseen convolution at positive time
`t` equals the Oseen convolution at time `s + t` in `L^q`. -/
theorem heatSemigroup_oseenConvolutionL {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ∞) (s : ℝ≥0) {t : ℝ≥0} (ht : t ≠ 0)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    heatSemigroup hq s (oseenConvolutionL hpq t F) =
      oseenConvolutionL hpq (s + t : ℝ≥0) F := by
  have hst : s + t ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (pos_iff_ne_zero.2 ht)).ne'
  refine (SchwartzMap.denseRange_toLpCLM (F := E →L[ℝ] E) (μ := (volume : Measure E))
    (ne_top_of_le_ne_top hq hpq)).induction_on F (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro G
  obtain ⟨f, hf⟩ := exists_hasWeakDivergenceOn_adjoint_schwartz G
  have h := heatSemigroup_oseenConvolutionL_of_hasWeakDivergenceOn s ht (G.memLp 2 volume) f hf
  apply Lp.ext
  refine (heatSemigroup_ae_eq_of_ae_eq hq ENNReal.ofNat_ne_top s
    (oseenConvolutionL_schwartz_ae_eq hpq ht G)).trans ?_
  change heatSemigroup ENNReal.ofNat_ne_top s (oseenConvolutionL (le_refl 2) t
    ((G.memLp 2 volume).toLp G)) =ᵐ[volume] _
  rw [h]
  exact (oseenConvolutionL_schwartz_ae_eq hpq hst G).symm

end TauCeti
