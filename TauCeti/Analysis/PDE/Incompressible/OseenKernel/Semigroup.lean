/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Commute
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix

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

/-- The heat semigroup advances the Oseen time on tensor fields with square-integrable weak
divergence. -/
private theorem heatSemigroup_oseenConvolutionL_of_hasWeakDivergenceOn
    (s : ℝ≥0) {t : ℝ≥0} (ht : t ≠ 0)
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

private theorem oseenConvolutionL_schwartz_ae_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {t : ℝ≥0} (ht : t ≠ 0) (F : 𝓢(E, E →L[ℝ] E)) :
    oseenConvolutionL hpq t (F.toLp p volume) =ᵐ[volume]
      oseenConvolutionL (le_refl 2) t ((F.memLp 2 two_ne_zero volume).toLp F) := by
  exact oseenConvolutionL_ae_eq_of_ae_eq hpq (le_refl 2)
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
    ((F.coeFn_toLp (p := p) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume).trans
      (F.memLp 2 two_ne_zero volume).coeFn_toLp.symm)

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
  obtain ⟨f, hf⟩ := G.exists_hasWeakDivergenceOn_adjoint_apply
  have h := heatSemigroup_oseenConvolutionL_of_hasWeakDivergenceOn s ht
    (G.memLp 2 two_ne_zero volume) f hf
  apply Lp.ext
  refine (heatSemigroup_ae_eq_of_ae_eq hq ENNReal.ofNat_ne_top s
    (oseenConvolutionL_schwartz_ae_eq hpq ht G)).trans ?_
  rw [h]
  exact (oseenConvolutionL_schwartz_ae_eq hpq hst G).symm

end TauCeti
