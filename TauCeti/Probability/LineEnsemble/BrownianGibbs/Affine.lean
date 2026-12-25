/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LineEnsemble.Affine
public import TauCeti.Probability.LineEnsemble.BrownianGibbs.Basic

/-!
# Affine invariance of the Brownian Gibbs property

A line ensemble has the Brownian Gibbs property of rate `θ` if and only if the ensemble obtained by
multiplying its curves by `c > 0` and adding an affine function of time `t ↦ α + γ * t` has it at
rate `c ^ 2 * θ`.

With `c = √2⁻¹` and `α = γ = 0` this relates the two normalisations of the parabolic Airy line
ensemble in the literature: for the stationary Airy line ensemble `𝒜`, the ensemble
`𝒜 i t - t ^ 2` is the one of rate `2`, and `√2⁻¹` times it is the one of rate `1`.

## Main results

* `TauCeti.resampledMeasure_affineTransformLines`: the effect on the resampled laws.
* `TauCeti.isBrownianGibbs_map_affineTransformLines_iff`: the effect on the Brownian Gibbs property.

## References

* I. Corwin, A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), Definition 2.2 and Theorem 3.1.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

section Configurations

variable {ι : Type*} [TopologicalSpace ι] {Λ : Set ℝ} {c : ℝ}

/-- The transformation preserves the information outside a block. -/
theorem comap_affineTransformLines_exteriorEvents [Preorder ι] {k l : ι} {a b : ℝ} (hc : c ≠ 0)
    (α γ : ℝ) :
    (exteriorEvents k l a b).comap (affineTransformLines (Λ := Λ) c α γ) =
      exteriorEvents k l a b := by
  have hle (c α γ : ℝ) :
      (exteriorEvents k l a b).comap (affineTransformLines (ι := ι) (Λ := Λ) c α γ) ≤
        exteriorEvents k l a b := by
    refine comap_exteriorEvents_le_iff.2 fun p hp ↦ ?_
    simp only [affineTransformLines_apply]
    exact ((measurable_eval_exteriorEvents hp).const_mul c).add_const _
  refine (hle c α γ).antisymm ?_
  have h := MeasurableSpace.comap_mono (g := affineTransformLines (Λ := Λ) c α γ)
    (hle c⁻¹ (-(c⁻¹ * α)) (-(c⁻¹ * γ)))
  rw [MeasurableSpace.comap_comp] at h
  rwa [affineTransformLines_inv_comp_affineTransformLines hc α γ, MeasurableSpace.comap_id] at h

/-- The upper barrier of the transformed configuration is the transformed upper barrier. -/
theorem upperBarrier_affineTransformLines [Preorder ι] [PredOrder ι] {a b : ℝ} (hc : 0 < c)
    (α γ : ℝ) (k : ι) (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    ⇑(upperBarrier k h (affineTransformLines c α γ L)) =
      fun t ↦ c * upperBarrier k h L t + (α + γ * t : ℝ) := by
  ext t
  by_cases hk : IsMin k
  · simp [hk, EReal.coe_mul_top_of_pos hc, -EReal.coe_add]
  · simp [upperBarrier_apply hk]

/-- The lower barrier of the transformed configuration is the transformed lower barrier. -/
theorem lowerBarrier_affineTransformLines [Preorder ι] [SuccOrder ι] {a b : ℝ} (hc : 0 < c)
    (α γ : ℝ) (l : ι) (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    ⇑(lowerBarrier l h (affineTransformLines c α γ L)) =
      fun t ↦ c * lowerBarrier l h L t + (α + γ * t : ℝ) := by
  ext t
  by_cases hl : IsMax l
  · simp [hl, EReal.coe_mul_bot_of_pos hc]
  · simp [lowerBarrier_apply hl]

end Configurations

section Gibbs

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [LinearOrder ι]
  [LocallyFiniteOrder ι] [PredOrder ι] [SuccOrder ι] {Λ : Set ℝ} {c θ : ℝ} {a b : ℝ}

/-- The transformation carries the resampled laws of a configuration to those of the transformed
configuration, at the rate multiplied by `c ^ 2`. -/
theorem resampledMeasure_affineTransformLines (hc : 0 < c) (θ α γ : ℝ) (k l : ι) (hab : a ≤ b)
    (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    resampledMeasure (c ^ 2 * θ) k l hab h (affineTransformLines c α γ L) =
      (resampledMeasure θ k l hab h L).map (affineTransformLines c α γ) := by
  simp only [resampledMeasure_def, map_affineTransformLines_avoidingBridgeMeasure hc,
    affineTransformLines_apply, upperBarrier_affineTransformLines hc,
    lowerBarrier_affineTransformLines hc]

variable {μ : Measure C(ι × Λ, ℝ)}

/-- If a line ensemble has the Brownian Gibbs property of rate `θ`, then multiplying its curves by
`c > 0` and adding `α + γ * t` gives an ensemble with the property at rate `c ^ 2 * θ`. -/
theorem IsBrownianGibbs.map_affineTransformLines (hμ : IsBrownianGibbs θ μ) (hc : 0 < c) (α γ : ℝ) :
    IsBrownianGibbs (c ^ 2 * θ) (μ.map (affineTransformLines c α γ)) := by
  have hemb := measurableEmbedding_affineTransformLines (ι := ι) (Λ := Λ) hc.ne' α γ
  refine ⟨hemb.ae_map_iff.2 (hμ.ae_isStrictlyOrdered.mono fun L ↦
    (isStrictlyOrdered_affineTransformLines_iff hc α γ).2), fun k l hkl a b hab h F hF hFb ↦
    (condExp_map_ae_eq_integral_resampledMeasure_iff hemb.measurable hab.le h hF).2 ?_⟩
  have hA := (continuous_affineTransformLines (ι := Icc k l) (Λ := Icc a b) c α γ).measurable
  rw [comap_affineTransformLines_exteriorEvents hc.ne']
  simp only [restrictLines_affineTransformLines, resampledMeasure_affineTransformLines hc,
    integral_map hA.aemeasurable hF.aestronglyMeasurable]
  exact hμ.condExp_ae_eq hkl hab h (hF.comp hA) (hFb.imp fun C hC z ↦ hC _)

/-- **Affine invariance of the Brownian Gibbs property.** For `c > 0`, a line ensemble `L` has the
Brownian Gibbs property of rate `θ` if and only if `c * L (i, t) + (α + γ * t)` has it at rate
`c ^ 2 * θ`. -/
theorem isBrownianGibbs_map_affineTransformLines_iff (hc : 0 < c) (α γ : ℝ) :
    IsBrownianGibbs (c ^ 2 * θ) (μ.map (affineTransformLines c α γ)) ↔ IsBrownianGibbs θ μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_affineTransformLines hc α γ⟩
  have h' := h.map_affineTransformLines (inv_pos.2 hc) (-(c⁻¹ * α)) (-(c⁻¹ * γ))
  rw [Measure.map_map (continuous_affineTransformLines _ _ _).measurable
    (continuous_affineTransformLines _ _ _).measurable,
    affineTransformLines_inv_comp_affineTransformLines hc.ne' α γ, Measure.map_id] at h'
  convert h' using 1
  field_simp

end Gibbs

end TauCeti
