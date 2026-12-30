/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# Comparison of the `L²` norms of forms for two Riemannian metrics

Let `g` and `g'` be two Riemannian metrics on a compact manifold `M`, possibly with boundary and
corners. The `L²` norms that they define on smooth `k`-forms are equivalent: there is `C > 0` with
`‖α‖_{g'} ≤ C ‖α‖_g` for every smooth `k`-form `α`
(`TauCeti.exists_norm_toL2Form_le_mul_norm_toL2Form`), and the reverse inequality follows by
exchanging the metrics.

Two facts are combined. The Gram metrics that `g` and `g'` induce on the bundle of `k`-forms are
continuous, so by compactness the pointwise norms are uniformly equivalent. The volume of `g'` is
`J` times the volume of `g`, with `J` the relative volume density, and `J` is bounded
(`Bundle.ContMDiffRiemannianMetric.exists_riemannianVolume_le_smul_riemannianVolume`).

The space `L²Ωᵏ(M)` depends on the metric through its fibre inner products and its measure, while
the space of smooth forms does not; the comparison is therefore stated on smooth forms. It lets
spectral estimates for one metric be transferred to another.

## Main results

* `Bundle.ContMDiffRiemannianMetric.exists_riemannianVolume_le_smul_riemannianVolume`: on a compact
  manifold the volume of one metric is at most a multiple of the volume of another.
* `TauCeti.exists_norm_toL2Form_le_mul_norm_toL2Form`: on a compact manifold the `L²` norm of smooth
  forms for one metric is at most a multiple of the `L²` norm for another.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped Manifold ContDiff ENNReal NNReal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {n n' : ℕ∞ω}

/-- **Comparison of the volumes of two metrics.** On a compact manifold the Riemannian volume of a
metric `g'` is at most a constant multiple of that of a metric `g`. -/
theorem Bundle.ContMDiffRiemannianMetric.exists_riemannianVolume_le_smul_riemannianVolume
    [IsManifold I 1 M] (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) :
    ∃ C : ℝ≥0, 0 < C ∧
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
       riemannianVolume I M) ≤
      C • (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       riemannianVolume I M) := by
  obtain ⟨A, hA, hle⟩ := g'.toContinuousRiemannianMetric.exists_inner_le_mul_inner
    g.toContinuousRiemannianMetric (isCompact_univ (X := M))
  have hJ (x : M) : relativeVolumeDensity g g' x ≤ √A ^ Module.finrank ℝ E :=
    g.relativeVolumeDensity_le_pow_of_inner_le g' (Real.sqrt_nonneg A) fun v ↦ by
      rw [Real.sq_sqrt hA.le]
      exact hle x (Set.mem_univ x) v
  refine ⟨(√A ^ Module.finrank ℝ E).toNNReal, by positivity, ?_⟩
  rw [g.riemannianVolume_eq_withDensity_relativeVolumeDensity g']
  refine (withDensity_mono (Filter.Eventually.of_forall fun x ↦
    ENNReal.ofReal_le_ofReal (hJ x))).trans (le_of_eq ?_)
  rw [withDensity_const]
  rfl

namespace TauCeti

open compactlySupportedForms

/-- Let `G'` be a continuous fibre metric on the bundle of `k`-forms and `ν` a measure, bounded by
multiples of the Gram metric and of the Riemannian volume of the installed metric. Then the `L²`
norm of a smooth form for `G'` and `ν` is bounded by a multiple of its `L²` norm for the installed
metric. -/
private theorem toReal_eLpNorm_le_mul_norm_toL2Form [IsManifold I ∞ M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ}
    (G' : ContinuousRiemannianMetric (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) {ν : Measure M} {D : ℝ≥0} {A : ℝ}
    (hν : ν ≤ D • riemannianVolume I M) (hA : 0 ≤ A)
    (hG' : ∀ (x : M) (v : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
      G'.inner x v v ≤ A * (formMetric I M k).inner x v v) (α : SmoothForm I M ℝ k) :
    (eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric G' x (α.val x)‖) 2 ν).toReal ≤
      √D * √A * ‖toL2Form I M k (ofCompactSpace I M k α)‖ := by
  have hcont (G : ContinuousRiemannianMetric (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :
      Continuous fun x ↦ ‖WithFiberMetric.toWithFiberMetric G x (α.val x)‖ :=
    Continuous.norm_bundle ((WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_iff G).2
      α.isSmoothForm.contMDiff.continuous)
  have hnorm (x : M) : ‖‖WithFiberMetric.toWithFiberMetric G' x (α.val x)‖‖ ≤
      √A * ‖‖WithFiberMetric.toWithFiberMetric (formMetric I M k) x (α.val x)‖‖ := by
    rw [norm_norm, norm_norm, @norm_eq_sqrt_real_inner (WithFiberMetric G' x),
      @norm_eq_sqrt_real_inner (WithFiberMetric (formMetric I M k) x),
      WithFiberMetric.inner_toWithFiberMetric, WithFiberMetric.inner_toWithFiberMetric,
      ← Real.sqrt_mul hA]
    exact Real.sqrt_le_sqrt (hG' x _)
  have h : eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric G' x (α.val x)‖) 2 ν ≤
      ENNReal.ofReal √D * (ENNReal.ofReal √A *
        eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric (formMetric I M k) x (α.val x)‖) 2
          (riemannianVolume I M)) := by
    refine (eLpNorm_mono_measure _ hν).trans ?_
    refine (eLpNorm_smul_measure_of_ne_top (p := 2) (by simp) _ (D : ℝ≥0∞)
      (hcont G').aestronglyMeasurable).le.trans ?_
    rw [smul_eq_mul]
    refine mul_le_mul' (le_of_eq ?_) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hcont G').aestronglyMeasurable (Filter.Eventually.of_forall hnorm) 2)
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg D.coe_nonneg (by norm_num),
      ENNReal.ofReal_coe_nnreal]
    norm_num
  have hfin := eLpNorm_toWithFiberMetric_ne_top (ofCompactSpace I M k α)
  rw [norm_toL2Form]
  simp only [coe_ofCompactSpace] at hfin ⊢
  refine (ENNReal.toReal_mono (by finiteness) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_assoc]

/-- **Comparison of the `L²` norms of two metrics.** On a compact manifold the `L²` norm of smooth
`k`-forms for a Riemannian metric `g'` is at most a constant multiple of that for a Riemannian
metric `g`. -/
theorem exists_norm_toL2Form_le_mul_norm_toL2Form [IsManifold I ∞ M] [SecondCountableTopology M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (k : ℕ) :
    ∃ C > 0, ∀ α : SmoothForm I M ℝ k,
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
       ‖toL2Form I M k (ofCompactSpace I M k α)‖) ≤
      C * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       ‖toL2Form I M k (ofCompactSpace I M k α)‖) := by
  obtain ⟨D, hD, hvol⟩ := g.exists_riemannianVolume_le_smul_riemannianVolume g'
  -- The Gram metrics that the two metrics induce on the bundle of `k`-forms.
  let G : ContinuousRiemannianMetric (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    formMetric I M k
  let G' : ContinuousRiemannianMetric (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
    formMetric I M k
  obtain ⟨A, hA, hle⟩ := G'.exists_inner_le_mul_inner G (isCompact_univ (X := M))
  refine ⟨√D * √A, by positivity, fun α ↦ ?_⟩
  have hnorm := @norm_toL2Form _ _ _ _ _ _ _ _ _ _ ⟨g'.toRiemannianMetric⟩ _ _
    (instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric) _ _ _
    (ofCompactSpace I M k α)
  simp only [coe_ofCompactSpace] at hnorm
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact hnorm.le.trans (toReal_eLpNorm_le_mul_norm_toL2Form G' hvol hA.le
    (fun x v ↦ hle x (Set.mem_univ x) v) α)

end TauCeti
