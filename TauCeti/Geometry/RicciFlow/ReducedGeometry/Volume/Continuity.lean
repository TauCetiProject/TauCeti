/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Continuity
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.DensityFamily
import TauCeti.MeasureTheory.Integral.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of reduced volume on a positive compact slab

The change of volume measures transfers the integral to the fixed terminal metric.
The resulting integrand is jointly continuous and can be integrated over the compact manifold.
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T A : ℝ}

/-- For each positive time in the compact slab, the reduced-distance weight is measurable
on the manifold carrying the evolving metric at that time. -/
theorem measurable_reducedVolume_integrand (hg : IsSmoothMetricFamilyOn g (Icc (T - A) T))
    (hS : Icc (T - A) T ⊆ S) (p : M) {τ : ℝ} (hτ : τ ∈ Ioc 0 A) :
    Measurable (fun x : WithMetric (g (T - τ)) ↦
      EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ)) := by
  have hc : Continuous (fun x : WithMetric (g (T - τ)) ↦
      reducedDistance I g S T p x.ofWithMetric τ) :=
    (continuousOn_reducedDistance hg hS p).comp_continuous
      (WithMetric.continuous_ofWithMetric.prodMk continuous_const) (fun _ ↦ ⟨mem_univ _, hτ⟩)
  exact hc.neg.measurable.ereal_exp

/-- Against the terminal metric, the product of the relative volume density and the reduced
distance weight is jointly continuous. -/
private theorem continuous_relativeVolumeDensity_mul_reducedDistance_exp
    (hg : IsSmoothMetricFamilyOn g (Icc (T - A) T)) (hS : Icc (T - A) T ⊆ S) (p : M) :
    Continuous (fun z : Ioc (0 : ℝ) A × WithMetric (g T) ↦
      (g T).relativeVolumeDensity (g (T - z.1.val)) z.2.ofWithMetric *
        Real.exp (-(reducedDistance I g S T p z.2.ofWithMetric z.1.val).toReal)) := by
  let J := Ioc (0 : ℝ) A
  let X := WithMetric (g T)
  let r (τ : J) := g (T - τ.val)
  have hmaps (τ : J) : T - τ.val ∈ Icc (T - A) T :=
    ⟨sub_le_sub_left τ.property.2 T, sub_le_self _ τ.property.1.le⟩
  have hcoeff : Continuous (fun z : J × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      z.2 ((r z.1).inner z.2)) :=
    (isContinuousMetricFamilyOn_iff.mp hg.isContinuousMetricFamilyOn).comp_continuous
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
      (fun z ↦ ⟨hmaps z.1, mem_univ z.2⟩)
  have hJ : Continuous (fun z : J × X ↦ (g T).relativeVolumeDensity (r z.1) z.2.ofWithMetric) :=
    ((g T).continuous_relativeVolumeDensity_family r hcoeff).comp
      (continuous_fst.prodMk (WithMetric.continuous_ofWithMetric.comp continuous_snd))
  let L (z : J × X) := reducedDistance I g S T p z.2.ofWithMetric z.1.val
  have hL : Continuous L :=
    (continuousOn_reducedDistance hg hS p).comp_continuous
      ((WithMetric.continuous_ofWithMetric.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst)) (fun z ↦ ⟨mem_univ _, z.1.property⟩)
  have hreal : Continuous (fun z : J × X ↦ (L z).toReal) :=
    EReal.continuousOn_toReal.comp_continuous hL fun z ↦ by
      dsimp only [L]
      rw [reducedDistance_eq_coe_csInf_div_of_compact hg hS z.1.property]
      simp [EReal.coe_ne_bot, EReal.coe_ne_top]
  exact hJ.mul (Real.continuous_exp.comp hreal.neg)

/-- The normalized reduced volume is continuous on the positive backward-time part of a compact
slab of a smooth metric family on a compact, preconnected boundaryless manifold. -/
theorem continuousOn_reducedVolume (hg : IsSmoothMetricFamilyOn g (Icc (T - A) T))
    (hS : Icc (T - A) T ⊆ S) (p : M) : ContinuousOn (reducedVolume I g S T p) (Ioc 0 A) := by
  let J := Ioc (0 : ℝ) A
  let X := WithMetric (g T)
  let μ : Measure X := riemannianVolume I X
  have hμ : IsFiniteMeasure μ := by dsimp [μ, X]; infer_instance
  let r (τ : J) := g (T - τ.val)
  let L (z : J × X) := reducedDistance I g S T p z.2.ofWithMetric z.1.val
  let F (τ : J) (x : X) := (g T).relativeVolumeDensity (r τ) x.ofWithMetric *
    Real.exp (-(L (τ, x)).toReal)
  have hF : Continuous (Function.uncurry F) :=
    continuous_relativeVolumeDensity_mul_reducedDistance_exp hg hS p
  have hInt := TauCeti.continuous_parametric_integral_of_compactSpace μ hF
  let W (τ : J) := (4 * Real.pi * τ.val) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hW : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro τ
    have hpos : 0 < 4 * Real.pi * τ.val := by have := τ.property.1; positivity
    have hbase : ContinuousAt (fun u : J ↦ 4 * Real.pi * u.val) τ :=
      (continuous_const.mul continuous_subtypeVal).continuousAt
    exact ContinuousAt.comp (f := fun u : J ↦ 4 * Real.pi * u.val)
      (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')) hbase
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (ENNReal.continuous_ofReal.comp (hW.mul hInt)).congr fun τ ↦ ?_
  have hFτ : Continuous (F τ) := hF.comp (continuous_const.prodMk continuous_id)
  have hF₀ (x : X) : 0 ≤ F τ x :=
    mul_nonneg ((g T).relativeVolumeDensity_nonneg (r τ) x.ofWithMetric) (Real.exp_pos _).le
  have hW₀ : 0 ≤ W τ := by
    have := τ.property.1
    dsimp only [W]
    positivity
  -- Evaluate the restricted function at the underlying backward time.
  change ENNReal.ofReal (W τ * ∫ x, F τ x ∂μ) = reducedVolume I g S T p τ.val
  rw [reducedVolume_def, ENNReal.ofReal_mul hW₀,
    (g T).lintegral_riemannianVolume_eq_lintegral_relativeVolumeDensity_mul (r τ)
      (fun x ↦ EReal.exp (-reducedDistance I g S T p x τ.val))]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal (hFτ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (ae_of_all _ hF₀)]
  apply lintegral_congr
  intro x
  dsimp only [F, L]
  rw [reducedDistance_eq_coe_csInf_div_of_compact hg hS τ.property,
    EReal.toReal_coe, ← EReal.coe_neg, EReal.exp_coe,
    ENNReal.ofReal_mul ((g T).relativeVolumeDensity_nonneg (r τ) x.ofWithMetric)]

end TauCeti.Manifold
