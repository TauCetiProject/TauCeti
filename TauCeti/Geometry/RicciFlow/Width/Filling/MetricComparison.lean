/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.MetricComparison

/-!
# Metric comparison for filling widths

A pointwise quadratic comparison of target metrics gives the same multiplicative
comparison for family widths and class widths by the disk filling area comparison. The two metrics
are compared using the same extended distance, so the Lipschitz filling classes
are common to the two area functionals.
-/

public noncomputable section

open Bundle Manifold Module
open scoped ContDiff ENNReal Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace P] {n m : ℕ∞ω}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A quadratic bound between metrics gives the same bound between their family widths. -/
theorem familyFillingWidth_le_of_inner_le
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₁ : ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (h : ∀ x v, g₁.inner x v v ≤ c * g₀.inner x v v) (F : C(P, contractibleLoops M)) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
     familyFillingWidth I F) ≤ ENNReal.ofReal c *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
       familyFillingWidth I F) := by
  simp only [familyFillingWidth_eq_iSup, ENNReal.mul_iSup]
  have hPlane : finrank ℝ Plane = 2 := by simp
  exact iSup_mono fun p ↦ g₀.fillingArea_le_of_inner_le g₁ hc hPlane h _

/-- A quadratic bound between metrics gives the same bound between their class widths. -/
theorem classFillingWidth_le_of_inner_le
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₁ : ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (h : ∀ x v, g₁.inner x v v ≤ c * g₀.inner x v v) (F : C(P, contractibleLoops M)) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
     classFillingWidth I F) ≤ ENNReal.ofReal c *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
       classFillingWidth I F) := by
  have hc₀ := (ENNReal.ofReal_pos.2 hc).ne'
  simp only [classFillingWidth_eq_iInf, ENNReal.mul_iInf_of_ne hc₀ ENNReal.ofReal_ne_top]
  exact iInf_mono fun G ↦ iInf_mono fun _ ↦ g₀.familyFillingWidth_le_of_inner_le g₁ hc h G

/-- Constant rescaling multiplies the family width by the positive metric factor. -/
theorem familyFillingWidth_rescale_const
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (F : C(P, contractibleLoops M)) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩
     familyFillingWidth I F) = ENNReal.ofReal c *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       familyFillingWidth I F) := by
  simp only [familyFillingWidth_eq_iSup, ENNReal.mul_iSup]
  have hPlane : finrank ℝ Plane = 2 := by simp
  exact iSup_congr fun _ ↦ g.fillingArea_rescale_const hc hPlane _

/-- Constant rescaling multiplies the class width by the positive metric factor. -/
theorem classFillingWidth_rescale_const
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (F : C(P, contractibleLoops M)) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩
     classFillingWidth I F) = ENNReal.ofReal c *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       classFillingWidth I F) := by
  have hc₀ := (ENNReal.ofReal_pos.2 hc).ne'
  simp only [classFillingWidth_eq_iInf, ENNReal.mul_iInf_of_ne hc₀ ENNReal.ofReal_ne_top]
  exact iInf_congr fun G ↦ iInf_congr fun _ ↦ g.familyFillingWidth_rescale_const hc G

end Bundle.ContMDiffRiemannianMetric
