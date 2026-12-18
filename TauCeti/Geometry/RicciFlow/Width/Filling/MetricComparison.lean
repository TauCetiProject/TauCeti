/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.MetricComparison
import TauCeti.Topology.Instances.ENNReal

/-!
# Metric comparison for filling widths

A pointwise quadratic comparison of target metrics gives the same multiplicative
comparison for family widths and class widths by the disk filling area comparison. The two metrics
are compared using the same extended distance, so the Lipschitz filling classes
are common to the two area functionals.
For a family of metrics, two-sided comparisons with factors tending to one give continuity
of the family and class filling widths. The class width transfers finiteness under each
upper comparison, which also gives continuity of its real projection.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 18.4.1,
  Claim 18.21.
* [LeanEval filling-width continuity](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/SmoothTime/Continuity/Main.lean),
  in particular `m66_familyWidth_le_of_metric_le`, `m66_freeClassWidth_le_of_metric_le`,
  and `m66Width_continuousAt`.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Manifold Module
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

/-- A positive upper quadratic bound transfers finite class filling width between metrics. -/
theorem classFillingWidth_lt_top_of_inner_le (F : C(P, contractibleLoops M))
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₁ : ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _)) {a : ℝ} (ha : 0 < a)
    (h : ∀ x (v : TangentSpace I x), g₁.inner x v v ≤ a * g₀.inner x v v)
    (hfin :
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
       classFillingWidth I F) < ⊤) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
     classFillingWidth I F) < ⊤ :=
  (g₀.classFillingWidth_le_of_inner_le g₁ ha h F).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace P] {n : ℕ∞ω}

variable
  {g : ℝ → ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)} {S : Set ℝ}
  (F : C(P, contractibleLoops M))

variable {c : ℝ → ℝ → ℝ}

/-- The family filling width is continuous when the metrics have two-sided quadratic
bounds and their distortion factors tend to one. -/
theorem continuousOn_familyFillingWidth_of_inner_le
    (hpos : ∀ s ∈ S, ∀ t ∈ S, 0 < c s t)
    (hc : ∀ s ∈ S, Tendsto (c s) (𝓝[S] s) (𝓝 1))
    (hbound : ∀ s ∈ S, ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ c s t * (g s).inner x v v ∧
        (g s).inner x v v ≤ c s t * (g t).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      familyFillingWidth I F) S :=
  ENNReal.continuousOn_of_le_mul hc fun s hs t ht ↦
    ⟨(g s).familyFillingWidth_le_of_inner_le (g t) (hpos s hs t ht)
        (fun x v ↦ (hbound s hs t ht x v).1) F,
      (g t).familyFillingWidth_le_of_inner_le (g s) (hpos s hs t ht)
        (fun x v ↦ (hbound s hs t ht x v).2) F⟩

/-- The class filling width is continuous under two-sided quadratic metric bounds whose
distortion factors tend to one. -/
theorem continuousOn_classFillingWidth_of_inner_le
    (hpos : ∀ s ∈ S, ∀ t ∈ S, 0 < c s t)
    (hc : ∀ s ∈ S, Tendsto (c s) (𝓝[S] s) (𝓝 1))
    (hbound : ∀ s ∈ S, ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ c s t * (g s).inner x v v ∧
        (g s).inner x v v ≤ c s t * (g t).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      classFillingWidth I F) S :=
  ENNReal.continuousOn_of_le_mul hc fun s hs t ht ↦
    ⟨(g s).classFillingWidth_le_of_inner_le (g t) (hpos s hs t ht)
        (fun x v ↦ (hbound s hs t ht x v).1) F,
      (g t).classFillingWidth_le_of_inner_le (g s) (hpos s hs t ht)
        (fun x v ↦ (hbound s hs t ht x v).2) F⟩

/-- The real class filling width is continuous under the same quadratic metric bounds.
If the extended width is infinite throughout the domain, its real projection is zero. -/
theorem continuousOn_toReal_classFillingWidth_of_inner_le
    (hpos : ∀ s ∈ S, ∀ t ∈ S, 0 < c s t)
    (hc : ∀ s ∈ S, Tendsto (c s) (𝓝[S] s) (𝓝 1))
    (hbound : ∀ s ∈ S, ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ c s t * (g s).inner x v v ∧
        (g s).inner x v v ≤ c s t * (g t).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      (classFillingWidth I F).toReal) S := by
  let W (t : ℝ) : ℝ≥0∞ :=
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    classFillingWidth I F
  by_cases h : ∃ s ∈ S, W s < ⊤
  · obtain ⟨s, hs, hfin⟩ := h
    apply ENNReal.continuousOn_toReal.comp
      (continuousOn_classFillingWidth_of_inner_le F hpos hc hbound)
    intro t ht
    exact (ContMDiffRiemannianMetric.classFillingWidth_lt_top_of_inner_le
      F (g s) (g t) (hpos s hs t ht)
      (fun x v ↦ (hbound s hs t ht x v).1) hfin).ne
  · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) S).congr ?_
    intro t ht
    have htop : W t = ⊤ := top_unique (not_lt.mp fun hfin ↦ h ⟨t, ht, hfin⟩)
    exact (congrArg ENNReal.toReal htop).trans ENNReal.toReal_top

end TauCeti
