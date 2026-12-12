/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Comparison
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.Instances.ENNReal

/-!
# Intrinsic Hausdorff measure of a Riemannian manifold

The normalized Hausdorff measure in the dimension of a smooth boundaryless Riemannian
manifold equals its Riemannian volume. In small normal coordinates both the intrinsic distance
and the volume are compared with those on the tangent space with distortion approaching one.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instIsContinuousRiemannianBundleIntrinsicHausdorff :
    IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

omit [I.Boundaryless] [IsRiemannianManifold I M] [LindelofSpace M] in
private theorem normalBall_hausdorff_bounds (p : M) {r : ℝ} {c : ℝ≥0}
    (hn : IsNormalDomain I M p (ball 0 r))
    (hdist : ∀ v ∈ ball (0 : TangentSpace I p) r, ∀ w ∈ ball (0 : TangentSpace I p) r,
      ‖v - w‖ ≤ c * dist (riemannianExp I M p v) (riemannianExp I M p w) ∧
        dist (riemannianExp I M p v) (riemannianExp I M p w) ≤ c * ‖v - w‖)
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
    {s : Set (TangentSpace I p)} (hs : s ⊆ ball 0 r) :
    μHE[Module.finrank ℝ E] (riemannianExp I M p '' s) ≤
      (c : ℝ≥0∞) ^ Module.finrank ℝ E * volume s ∧
    volume s ≤ (c : ℝ≥0∞) ^ Module.finrank ℝ E *
      μHE[Module.finrank ℝ E] (riemannianExp I M p '' s) := by
  let e := riemannianExp I M p
  let g := riemannianLog I M p (ball 0 r)
  have he : LipschitzOnWith c e s :=
    LipschitzOnWith.of_dist_le_mul fun v hv w hw ↦ by
      simpa only [dist_eq_norm] using (hdist v (hs hv) w (hs hw)).2
  have hg : LipschitzOnWith c g (e '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    simpa only [g, e, hn.riemannianLog_riemannianExp (hs hv),
      hn.riemannianLog_riemannianExp (hs hw), dist_eq_norm] using
      (hdist v (hs hv) w (hs hw)).1
  have hleft : LeftInvOn g e s := fun v hv ↦ hn.riemannianLog_riemannianExp (hs hv)
  have ht : (μHE[Module.finrank ℝ E] : Measure (TangentSpace I p)) = volume := by
    rw [← TauCeti.finrank_tangentSpace (I := I) p,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hforward := he.euclideanHausdorffMeasure_image_le (Module.finrank ℝ E)
  have hback := hg.euclideanHausdorffMeasure_image_le (Module.finrank ℝ E)
  rw [ht] at hforward
  rw [hleft.image_image, ht] at hback
  exact ⟨hforward, hback⟩

private theorem exists_open_hausdorff_and_riemannianVolume_bounds (p : M)
    {c : ℝ≥0} (hc : 1 < c) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ s : Set M, MeasurableSet s → s ⊆ U →
      μHE[Module.finrank ℝ E] s ≤ (c : ℝ≥0∞) ^ (Module.finrank ℝ E * 2) *
        riemannianVolume I M s ∧
      riemannianVolume I M s ≤ (c : ℝ≥0∞) ^ (Module.finrank ℝ E * 2) *
        μHE[Module.finrank ℝ E] s := by
  let T := TangentSpace I p
  borelize T
  let e := riemannianExp I M p
  obtain ⟨R₁, hR₁, hn₁, hdist⟩ := exists_isNormalDomain_ball_dist_riemannianExp_bounds
    (I := I) p hc
  obtain ⟨R₂, hR₂, _, hderiv, _⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p (by exact_mod_cast hc)
  let r := min R₁ R₂
  let U : Opens T := ⟨ball 0 r, isOpen_ball⟩
  have h₁ : (U : Set T) ⊆ ball 0 R₁ := ball_subset_ball (min_le_left _ _)
  have h₂ : (U : Set T) ⊆ ball 0 R₂ := ball_subset_ball (min_le_right _ _)
  have hn := hn₁.ball h₁ (lt_min hR₁ hR₂)
  refine ⟨e '' U, hn.isOpen_image, hn.self_mem_image, fun s hs hsU ↦ ?_⟩
  let t : Set T := e ⁻¹' s ∩ U
  have htU : t ⊆ U := inter_subset_right
  have ht : MeasurableSet t :=
    hn.isLocalDiffeomorphOn.contMDiffOn.continuousOn.measurableSet_preimage_inter
      U.isOpen.measurableSet hs
  have hts : e '' t = s := (image_preimage_inter _ _ _).trans (inter_eq_left.2 hsU)
  have hC : 0 < (c : ℝ) := by exact_mod_cast zero_lt_one.trans hc
  have hvol := riemannianVolume_image_bounds_of_norm_mfderiv U
    (hn.isLocalDiffeomorphOn.contMDiffOn.of_le (by simp))
    (TauCeti.finrank_tangentSpace (I := I) p) ht htU (hn.injOn.mono htU) hC.le
    (fun v hv w ↦ by
      rw [norm_tangentSpace_vectorSpace]
      exact (hderiv v (h₂ (htU hv)) (NormedSpace.fromTangentSpace v w)).2)
    (fun v hv w ↦ by
      have hw := (hderiv v (h₂ (htU hv)) (NormedSpace.fromTangentSpace v w)).1
      rw [norm_tangentSpace_vectorSpace]
      exact (inv_mul_le_iff₀ hC).mp hw)
  rw [hts, riemannianVolume_eq_volume, ENNReal.ofReal_coe_nnreal,
    TauCeti.finrank_tangentSpace] at hvol
  have hHaus := normalBall_hausdorff_bounds p hn
    (fun v hv w hw ↦ hdist v (h₁ hv) w (h₁ hw)) htU
  rw [hts] at hHaus
  rw [pow_mul, pow_two]
  exact ⟨hHaus.1.trans (by rw [mul_assoc]; gcongr; exact hvol.2),
    hvol.1.trans (by rw [mul_assoc]; gcongr; exact hHaus.2)⟩

private theorem measure_le_of_forall_one_lt_le_smul {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (d : ℕ)
    (h : ∀ c : ℝ≥0, 1 < c → μ ≤ (c : ℝ≥0∞) ^ d • ν) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s hs ↦ ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul d ?_
  intro c hc
  simpa only [smul_apply, smul_eq_mul, ENNReal.ofReal] using
    (Measure.le_iff.1 (h (Real.toNNReal c) (Real.one_lt_toNNReal.2 hc))) s hs

/-- The normalized Hausdorff measure of a boundaryless Riemannian manifold in its intrinsic
distance agrees with Riemannian volume in the dimension of the manifold. -/
theorem euclideanHausdorffMeasure_eq_riemannianVolume :
    (μHE[Module.finrank ℝ E] : Measure M) = riemannianVolume I M := by
  let μ : Measure M := μHE[Module.finrank ℝ E]
  let ν := riemannianVolume I M
  let d := Module.finrank ℝ E * 2
  have h (c : ℝ≥0) (hc : 1 < c) :
      μ ≤ (c : ℝ≥0∞) ^ d • ν ∧ ν ≤ (c : ℝ≥0∞) ^ d • μ := by
    choose U hU hp hb using fun p : M ↦ exists_open_hausdorff_and_riemannianVolume_bounds
      (I := I) p hc
    exact ⟨Measure.le_smul_of_open_cover fun p ↦
      ⟨U p, hU p, hp p, fun s hs hsub ↦ (hb p s hs hsub).1⟩,
      Measure.le_smul_of_open_cover fun p ↦
        ⟨U p, hU p, hp p, fun s hs hsub ↦ (hb p s hs hsub).2⟩⟩
  exact le_antisymm (measure_le_of_forall_one_lt_le_smul d fun c hc ↦ (h c hc).1)
    (measure_le_of_forall_one_lt_le_smul d fun c hc ↦ (h c hc).2)

end TauCeti.Manifold
