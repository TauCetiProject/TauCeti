/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticCone.UnitSlice.Metric
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Intrinsic.Basic
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.Riemannian.SMulGroupoid.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Analysis.InnerProductSpace.Sphere.Chord
import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Euclidean

/-!
# Riemannian and intrinsic chord distances on the unit slice

For a chord preserving spherical atlas, the Riemannian distance of its chart metric equals
the intrinsic chord distance globally (`riemannianEDist_eq_intrinsicEDist_asymptoticConeUnitSlice`).
The local comparison uses `exists_riemannianEDist_eq_of_mem_atlas` to compute the unit-slice
Riemannian distance through a chart in a neighborhood of any point.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Manifold Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold TauCeti Topology

noncomputable section

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  [MetricSpace X] {p : X} {hc : RayComparison p}

local notation "S" => sphere (0 : E) 1
local notation "L" => AsymptoticConeUnitSlice p hc

variable [ChartedSpace (sphere (0 : E) 1) (AsymptoticConeUnitSlice p hc)]
  [HasGroupoid (AsymptoticConeUnitSlice p hc)
    (smulGroupoid (Isom (𝓡 n) (sphere (0 : E) 1)) (sphere (0 : E) 1))]

private theorem exists_unitSlice_riemannianEDist_eq_angle_and_edist_le
    (hchord : ∀ z : L, ∃ C ∈ atlas S L, ∃ W ∈ 𝓝 z, W ⊆ C.source ∧
      ∀ x ∈ W, ∀ y ∈ W, dist (C x) (C y) = dist x y)
    (z : L) :
    letI := ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) S L
    letI : RiemannianBundle (fun x : L ↦ TangentSpace (𝓡 n) x) := ⟨chartRiemannianMetric (𝓡 n) S L⟩
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDist (𝓡 n) a b = ENNReal.ofReal (asymptoticConeUnitAngle a b) ∧
        edist a b ≤ riemannianEDist (𝓡 n) a b := by
  let := ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) S L
  let : RiemannianBundle (fun x : L ↦ TangentSpace (𝓡 n) x) := ⟨chartRiemannianMetric (𝓡 n) S L⟩
  obtain ⟨C, hC, W, hW, hWs, hch⟩ := hchord z
  obtain ⟨V, hV, _, hdist⟩ := exists_riemannianEDist_eq_of_mem_atlas (𝓡 n) hC
    (hWs (mem_of_mem_nhds hW))
  obtain ⟨U, hUV, hU, hz⟩ := _root_.mem_nhds_iff.mp (inter_mem hV hW)
  refine ⟨U ∩ ball z 1, hU.inter isOpen_ball, ⟨hz, mem_ball_self zero_lt_one⟩,
    fun a ha b hb ↦ ?_⟩
  have hchord_ab := hch a (hUV ha.1).2 b (hUV hb.1).2
  rw [hdist a (hUV ha.1).1 b (hUV hb.1).1]
  refine ⟨?_, ?_⟩
  · have hneq : C b ≠ -C a := by
      intro hneg
      have hlt := (dist_triangle_right a b z).trans_lt (by
        have ha' := mem_ball.mp ha.2
        have hb' := mem_ball.mp hb.2
        linarith : dist a z + dist b z < 2)
      have htwo : dist (C a) (C b) = 2 := by
        have hneg' : (C b : E) = -(C a : E) := by
          simp only [hneg, coe_neg_sphere]
        have hnorm := (norm_sub_eq_two_mul_iff_of_mem_sphere (C a).property (C b).property).mpr
          (by simpa only [sub_zero] using hneg')
        simpa only [dist_comm (C a) (C b), Subtype.dist_eq, dist_eq_norm, mul_one] using hnorm
      linarith
    rw [riemannianEDist_sphere_of_ne_neg hneq]
    exact congrArg ENNReal.ofReal (asymptoticConeUnitAngle_eq_angle_iff_dist_eq.mpr hchord_ab).symm
  · rw [edist_dist, ← hchord_ab, ← edist_dist]
    exact edist_le_riemannianEDist_sphere (C a) (C b)

/-- The chart metric on the unit slice has the intrinsic length distance of the original cone
chords when each point belongs to an atlas chart that preserves chords on a neighborhood.
This also covers disconnected slices, with infinite distance between components. -/
theorem riemannianEDist_eq_intrinsicEDist_asymptoticConeUnitSlice
    (hchord : ∀ z : L, ∃ C ∈ atlas S L, ∃ W ∈ 𝓝 z, W ⊆ C.source ∧
      ∀ x ∈ W, ∀ y ∈ W, dist (C x) (C y) = dist x y)
    (x y : L) :
    letI := ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) S L
    letI : RiemannianBundle (fun z : L ↦ TangentSpace (𝓡 n) z) := ⟨chartRiemannianMetric (𝓡 n) S L⟩
    riemannianEDist (𝓡 n) x y = intrinsicEDist x y := by
  let := ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) S L
  have := isManifold_of_hasGroupoid_smulGroupoid (𝓡 n) ∞ (Isom (𝓡 n) S) (X := S) L
  let : RiemannianBundle (fun z : L ↦ TangentSpace (𝓡 n) z) := ⟨chartRiemannianMetric (𝓡 n) S L⟩
  have := isContMDiffRiemannianBundle_chartRiemannianMetric
    (I := (𝓡 n)) (X := S) (M := L) (n := ∞)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := (𝓡 n)) (n := ∞) (F := EuclideanSpace ℝ (Fin n)) (V := fun z : L ↦ TangentSpace (𝓡 n) z)
  have hlocal := exists_unitSlice_riemannianEDist_eq_angle_and_edist_le (n := n) hchord
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 1 fun c hc₁ ↦ ?_
    rw [pow_one]
    refine le_mul_intrinsicEDist_of_locally_le (d := riemannianEDist (𝓡 n))
      (fun _ _ _ ↦ riemannianEDist_triangle)
      (by positivity) (fun z ↦ ?_) x y
    obtain ⟨U, hU, hz, hloc⟩ := hlocal z
    obtain ⟨W, hW, hzW, hangle⟩ := exists_open_ofReal_asymptoticConeUnitAngle_le_mul_edist hc₁ z
    refine ⟨U ∩ W, hU.inter hW, ⟨hz, hzW⟩, fun a ha b hb ↦ ?_⟩
    rw [(hloc a ha.1 b hb.1).1]
    exact hangle a ha.2 b hb.2
  · let chord : PseudoEMetricSpace L := inferInstance
    let smooth : PseudoEMetricSpace L := PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) L
    have hlength : @IsLengthSpace L smooth := by
      let := smooth
      exact TauCeti.Manifold.isLengthSpace (𝓡 n) (M := L)
    have hdist (a b : L) : @edist L smooth.toEDist a b = riemannianEDist (𝓡 n) a b := by
      let : PseudoEMetricSpace L := smooth
      exact IsRiemannianManifold.out (I := (𝓡 n)) a b
    -- The identity goes from the smooth length metric to the chord metric on the same type.
    have hle := intrinsicEDist_le_edist_of_locally_edist_le (sourceMetric := smooth)
      (targetMetric := chord) hlength (f := id) (K := 1) one_ne_zero (fun z ↦ ?_) x y
    · simpa only [id_eq, ENNReal.coe_one, one_mul, hdist x y] using hle
    obtain ⟨U, hU, hz, hloc⟩ := hlocal z
    refine ⟨U, hU, hz, fun a ha b hb ↦ ?_⟩
    simpa only [id_eq, ENNReal.coe_one, one_mul, hdist a b] using (hloc a ha b hb).2

end TauCeti
