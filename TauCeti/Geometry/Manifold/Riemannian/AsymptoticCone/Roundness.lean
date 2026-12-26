/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticCone.UnitSlice.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Intrinsic.Segment
import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Euclidean

/-!
# Chordal roundness from a unit umbilic realization of the cone link

An injective isometric immersion with a smooth unit field sharing its differential gives a
Riemannian isometry of the compact connected unit slice with the round sphere. We use
`riemannianEDist_eq_intrinsicEDist_asymptoticConeUnitSlice` for the metric of a chord preserving
spherical atlas. When the cone is geodesic, the isometry preserves chords and extends radially
to the whole cone.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2, Case 2, p. 2677.
  The unit-umbilic realization supplies the formal route to the roundness conclusion.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Function InnerProductGeometry Manifold Metric Module Set
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {X E : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
  [IsGeodesicSpace (AsymptoticCone p hc)]
  [CompactSpace (AsymptoticConeUnitSlice p hc)] [ConnectedSpace (AsymptoticConeUnitSlice p hc)]

section Link

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [ChartedSpace H (AsymptoticConeUnitSlice p hc)]
  [IsManifold I ∞ (AsymptoticConeUnitSlice p hc)]
  [BoundarylessManifold I (AsymptoticConeUnitSlice p hc)]
  [RiemannianBundle (fun x : AsymptoticConeUnitSlice p hc ↦ TangentSpace I x)]

/-- For a geodesic cone with compact connected, positive-dimensional unit slice, an injective
isometric immersion of the slice with its intrinsic chord distance gives a chordal sphere isometry
of the asymptotic link if a smooth unit field shares the immersion's differential. The isometry
maps each direction to the corresponding value of that field. -/
theorem exists_asymptoticLink_isometryEquiv_sphere_of_unit_umbilic
    (hlength : ∀ x y : AsymptoticConeUnitSlice p hc,
      Manifold.riemannianEDist I x y = intrinsicEDist x y)
    {f N : AsymptoticConeUnitSlice p hc → E} (hN : ContMDiff I 𝓘(ℝ, E) ∞ N)
    (hdim : finrank ℝ F = n) (hn : 0 < n) (hunit : ∀ x, ‖N x‖ = 1)
    (hderiv : ∀ x, mvfderiv I N x = mvfderiv I f x) (hinj : Injective f)
    (hmetric : ∀ x (v w : TangentSpace I x),
      inner ℝ (mvfderiv I f x v) (mvfderiv I f x w) = inner ℝ v w) :
    ∃ e : AsymptoticLink p hc ≃ᵢ sphere (0 : E) 1,
      ∀ x, (e x : E) = N (asymptoticConeUnitIsometry hc x) := by
  obtain ⟨e, he⟩ := hN.exists_riemannianIsometry_sphere hdim hn hunit hderiv hinj hmetric
  have hintr (x y : AsymptoticConeUnitSlice p hc) :
      intrinsicEDist x y = ENNReal.ofReal (asymptoticConeUnitAngle x y) := by
    rcases (asymptoticConeUnitSlice_dist_le_two x y).lt_or_eq with hxy | hxy
    · exact intrinsicEDist_eq_ofReal_asymptoticConeUnitAngle_of_dist_lt_two hxy
    refine le_antisymm ?_ (ofReal_asymptoticConeUnitAngle_le_intrinsicEDist x y)
    rw [asymptoticConeUnitAngle_eq_pi_of_dist_eq_two hxy, ← hlength, ← e.riemannianEDist_eq]
    exact riemannianEDist_sphere_le_pi hn.ne' (e x) (e y)
  have hchord : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    have h := e.riemannianEDist_eq x y
    rw [riemannianEDist_sphere hn.ne', hlength, hintr] at h
    have hangle : angle (e x : E) (e y : E) = asymptoticConeUnitAngle x y := by
      simpa only [ENNReal.toReal_ofReal (angle_nonneg _ _),
        ENNReal.toReal_ofReal (asymptoticConeUnitAngle_nonneg _ _)] using congrArg ENNReal.toReal h
    exact asymptoticConeUnitAngle_eq_angle_iff_dist_eq.mp hangle.symm
  exact ⟨(asymptoticConeUnitIsometry hc).trans
    (IsometryEquiv.mk' e e.symm e.apply_symm_apply hchord), fun x ↦ he _⟩

end Link

local notation "S" => sphere (0 : E) 1
local notation "L" => AsymptoticConeUnitSlice p hc

variable [ChartedSpace (sphere (0 : E) 1) (AsymptoticConeUnitSlice p hc)]
  [HasGroupoid (AsymptoticConeUnitSlice p hc)
    (smulGroupoid (Isom (𝓡 n) (sphere (0 : E) 1)) (sphere (0 : E) 1))]

/-- For a geodesic cone with compact connected, positive-dimensional unit slice, an injective
isometric immersion for the metric of a locally chord preserving spherical atlas yields an
isometry of the whole cone with the ambient Euclidean space if a smooth unit field shares the
immersion's differential. -/
theorem nonempty_asymptoticCone_isometryEquiv_of_unit_umbilic
    (hchord : ∀ z : L, ∃ C ∈ atlas S L, ∃ W ∈ 𝓝 z, W ⊆ C.source ∧
      ∀ x ∈ W, ∀ y ∈ W, dist (C x) (C y) = dist x y)
    (hn : 0 < n) :
    letI := ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) S L
    letI : RiemannianBundle (fun x : L ↦ TangentSpace (𝓡 n) x) := ⟨chartRiemannianMetric (𝓡 n) S L⟩
    ∀ {f N : L → E}, ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ N → (∀ x, ‖N x‖ = 1) →
      (∀ x, mvfderiv (𝓡 n) N x = mvfderiv (𝓡 n) f x) → Injective f →
      (∀ x (v w : TangentSpace (𝓡 n) x),
        inner ℝ (mvfderiv (𝓡 n) f x v) (mvfderiv (𝓡 n) f x w) = inner ℝ v w) →
      Nonempty (AsymptoticCone p hc ≃ᵢ E) := by
  let := ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) S L
  have := isManifold_of_hasGroupoid_smulGroupoid (𝓡 n) ∞ (Isom (𝓡 n) S) (X := S) L
  let : RiemannianBundle (fun x : L ↦ TangentSpace (𝓡 n) x) := ⟨chartRiemannianMetric (𝓡 n) S L⟩
  intro f N hN hunit hderiv hinj hmetric
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by
    rw [(Fact.out : finrank ℝ E = n + 1)]
    exact Nat.succ_pos n)
  obtain ⟨e, _⟩ := exists_asymptoticLink_isometryEquiv_sphere_of_unit_umbilic
    (riemannianEDist_eq_intrinsicEDist_asymptoticConeUnitSlice (n := n) hchord)
    hN (by simp) hn hunit hderiv hinj hmetric
  exact ⟨asymptoticConeEuclideanIsometry hc e⟩

end TauCeti
