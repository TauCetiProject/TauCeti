/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering
import TauCeti.Geometry.RicciFlow.Noncollapsing.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Covering.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Covering
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curvature

/-!
# Parabolic noncollapse under finite Riemannian quotients

A fixed map that is a local isometry at each time pulls back the curvature test for
parabolic noncollapse. A covering with boundaryless source also transports the test in the
other direction by lifting short curves. For quotient descent, the upstairs terminal ball
is contained in the preimage of the downstairs ball, so the noncollapse constant descends
divided by the covering degree, on the same time domain and scales.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 8 and 9.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {h : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {q : M → N}

section Curvature

variable [T2Space M] [T2Space N] [BoundarylessManifold I M]

/-- A fixed Riemannian covering identifies the parabolic curvature tests upstairs and
downstairs. Only the terminal map needs the covering property. -/
theorem parabolicCurvatureBound_covering_iff {t r : ℝ} (x : M)
    (hcover : IsCoveringMap q)
    (hf : ∀ s ∈ Ioc (t - r ^ 2) t, IsLocalRiemannianIsometry I J
      (fun p : WithMetric (g s) ↦ toWithMetric (h s) (q p.ofWithMetric))) :
    ParabolicCurvatureBound g t x r ↔ ParabolicCurvatureBound h t (q x) r := by
  refine ⟨?_, fun hc ↦ hc.of_isLocalRiemannianIsometry hf⟩
  by_cases hr : r = 0
  · simp [parabolicCurvatureBound_iff, hr]
  have ht : t ∈ Ioc (t - r ^ 2) t := mem_parabolicTime_Ioc hr
  have hcover_t := hcover.withMetric (g := g t) (h := h t)
  let : BoundarylessManifold I (WithMetric (g t)) :=
    (WithMetric.diffeomorph (g t) 1).symm.boundarylessManifold one_ne_zero
  simp only [parabolicCurvatureBound_iff]
  intro hcurv s hs y hy
  rw [riemannianEDist_comm] at hy
  obtain ⟨z, hz, hd⟩ := (hf t ht).exists_riemannianEDist_lt_of_riemannianEDist_lt hcover_t hy
  have hz' : q z.ofWithMetric = y := (toWithMetric_injective (h t)) hz
  have hnorm : (h s).riemannCurvatureNorm (q z.ofWithMetric) =
      (g s).riemannCurvatureNorm z.ofWithMetric := by
    simpa only [ofWithMetric_toWithMetric] using
      (hf s hs).riemannCurvatureNorm_withMetric (toWithMetric (g s) z.ofWithMetric)
  rw [riemannianEDist_comm] at hd
  rw [← hz', hnorm]
  exact hcurv s hs z.ofWithMetric (by simpa only [toWithMetric_ofWithMetric] using hd)

end Curvature

variable [T3Space M] [T3Space N] [LindelofSpace M]

/-- Parabolic noncollapse descends along a fixed finite quotient covering that is a local
isometry at every test time. The time domain and test scales are preserved. -/
theorem IsKappaNoncollapsedOn.of_isQuotientCoveringMap {D : Set ℝ} {κ R : ℝ≥0∞}
    (hg : IsKappaNoncollapsedOn g D κ R)
    {G : Type*} [Group G] [Finite G] [MulAction G M]
    (hcov : IsQuotientCoveringMap q G)
    (hf : ∀ s ∈ D, IsLocalRiemannianIsometry I J
      (fun p : WithMetric (g s) ↦ toWithMetric (h s) (q p.ofWithMetric))) :
    letI := LindelofSpace.of_continuous_surjective hcov.continuous hcov.surjective
    IsKappaNoncollapsedOn h D (κ / (Nat.card G : ℝ≥0∞)) R := by
  let := LindelofSpace.of_continuous_surjective hcov.continuous hcov.surjective
  rw [isKappaNoncollapsedOn_iff]
  intro t y r hr hR hD hc
  have ht := hD (mem_parabolicTime_Ioc hr.ne')
  obtain ⟨z, rfl⟩ := hcov.surjective y
  have hcurv := hc.of_isLocalRiemannianIsometry (fun s hs ↦ hf s (hD hs))
  let := (homeomorph (g t)).toEquiv.mulAction G
  have hcov_t := hcov.withMetric (g := g t) (h := h t)
  let : EMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I _
  let : EMetricSpace (WithMetric (h t)) := .ofRiemannianMetric J _
  have hb := hcov_t.riemannianVolume_eball_le_card_mul
    (hf t ht) (toWithMetric (g t) z) (ENNReal.ofReal r)
  have hle := ((isKappaNoncollapsedOn_iff D κ R).mp hg t z r hr hR hD hcurv).trans hb
  have hdim := (hf t ht).finrank_eq (toWithMetric (g t) z)
  rw [← hdim]
  rw [← ENNReal.mul_div_right_comm]
  exact (ENNReal.div_le_iff' (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
    (ENNReal.natCast_ne_top (Nat.card G))).2 hle

end TauCeti.Manifold
