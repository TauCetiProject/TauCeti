/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Riemannian.Isometry.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curvature

/-!
# Transport of parabolic noncollapse by a fixed isometry

The same point correspondence must identify the terminal ball and the curvature on every
slice of the backward cylinder.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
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

section Curvature

variable [T2Space M] [T2Space N]

/-- A fixed point correspondence given by an isometry on each slice of the cylinder
preserves its parabolic curvature test. -/
theorem parabolicCurvatureBound_fixedIsometry_iff (e : M ≃ N)
    {t r : ℝ} (x : M)
    (Φ : ∀ s ∈ Ioc (t - r ^ 2) t,
      RiemannianIsometry I J (WithMetric (g s)) (WithMetric (h s)))
    (he : ∀ s (hs : s ∈ Ioc (t - r ^ 2) t) (y : M),
      Φ s hs (toWithMetric (g s) y) = toWithMetric (h s) (e y)) :
    ParabolicCurvatureBound g t x r ↔ ParabolicCurvatureBound h t (e x) r := by
  by_cases hr : r = 0
  · simp [parabolicCurvatureBound_iff, hr]
  have ht : t ∈ Ioc (t - r ^ 2) t := ⟨sub_lt_self _ (sq_pos_of_ne_zero hr), le_rfl⟩
  have hd (y : M) :
      riemannianEDist J (toWithMetric (h t) (e y)) (toWithMetric (h t) (e x)) =
        riemannianEDist I (toWithMetric (g t) y) (toWithMetric (g t) x) := by
    simpa only [he] using
      (Φ t ht).riemannianEDist_eq (toWithMetric (g t) y) (toWithMetric (g t) x)
  have hn (s) (hs : s ∈ Ioc (t - r ^ 2) t) (y : M) :
      (h s).riemannCurvatureNorm (e y) = (g s).riemannCurvatureNorm y := by
    simpa only [he, riemannCurvatureNorm_toWithMetric] using
      (Φ s hs).isLocalRiemannianIsometry.riemannCurvatureNorm_map (toWithMetric (g s) y)
  simp only [parabolicCurvatureBound_iff]
  constructor
  · intro H s hs y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [hd] at hy
    rw [hn s hs]
    exact H s hs z hy
  · intro H s hs y hy
    rw [← hn s hs]
    exact H s hs (e y) ((hd y).trans_lt hy)

end Curvature

variable [T3Space M] [T3Space N] [LindelofSpace M] [LindelofSpace N]

/-- A fixed point correspondence implemented by slice isometries transports parabolic
noncollapse, preserving the noncollapse constant, scale and time domain. -/
theorem IsKappaNoncollapsedOn.of_fixedIsometry {D : Set ℝ} {κ R : ℝ≥0∞}
    (hh : IsKappaNoncollapsedOn h D κ R)
    (e : M ≃ N) (Φ : ∀ s ∈ D, RiemannianIsometry I J (WithMetric (g s)) (WithMetric (h s)))
    (he : ∀ s (hs : s ∈ D) (y : M),
      Φ s hs (toWithMetric (g s) y) = toWithMetric (h s) (e y)) :
    IsKappaNoncollapsedOn g D κ R := by
  rw [isKappaNoncollapsedOn_iff] at hh ⊢
  intro t x r hr hR hD hc
  have ht : t ∈ Ioc (t - r ^ 2) t := ⟨sub_lt_self _ (sq_pos_of_pos hr), le_rfl⟩
  have hc' := (parabolicCurvatureBound_fixedIsometry_iff e x
    (fun s hs ↦ Φ s (hD hs)) (fun s hs ↦ he s (hD hs))).mp hc
  have hvol := hh t (e x) r hr hR hD hc'
  let _ : Nonempty (WithMetric (g t)) := ⟨toWithMetric (g t) x⟩
  have hdim := (Φ t (hD ht)).toDiffeomorph.toHomeomorph.finrank_eq_of_chartedSpace I J
  let _ : EMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I _
  let _ : EMetricSpace (WithMetric (h t)) := .ofRiemannianMetric J _
  have hb := (Φ t (hD ht)).riemannianVolume_riemannianEDist_lt
    (toWithMetric (g t) x) (ENNReal.ofReal r)
  rw [he] at hb
  simp only [Metric.eball, IsRiemannianManifold.out (I := I),
    IsRiemannianManifold.out (I := J)] at hvol ⊢
  rwa [← hb, hdim]

end TauCeti.Manifold
