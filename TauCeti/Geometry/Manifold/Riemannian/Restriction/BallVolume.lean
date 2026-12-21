/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Volume of balls contained in open Riemannian submanifolds

An intrinsic open ball lying in an open submanifold has the same volume in the
restricted metric and in the ambient metric.
-/

public noncomputable section

open Bundle Manifold MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ∞ω}

/-- An intrinsic ball contained in an open submanifold has the same volume when computed
with the restricted metric. -/
theorem riemannianVolume_riemannianEDist_lt_restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (U : Opens M) (p : U) {r : ℝ≥0∞}
    (hball : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      {q : M | riemannianEDist I (p : M) q < r} ⊆ U) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    let gU := g.restrictOpenTangentSpace U
    letI : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
    riemannianVolume I U {q | riemannianEDist I p q < r} =
      riemannianVolume I M {q | riemannianEDist I (p : M) q < r} := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let gU := g.restrictOpenTangentSpace U
  let : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  let A : Set U := {q | riemannianEDist I p q < r}
  have himage : Subtype.val '' A = {q : M | riemannianEDist I (p : M) q < r} := by
    let ball (b : RiemannianBundle (fun x : U ↦ TangentSpace I x)) : Set U :=
      letI := b
      {q | riemannianEDist I p q < r}
    calc
      _ = Subtype.val '' ball (instRiemannianBundleOpen (I := I) U) :=
        congrArg (fun b ↦ Subtype.val '' ball b)
          (g.riemannianBundle_restrictOpenTangentSpace_eq U).symm
      _ = _ := U.image_val_setOfPred_riemannianEDist_lt p hball
  have hvol : riemannianVolume I U A = riemannianVolume I M (Subtype.val '' A) :=
    (congrArg (fun μ : Measure U ↦ μ A) (g.riemannianVolume_restrictOpenTangentSpace U)).trans
      ((MeasurableEmbedding.subtypeVal U.isOpen.measurableSet).comap_apply _ A)
  exact hvol.trans (congrArg (fun s ↦ riemannianVolume I M s) himage)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Computing the volume on the copy carrying a restricted metric agrees with computing
the original ball volume, provided the ball lies in the open restriction. -/
theorem riemannianVolume_withMetric_riemannianEDist_lt_restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (U : Opens M) (p : U) {r : ℝ≥0∞}
    (hball : ∀ q : M, riemannianEDist I (WithMetric.toWithMetric g (p : M))
      (WithMetric.toWithMetric g q) < r → q ∈ U) :
    riemannianVolume I (WithMetric (g.restrictOpenTangentSpace U))
        {q | riemannianEDist I q (WithMetric.toWithMetric (g.restrictOpenTangentSpace U) p) < r} =
      riemannianVolume I (WithMetric g)
        {q | riemannianEDist I q (WithMetric.toWithMetric g (p : M)) < r} := by
  let gU := g.restrictOpenTangentSpace U
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  have hU : {q : M | riemannianEDist I (p : M) q < r} ⊆ U := by
    intro q hq
    apply hball
    rwa [g.riemannianEDist_toWithMetric_eq]
  have hh : riemannianVolume I U {q | riemannianEDist I q p < r} =
      riemannianVolume I M {q | riemannianEDist I q (p : M) < r} := by
    have h := g.riemannianVolume_riemannianEDist_lt_restrictOpenTangentSpace U p hU
    simpa only [riemannianEDist_comm] using h
  have hΦ := (WithMetric.riemannianIsometry g).riemannianVolume_riemannianEDist_lt
    (WithMetric.toWithMetric g (p : M)) r
  have hΨ := (WithMetric.riemannianIsometry gU).riemannianVolume_riemannianEDist_lt
    (WithMetric.toWithMetric gU p) r
  simp only [WithMetric.coe_riemannianIsometry] at hΦ hΨ
  exact hΨ.symm.trans (hh.trans hΦ)

end Bundle.ContMDiffRiemannianMetric
