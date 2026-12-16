/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Normed.Group.BallSphere

/-!
# Smooth isometric actions on the unit sphere

A group acting on a real inner product space `V` by isometries fixing `0` acts on the unit sphere
of `V` (`TauCeti.Sphere.instMulActionOfIsIsometricSMul`), continuously when the action on `V` is
continuous (`TauCeti.Sphere.instContinuousSMulOfIsIsometricSMul`). This file adds the smooth
analogue: when `V` has dimension `m + 1` and the action on `V` is jointly smooth, so is the
restricted action on the unit sphere, since it is the restriction to the unit vectors of the action
on `V`.

## Main results

* `TauCeti.Sphere.instContMDiffSMulOfIsIsometricSMul`: a smooth isometric action fixing `0`
  restricts to a smooth action on the unit sphere.
-/

public section

open Metric Module
open scoped ContDiff Manifold

namespace TauCeti.Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A smooth isometric action on `V` restricts to a smooth action on the unit sphere.** For a
real inner product space `V` of dimension `m + 1` and a group acting smoothly on `V` by isometries
fixing `0`, the restricted action on the unit sphere of `V` is jointly smooth. -/
instance instContMDiffSMulOfIsIsometricSMul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] {k : ℕ∞ω} [IsManifold I k G] [SMulZeroClass G V] [IsIsometricSMul G V]
    [ContMDiffSMul I 𝓘(ℝ, V) k G V] {m : ℕ} [Fact (finrank ℝ V = m + 1)] :
    ContMDiffSMul I (𝓡 m) k G (sphere (0 : V) 1) where
  contMDiff_smul := by
    have h : ContMDiff (I.prod (𝓡 m)) 𝓘(ℝ, V) k fun p : G × sphere (0 : V) 1 ↦ p.1 • (p.2 : V) :=
      (ContMDiffSMul.contMDiff_smul (I := I) (I' := 𝓘(ℝ, V)) (n := k) (G := G) (M := V)).comp
        (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd))
    exact (h.congr fun p ↦ (coe_smul_of_isIsometricSMul p.1 p.2).symm).codRestrict_sphere
      fun p ↦ (p.1 • p.2).property

end TauCeti.Sphere
