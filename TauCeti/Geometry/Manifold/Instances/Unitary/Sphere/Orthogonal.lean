/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Normed.Group.BallSphere
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Instances.Unitary

/-!
# The orthogonal group of an inner product space acts smoothly on its unit sphere

For a Hilbert space `V` over `𝕜 = ℝ` or `ℂ`, the unitary operators act on `V` by isometries
(`Unitary.instIsIsometricSMul`), hence on the unit sphere of `V` by evaluation
(`TauCeti.Sphere.instMulActionOfIsIsometricSMul`). For a real space this is the action of the
orthogonal group `O(V) = unitary (V →L[ℝ] V)`.

More generally, a group acting on a real inner product space `V` of dimension `m + 1` by isometries
fixing `0` acts on the unit sphere of `V`, and this action is jointly smooth whenever the action on
`V` is (`TauCeti.Sphere.instContMDiffSMulOfIsIsometricSMul`): it is the restriction to the unit
vectors of the action on `V`. When `V` is finite-dimensional, `O(V)` is a Lie group acting smoothly
on `V` (`TauCeti.Geometry.Manifold.Instances.Unitary`), so its action on the unit sphere is smooth.
This is the coordinate-free counterpart of the smooth action of the unitary matrices on the unit
sphere of `EuclideanSpace 𝕜 ι` (`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`). It makes the
cotangent bundle of the sphere a Hamiltonian `O(V)`-space, for instance `T*S¹` with its rotations
and reflections.

## Main results

* `TauCeti.Sphere.instContMDiffSMulOfIsIsometricSMul`: a smooth isometric action fixing `0`
  restricts to a smooth action on the unit sphere; in particular the orthogonal group of a
  finite-dimensional real inner product space acts smoothly on its unit sphere.
* `Unitary.instContMDiffConstSMulUnitSphere`: each orthogonal transformation acts on the unit
  sphere by a smooth map.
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

namespace Unitary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Each orthogonal transformation of a finite-dimensional real inner product space acts smoothly
on its unit sphere. -/
instance instContMDiffConstSMulUnitSphere {m : ℕ} [Fact (finrank ℝ V = m + 1)] {k : ℕ∞ω}
    [ENat.LEInfty k] :
    ContMDiffConstSMul (𝓡 m) k (unitary (V →L[ℝ] V)) (sphere (0 : V) 1) :=
  ContMDiffSMul.contMDiffConstSMul (model (V →L[ℝ] V))

end Unitary
