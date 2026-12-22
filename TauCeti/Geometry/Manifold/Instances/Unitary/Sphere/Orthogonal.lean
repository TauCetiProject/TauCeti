/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere.IsometricSMul
public import TauCeti.Geometry.Manifold.Instances.Unitary

/-!
# The orthogonal group of an inner product space acts smoothly on its unit sphere

For a Hilbert space `V` over `𝕜 = ℝ` or `ℂ`, the unitary operators act on `V` by isometries
(`Unitary.instIsIsometricSMul`), hence on the unit sphere of `V` by evaluation
(`TauCeti.Sphere.instMulActionOfIsIsometricSMul`). For a real space this is the action of the
orthogonal group `O(V) = unitary (V →L[ℝ] V)`.

When `V` is finite-dimensional, `O(V)` is a Lie group acting smoothly on `V`
(`TauCeti.Geometry.Manifold.Instances.Unitary`), so its action on the unit sphere is jointly smooth
by the general instance for smooth isometric actions
(`TauCeti.Sphere.instContMDiffSMulOfIsIsometricSMul`). This is the coordinate-free counterpart of
the smooth action of the unitary matrices on the unit sphere of `EuclideanSpace 𝕜 ι`
(`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`). It makes the cotangent bundle of the sphere a
Hamiltonian `O(V)`-space, for instance `T*S¹` with its rotations and reflections.

## Main results

* `Unitary.instContMDiffConstSMulUnitSphere`: each orthogonal transformation acts on the unit
  sphere by a smooth map.
-/

public section

open Metric Module
open scoped ContDiff Manifold

namespace Unitary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Each orthogonal transformation of a finite-dimensional real inner product space acts smoothly
on its unit sphere. -/
instance instContMDiffConstSMulUnitSphere {m : ℕ} [Fact (finrank ℝ V = m + 1)] {k : ℕ∞ω}
    [ENat.LEInfty k] :
    ContMDiffConstSMul (𝓡 m) k (unitary (V →L[ℝ] V)) (sphere (0 : V) 1) :=
  ContMDiffSMul.contMDiffConstSMul (model (V →L[ℝ] V))

end Unitary
