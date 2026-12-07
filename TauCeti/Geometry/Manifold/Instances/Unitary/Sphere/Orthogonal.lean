/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# The orthogonal group of an inner product space acting on its unit sphere

For a Hilbert space `V` over `𝕜 = ℝ` or `ℂ`, the unitary elements of `V →L[𝕜] V` are the linear
isometry equivalences of `V` (`Unitary.linearIsometryEquiv`), so they act on the unit sphere of
`V` by restriction (`Unitary.instMulActionUnitSphere`): `g • x = g x`. For a real space this is
the action of the orthogonal group `O(V) = unitary (V →L[ℝ] V)`.

When `V` is a finite-dimensional real inner product space, `O(V)` is a Lie group
(`TauCeti.Geometry.Manifold.Instances.Unitary`) and the unit sphere a smooth manifold
(`Mathlib.Geometry.Manifold.Instances.Sphere`). The action is then jointly smooth
(`Unitary.instContMDiffSMulUnitSphere`): read in the ambient spaces it is the evaluation
`(A, v) ↦ A v`, a continuous bilinear map, restricted to the orthogonal maps and the unit
vectors. This is the coordinate-free counterpart of the smooth action of the unitary matrices on
the unit sphere of `EuclideanSpace 𝕜 ι` (`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`). It
makes the cotangent bundle of the sphere a Hamiltonian `O(V)`-space, for instance `T*S¹` with its
rotations and reflections.

## Main results

* `Unitary.instMulActionUnitSphere`: the unitary operators of a Hilbert space act on its unit
  sphere.
* `Unitary.coe_smul_unitSphere`: the action is evaluation, `↑(g • x) = g x`.
* `Unitary.instContMDiffSMulUnitSphere`: the orthogonal group of a finite-dimensional real inner
  product space acts smoothly on its unit sphere.
* `Unitary.instContMDiffConstSMulUnitSphere`: each orthogonal transformation acts on the unit
  sphere by a smooth map.
-/

public section

open Metric Module
open scoped ContDiff Manifold

namespace Unitary

section MulAction

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- The unitary operators of a Hilbert space `V` act on the unit sphere of `V`, through the linear
isometry equivalences they define. -/
noncomputable instance instMulActionUnitSphere :
    MulAction (unitary (V →L[𝕜] V)) (sphere (0 : V) 1) :=
  MulAction.compHom _ linearIsometryEquiv.toMonoidHom

/-- A unitary operator acts on the unit sphere by evaluation. -/
@[simp]
theorem coe_smul_unitSphere (g : unitary (V →L[𝕜] V)) (x : sphere (0 : V) 1) :
    ((g • x : sphere (0 : V) 1) : V) = (g : V →L[𝕜] V) x :=
  LinearIsometryEquiv.coe_smul_unitSphere (linearIsometryEquiv g) x

end MulAction

section ContMDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The orthogonal group acts smoothly on the unit sphere.** For a finite-dimensional real inner
product space `V` of dimension `m + 1`, the action of `O(V) = unitary (V →L[ℝ] V)` on the unit
sphere of `V` is jointly smooth: read in the ambient spaces, it is the evaluation `(A, v) ↦ A v`
restricted to the orthogonal maps and the unit vectors. -/
instance instContMDiffSMulUnitSphere {m : ℕ} [Fact (finrank ℝ V = m + 1)] {k : ℕ∞ω}
    [ENat.LEInfty k] :
    ContMDiffSMul (model (V →L[ℝ] V)) (𝓡 m) k (unitary (V →L[ℝ] V)) (sphere (0 : V) 1) where
  contMDiff_smul := by
    -- Evaluation `(A, v) ↦ A v` is a continuous bilinear map, hence smooth.
    have hB := (ContinuousLinearMap.apply ℝ V : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V).flip
      |>.isBoundedBilinearMap.contDiff (n := k) |>.contMDiff
    have h : ContMDiff ((model (V →L[ℝ] V)).prod (𝓡 m)) 𝓘(ℝ, V) k
        fun p : unitary (V →L[ℝ] V) × sphere (0 : V) 1 ↦
          ((p.1 • p.2 : sphere (0 : V) 1) : V) :=
      (hB.comp ((((contMDiff_val (R := V →L[ℝ] V)).of_le ENat.LEInfty.out).comp contMDiff_fst)
        |>.prodMk_space ((contMDiff_coe_sphere (n := m)).comp contMDiff_snd))).congr fun p ↦ by
          simp
    exact (h.codRestrict_sphere fun p ↦ (p.1 • p.2).property).congr fun p ↦ rfl

/-- Each orthogonal transformation of a finite-dimensional real inner product space acts smoothly
on its unit sphere. -/
instance instContMDiffConstSMulUnitSphere {m : ℕ} [Fact (finrank ℝ V = m + 1)] {k : ℕ∞ω}
    [ENat.LEInfty k] :
    ContMDiffConstSMul (𝓡 m) k (unitary (V →L[ℝ] V)) (sphere (0 : V) 1) :=
  ContMDiffSMul.contMDiffConstSMul (model (V →L[ℝ] V))

end ContMDiff

end Unitary
