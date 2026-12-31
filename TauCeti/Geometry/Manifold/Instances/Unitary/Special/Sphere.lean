/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# `SU(2)` is diffeomorphic to the three-sphere

The homeomorphism `Matrix.specialUnitaryGroup.homeomorphSphere : SU(2) ≃ₜ S³`, which sends the
matrix of a unit quaternion to its coordinates in `ℝ⁴`, and its inverse are smooth, for the native
smooth structure of `SU(2)` and that of the unit sphere of `ℝ⁴`. As for the smooth structure of
`SU(2)`, matrices carry the `ℓ²` operator norm.

## Main results

* `Matrix.specialUnitaryGroup.contMDiff_homeomorphSphere`: the map `SU(2) → S³` is smooth.
* `Matrix.specialUnitaryGroup.contMDiff_homeomorphSphere_symm`: the map `S³ → SU(2)` is smooth.

## References

* A. Kirillov Jr., *An Introduction to Lie Groups and Lie Algebras*, Cambridge Studies in
  Advanced Mathematics 113 (2008), Example 2.5(5).
-/

public section

open Manifold Metric Quaternion
open scoped ContDiff Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The identification of `SU(2)` with the unit sphere `S³` of `ℝ⁴` is smooth. -/
theorem contMDiff_homeomorphSphere : ContMDiff (model (Fin 2) ℂ) (𝓡 3) ∞ homeomorphSphere := by
  -- Each coordinate is the real or imaginary part of a matrix entry, a real-linear map.
  have hentry (i j : Fin 2) : ContDiff ℝ ∞ fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  have h : ContDiff ℝ ∞ fun A : Matrix (Fin 2) (Fin 2) ℂ ↦
      !₂[(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im] := by
    refine contDiff_euclidean.2 fun i ↦ ?_
    fin_cases i
    exacts [Complex.reCLM.contDiff.comp (hentry 0 0), Complex.imCLM.contDiff.comp (hentry 0 0),
      Complex.reCLM.contDiff.comp (hentry 0 1), Complex.imCLM.contDiff.comp (hentry 0 1)]
  have hcoe : ContMDiff (model (Fin 2) ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun g ↦
      (homeomorphSphere g : EuclideanSpace ℝ (Fin 4)) :=
    (h.contMDiff.comp contMDiff_val).congr coe_homeomorphSphere_apply
  exact hcoe.codRestrict_sphere fun g ↦ (homeomorphSphere g).property

/-- The inverse identification of the unit sphere `S³` of `ℝ⁴` with `SU(2)` is smooth. -/
theorem contMDiff_homeomorphSphere_symm :
    ContMDiff (𝓡 3) (model (Fin 2) ℂ) ∞ homeomorphSphere.symm := by
  rw [contMDiff_iff]
  -- In the matrices the map is the restriction to the sphere of a real-linear map.
  exact (toComplexMatrix.toLinearMap.toContinuousLinearMap.contMDiff.comp
    (linearIsometryEquivTuple.symm.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 3)))).congr coe_homeomorphSphere_symm_apply

end Matrix.specialUnitaryGroup
