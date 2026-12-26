/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Group.BallSphere

/-!
# The unitary group acts transitively on the unit sphere

On a Hilbert space `E` over `ℝ` or `ℂ`, unitary operators act by isometries
(`Unitary.instIsIsometricSMul`), so `unitary (E →L[𝕜] E)` acts on the unit sphere of `E` by
evaluation (`TauCeti.Sphere.instMulActionOfIsIsometricSMul`), jointly continuously
(`TauCeti.Sphere.instContinuousSMulOfIsIsometricSMul`). This file shows that this action is
transitive, by transporting the transitivity of the linear isometry group
(`LinearIsometryEquiv.isPretransitive_unitSphere`) along Mathlib's identification
`Unitary.linearIsometryEquiv` of unitary operators with linear isometry equivalences.

The point of this model of the orthogonal or unitary group is its topology: `unitary (E →L[𝕜] E)`
is a topological group, compact when `E` is finite-dimensional, so it carries normalized Haar
measure. A transitive, jointly continuous action on the sphere is what averaging over Haar-random
rotations of the sphere needs.

Over `ℝ`, and unless `E` has dimension one, the special orthogonal group
`TauCeti.specialOrthogonalGroup E` already acts transitively on every sphere centred at zero,
since linear isometries of determinant `1` carry any vector to any other of the same norm
(`TauCeti.exists_det_eq_one_apply_eq`). In dimension one `SO(1)` is trivial and does not map `1`
to `-1`.

## Main results

* `Unitary.linearIsometryEquiv_smul_unitSphere`: on the sphere, a unitary operator and the
  corresponding linear isometry equivalence act in the same way.
* `Unitary.coe_symm_linearIsometryEquiv_smul_sphere`: on any sphere centred at zero, the unitary
  operator corresponding to a linear isometry equivalence `e` acts as `e`.
* `Unitary.isPretransitive_unitSphere`: the action is transitive.
* `TauCeti.isPretransitive_unitaryGroup_unitSphere`: the group of unitary matrices acts transitively
  on the unit sphere of `EuclideanSpace 𝕜 ι`.
* `TauCeti.isPretransitive_specialOrthogonalGroup_sphere`: over `ℝ` and away from dimension one,
  the special orthogonal group acts transitively on every sphere centred at zero.
-/

public section

open Metric

namespace Unitary

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- On the unit sphere, a unitary operator acts as the linear isometry equivalence
`Unitary.linearIsometryEquiv U` it corresponds to. -/
theorem linearIsometryEquiv_smul_unitSphere (U : unitary (E →L[𝕜] E)) (x : sphere (0 : E) 1) :
    linearIsometryEquiv U • x = U • x :=
  Subtype.ext <| by
    rw [TauCeti.Sphere.coe_smul_of_isIsometricSMul, LinearIsometryEquiv.coe_smul_unitSphere]
    exact congr($(coe_linearIsometryEquiv_apply U) (x : E))

variable {r : ℝ} in
/-- On a sphere centred at zero, the unitary operator corresponding to a linear isometry
equivalence `e` acts as `e`. -/
theorem coe_symm_linearIsometryEquiv_smul_sphere (e : E ≃ₗᵢ[𝕜] E) (x : sphere (0 : E) r) :
    ((linearIsometryEquiv.symm e • x : sphere (0 : E) r) : E) = e x := by
  rw [TauCeti.Sphere.coe_smul_of_isIsometricSMul, Submonoid.smul_def, ContinuousLinearMap.smul_def,
    coe_symm_linearIsometryEquiv_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The unitary group of `E →L[𝕜] E` acts transitively on the unit sphere of `E`. -/
instance isPretransitive_unitSphere :
    MulAction.IsPretransitive (unitary (E →L[𝕜] E)) (sphere (0 : E) 1) where
  exists_smul_eq x y := by
    obtain ⟨e, rfl⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[𝕜] E) x y
    refine ⟨linearIsometryEquiv.symm e, ?_⟩
    rw [← linearIsometryEquiv_smul_unitSphere, MulEquiv.apply_symm_apply]

end Unitary

namespace TauCeti

/-- The group of unitary matrices acts transitively on the unit sphere of `EuclideanSpace 𝕜 ι`. -/
instance isPretransitive_unitaryGroup_unitSphere {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] :
    MulAction.IsPretransitive (Matrix.unitaryGroup ι 𝕜) (sphere (0 : EuclideanSpace 𝕜 ι) 1) where
  exists_smul_eq x y := by
    obtain ⟨e, rfl⟩ :=
      MulAction.exists_smul_eq (EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) x y
    exact ⟨Matrix.UnitaryGroup.ofLinearIsometryEquiv e,
      Matrix.UnitaryGroup.ofLinearIsometryEquiv_smul_unitSphere e x⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **The special orthogonal group acts transitively on spheres.** Unless `V` has dimension one,
the special orthogonal group of `V` acts transitively on every sphere of `V` centred at zero. -/
instance isPretransitive_specialOrthogonalGroup_sphere [Fact (Module.finrank ℝ V ≠ 1)] (r : ℝ) :
    MulAction.IsPretransitive (specialOrthogonalGroup V) (sphere (0 : V) r) where
  exists_smul_eq x y := by
    obtain ⟨e, he, hex⟩ := exists_det_eq_one_apply_eq (Fact.out : Module.finrank ℝ V ≠ 1)
      ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm)
    refine ⟨⟨Unitary.linearIsometryEquiv.symm e, by
      rw [mem_specialOrthogonalGroup_iff, Unitary.det_coe_symm_linearIsometryEquiv, he]⟩,
      Subtype.ext ?_⟩
    rw [Subgroup.mk_smul, Unitary.coe_symm_linearIsometryEquiv_smul_sphere, hex]

end TauCeti
