/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.RootPlane
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.Algebra.Lie.Unitary.Adjoint

/-!
# The root-plane decomposition of the Lie algebra of the Lie group `U(n)`

The root-plane decomposition of `𝔲(n)` (`TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`) is
stated for the Lie algebra `𝔲(n)` of skew-Hermitian matrices. Bott's computations for compact Lie
groups, such as the Betti numbers of coadjoint orbits in
`TauCeti.Geometry.Symplectic.Coadjoint.Height.Poincare`, need it on the tangent Lie algebra of the
Lie group `U(n) = unitary (Matrix ι ι ℂ)`. This file carries it there along the identification
`TauCeti.unitaryLieAlgebraEquiv` (`TauCeti.IsRootPlaneDecomposition.map`).

The trace form `B(X, Y) = Re tr(X Yᴴ)`, read on the Lie algebra of `U(n)`
(`TauCeti.unitaryGroupTraceForm`), is invariant under the adjoint representation of `U(n)` and
has trivial left radical. The Lie algebra of the diagonal torus becomes
`TauCeti.unitaryGroupTorusLieSubspace`, with points `i diag(θ)`
(`TauCeti.unitaryGroupTorusPoint`), and the roots become
`α_(j k)(i diag(θ)) = θ_j - θ_k` (`TauCeti.unitaryGroupRoot`). The trace form identifies
`i diag(s)` with the covector `⟨diag(s), ·⟩`
(`TauCeti.unitaryGroupTraceForm_symm_unitaryTorusLieMap`).

## Main definitions

* `TauCeti.unitaryGroupTraceForm`: the trace form on the Lie algebra of `U(n)`.
* `TauCeti.unitaryGroupTorusLieSubspace`, `TauCeti.unitaryGroupTorusPoint`: the Lie algebra of the
  diagonal torus and its points `i diag(θ)`.
* `TauCeti.unitaryGroupRoot`, `TauCeti.unitaryGroupRootPlane`, `TauCeti.unitaryGroupRootRotation`:
  the roots, root planes and rotations.

## Main results

* `TauCeti.isInvariantForm_unitaryGroupTraceForm`, `TauCeti.separatingLeft_unitaryGroupTraceForm`:
  the trace form is invariant and has trivial left radical.
* `TauCeti.isRootPlaneDecomposition_unitaryGroupTraceForm`: the root-plane decomposition of the
  Lie algebra of `U(n)`, with planes of dimension two
  (`TauCeti.finrank_unitaryGroupRootPlane`).
-/

public section

noncomputable section

open Manifold Module Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The trace form `Re tr(X Yᴴ)` of `𝔲(n)`, read on the Lie algebra of the Lie group `U(n)`. -/
abbrev unitaryGroupTraceForm :
    LinearMap.BilinForm ℝ
      (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (unitaryLieAlgebra ι).reTraceForm.compl₁₂
    (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap
    (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap

/-- **The trace form on the Lie algebra of `U(n)` is invariant** under the adjoint
representation of `U(n)`. -/
theorem isInvariantForm_unitaryGroupTraceForm :
    Representation.IsInvariantForm
      (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)))
      (unitaryGroupTraceForm ι) :=
  Representation.isInvariantForm_iff_isIsometry.mpr fun U ↦
    BilinForm.isIsometry_iff.mpr fun x y ↦ by
      simp only [unitaryGroupTraceForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, unitaryLieAlgebraEquiv_adjointRepresentation]
      exact (isIsometry_reTraceForm_unitaryAdjointRepresentation U).apply _ _

/-- The trace form on the Lie algebra of `U(n)` has trivial left radical. -/
theorem separatingLeft_unitaryGroupTraceForm : (unitaryGroupTraceForm ι).SeparatingLeft := by
  intro x hx
  by_contra h
  have h' : unitaryLieAlgebraEquiv ι x ≠ 0 := by simpa using h
  exact ((unitaryLieAlgebra ι).posDef_reTraceForm _ h').ne' (by simpa using hx x)

/-- **The trace form identifies `i diag(s)` with the covector `⟨diag(s), ·⟩`**, read on the Lie
algebra of `U(n)`. -/
theorem unitaryGroupTraceForm_symm_unitaryTorusLieMap (s : ι → ℝ) :
    unitaryGroupTraceForm ι ((unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι s)) =
      unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap := by
  ext ξ
  simp [unitaryGroupTraceForm, reTraceForm_unitaryTorusLieMap]

variable (ι) in
/-- The Lie algebra `{i diag(θ)}` of the diagonal torus, read on the Lie algebra of `U(n)`. -/
abbrev unitaryGroupTorusLieSubspace :
    Submodule ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (unitaryTorusLieSubspace ι).map (unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.toLinearMap

/-- The point `i diag(θ)` of the Lie algebra of the diagonal torus of `U(n)`. -/
def unitaryGroupTorusPoint (θ : ι → ℝ) : unitaryGroupTorusLieSubspace ι :=
  ⟨(unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι θ),
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ θ)⟩

@[simp]
theorem coe_unitaryGroupTorusPoint (θ : ι → ℝ) :
    (unitaryGroupTorusPoint θ :
        GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) =
      (unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι θ) :=
  (rfl)

theorem unitaryGroupTorusPoint_injective :
    Function.Injective (unitaryGroupTorusPoint (ι := ι)) := fun _ _ h ↦
  unitaryTorusLieMap_injective ((unitaryLieAlgebraEquiv ι).symm.injective (congrArg Subtype.val h))

/-- The **root** `α_(j k)` on the Lie algebra of the diagonal torus of `U(n)`,
`α_(j k)(i diag(θ)) = θ_j - θ_k` (`TauCeti.unitaryGroupRoot_unitaryGroupTorusPoint`). -/
def unitaryGroupRoot (j k : ι) : Dual ℝ (unitaryGroupTorusLieSubspace ι) :=
  unitaryRoot j k ∘ₗ ((unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.submoduleMap
    (unitaryTorusLieSubspace ι)).symm.toLinearMap

@[simp]
theorem unitaryGroupRoot_unitaryGroupTorusPoint (j k : ι) (θ : ι → ℝ) :
    unitaryGroupRoot j k (unitaryGroupTorusPoint θ) = θ j - θ k := by
  have : ((unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.submoduleMap
      (unitaryTorusLieSubspace ι)).symm (unitaryGroupTorusPoint θ) =
      ⟨unitaryTorusLieMap ι θ, LinearMap.mem_range_self _ θ⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp)
  rw [unitaryGroupRoot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, unitaryRoot_mk]

/-- The **root plane** of `(j, k)`, the root vectors `z E_(j k) - conj z E_(k j)`, read on the Lie
algebra of `U(n)`. -/
def unitaryGroupRootPlane (j k : ι) :
    Submodule ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (LinearMap.range (unitaryRootVector j k)).map
    (unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.toLinearMap

/-- The **rotation** `z ↦ i z` of the root plane of `(j, k)`, read on the Lie algebra of `U(n)`. -/
def unitaryGroupRootRotation (j k : ι) : Module.End ℝ (unitaryGroupRootPlane j k) :=
  ((unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.submoduleMap
    (LinearMap.range (unitaryRootVector j k))).conj (unitaryRootRotation j k)

/-- The root plane of a pair `j ≠ k` is two-dimensional. -/
theorem finrank_unitaryGroupRootPlane {j k : ι} (hjk : j ≠ k) :
    finrank ℝ (unitaryGroupRootPlane j k) = 2 := by
  rw [unitaryGroupRootPlane, LinearEquiv.finrank_map_eq]
  exact finrank_range_unitaryRootVector hjk

/-- **The root-plane decomposition of the Lie algebra of `U(n)`.** For the trace form
`Re tr(X Yᴴ)` and a linear order of the indices, the Lie algebra of the diagonal torus and the
root planes of the pairs `j < k`, with roots `α_(j k)(i diag(θ)) = θ_j - θ_k` and rotations
`z ↦ i z`, form a root-plane decomposition of the Lie algebra of the Lie group `U(n)`. -/
theorem isRootPlaneDecomposition_unitaryGroupTraceForm [LinearOrder ι] :
    IsRootPlaneDecomposition (unitaryGroupTraceForm ι) (unitaryGroupTorusLieSubspace ι)
      (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryGroupRoot p.val.1 p.val.2)
      (fun p ↦ unitaryGroupRootPlane p.val.1 p.val.2)
      (fun p ↦ unitaryGroupRootRotation p.val.1 p.val.2) :=
  isRootPlaneDecomposition_unitaryLieAlgebra.map (unitaryLieAlgebraEquiv ι).symm
    fun x y ↦ by simp [unitaryGroupTraceForm]

end TauCeti
