/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Stabilizer
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Subgroup.Torus.Stabilizer
import TauCeti.LinearAlgebra.Matrix.Diagonal.Basic

/-!
# Checks: the centralizer of `diag(i, i, 0)` in `U(3)`

In the compact connected Lie group `U(3)`, the element `X = diag(i, i, 0)` of the Lie algebra lies
in the closed Weyl chamber of the diagonal torus for the ordering `x₁ ≥ x₂ ≥ x₃` of the weights
`(1, 1, 0)`. Under the invariant form `⟨Y, Z⟩ = -Re tr(Y Z)` it is the covector
`ν = ⟨diag(1, 1, 0), ·⟩` (`TauCeti.Examples.UnitaryThree.covector`), and its coadjoint stabilizer
(`TauCeti.Examples.UnitaryThree.centralizer`) is the centralizer of `X`: a unitary matrix fixes
`ν` exactly when it commutes with `diag(i, i, 0)`
(`TauCeti.Examples.UnitaryThree.mem_centralizer_iff_commute`). This file checks the description of
this centralizer predicted by the root data.

* **It is `U(2) × U(1)`**, embedded block diagonally as `(A, c) ↦ diag(A, c)`
  (`TauCeti.Examples.UnitaryThree.centralizerContinuousMulEquiv`), an isomorphism of topological
  groups.
* **It is connected** (`TauCeti.Examples.UnitaryThree.isConnected_centralizer`), as is every
  coadjoint stabilizer of a compact connected Lie group.
* **It has dimension `4 + 1 = 5`**
  (`TauCeti.Examples.UnitaryThree.finrank_lieSubalgebraOfSubgroup_centralizer`). This is
  `dim 𝔱 = 3` plus the two-dimensional root plane of the root `x₁ - x₂`: among the positive roots
  `x_j - x_k`, `j < k`, it is the only one vanishing at `X`, so its root plane is the only one
  contained in the stabilizer of `ν` in `𝔲(3)`
  (`TauCeti.Examples.UnitaryThree.unitaryRootVector_mem_lieAnnihilator_iff`).
-/

public section

noncomputable section

open Manifold Module Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.UnitaryThree

/-- The weights `(1, 1, 0)` of the diagonal matrix `diag(1, 1, 0)`, so that
`X = i diag(1, 1, 0) = diag(i, i, 0)`. -/
def weight : Fin 3 → ℝ := ![1, 1, 0]

/-- The weights take the value `1` on the first two coordinates and `0` on the last, read through
`Fin 2 ⊕ Fin 1 ≃ Fin 3`. -/
theorem weight_finSumFinEquiv (x : Fin 2 ⊕ Fin 1) :
    weight (finSumFinEquiv x) = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) x := by
  rcases x with i | i <;> fin_cases i <;> rfl

/-- The covector `ν = ⟨diag(1, 1, 0), ·⟩ = ⟨diag(i, i, 0), ·⟩` on the Lie algebra of `U(3)`. -/
abbrev covector : Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
    (unitary (Matrix (Fin 3) (Fin 3) ℂ))) :=
  unitaryTorusDualInclusion (Fin 3) weight ∘ₗ
    (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap

/-- The coadjoint stabilizer of `ν = ⟨diag(i, i, 0), ·⟩` in `U(3)`. -/
abbrev centralizer : Subgroup (unitary (Matrix (Fin 3) (Fin 3) ℂ)) :=
  (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
    (unitary (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer covector

/-- **The stabilizer of `ν` is the centralizer of `X = diag(i, i, 0)`**: a unitary matrix fixes
`ν` exactly when it commutes with `X`. -/
theorem mem_centralizer_iff_commute {U : unitary (Matrix (Fin 3) (Fin 3) ℂ)} :
    U ∈ centralizer ↔
      Commute (U : Matrix (Fin 3) (Fin 3) ℂ) (diagonal ![Complex.I, Complex.I, 0]) := by
  rw [mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff, Commute.symm_iff,
    commute_diagonal_iff]
  -- Both diagonals separate exactly the same pairs of coordinates.
  refine forall_congr' fun j ↦ forall_congr' fun k ↦ imp_congr_left ?_
  fin_cases j <;> fin_cases k <;> simp [weight, Complex.I_ne_zero.symm]

/-- **The centralizer of `diag(i, i, 0)` in `U(3)` is `U(2) × U(1)`**, as a topological group,
through the block-diagonal embedding `(A, c) ↦ diag(A, c)`. -/
def centralizerContinuousMulEquiv :
    centralizer ≃ₜ* unitary (Matrix (Fin 2) (Fin 2) ℂ) × unitary (Matrix (Fin 1) (Fin 1) ℂ) :=
  (unitaryBlockStabilizerContinuousMulEquiv finSumFinEquiv one_ne_zero
    weight_finSumFinEquiv).symm

/-- The inverse of `centralizerContinuousMulEquiv` is the block-diagonal embedding
`(A, c) ↦ diag(A, c)`. -/
@[simp]
theorem coe_centralizerContinuousMulEquiv_symm_apply
    (p : unitary (Matrix (Fin 2) (Fin 2) ℂ) × unitary (Matrix (Fin 1) (Fin 1) ℂ)) :
    ((centralizerContinuousMulEquiv.symm p : unitary (Matrix (Fin 3) (Fin 3) ℂ)) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (p.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (p.2 : Matrix (Fin 1) (Fin 1) ℂ)) :=
  coe_unitaryBlockStabilizerContinuousMulEquiv_apply _ _ _ p

/-- The `U(2)` component of `centralizerContinuousMulEquiv` is the upper left `2 × 2` block. -/
@[simp]
theorem coe_fst_centralizerContinuousMulEquiv_apply (U : centralizer) :
    ((centralizerContinuousMulEquiv U).1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (reindex (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm
        (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm
        ((U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) : Matrix (Fin 3) (Fin 3) ℂ)).toBlocks₁₁ :=
  coe_fst_unitaryBlockStabilizerContinuousMulEquiv_symm_apply _ _ _ U

/-- The `U(1)` component of `centralizerContinuousMulEquiv` is the lower right `1 × 1` block. -/
@[simp]
theorem coe_snd_centralizerContinuousMulEquiv_apply (U : centralizer) :
    ((centralizerContinuousMulEquiv U).2 : Matrix (Fin 1) (Fin 1) ℂ) =
      (reindex (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm
        (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm
        ((U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) : Matrix (Fin 3) (Fin 3) ℂ)).toBlocks₂₂ :=
  coe_snd_unitaryBlockStabilizerContinuousMulEquiv_symm_apply _ _ _ U

/-- **The centralizer of `diag(i, i, 0)` in `U(3)` is connected.** -/
theorem isConnected_centralizer :
    IsConnected (centralizer : Set (unitary (Matrix (Fin 3) (Fin 3) ℂ))) :=
  Lie.isConnected_stabilizer_coadjointRepresentation covector

/-- **The centralizer of `diag(i, i, 0)` in `U(3)` has dimension `4 + 1 = 5`**, that of
`U(2) × U(1)`. -/
theorem finrank_lieSubalgebraOfSubgroup_centralizer :
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
      centralizer) = 5 := by
  rw [finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp finSumFinEquiv
    one_ne_zero weight_finSumFinEquiv]
  simp

/-- **Only the root plane of `x₁ - x₂` enters the stabilizer.** For `j < k` and `z ≠ 0`, the root
vector `z E_(j k) - conj z E_(k j)` of the positive root `x_j - x_k` stabilizes
`⟨diag(1, 1, 0), ·⟩` in `𝔲(3)` exactly when `(j, k) = (0, 1)`, the only positive root vanishing at
`diag(i, i, 0)`. -/
theorem unitaryRootVector_mem_lieAnnihilator_iff {j k : Fin 3} (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0) :
    unitaryRootVector j k z ∈
        lieAnnihilator ℝ (unitaryLieAlgebra (Fin 3)) (unitaryTorusDualInclusion (Fin 3) weight) ↔
      j = 0 ∧ k = 1 := by
  rw [unitaryRootVector_mem_lieAnnihilator_unitaryTorusDualInclusion_iff hz]
  fin_cases j <;> fin_cases k <;> simp [weight] at hjk ⊢

end TauCeti.Examples.UnitaryThree
