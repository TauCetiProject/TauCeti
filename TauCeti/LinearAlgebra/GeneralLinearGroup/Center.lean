/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The centre of the group of linear automorphisms

Let `V` be a finite free module over a commutative ring `R`. The central elements of the group
`V ≃ₗ[R] V` are the multiplications by units of `R`. Mathlib has the statement for the matrix group
`GL n R` (`Matrix.GeneralLinearGroup.center_eq_range_scalar`); a basis of `V` transports it.

## Main result

* `LinearEquiv.mem_center_iff_exists_units_smul`: an automorphism of `V` is central if and only if
  it is the multiplication by a unit.
-/

public section

namespace LinearEquiv

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V]

/-- **The centre of the general linear group of a finite free module**: a linear automorphism is
central if and only if it is the multiplication by a unit of the ring. -/
theorem mem_center_iff_exists_units_smul {e : V ≃ₗ[R] V} :
    e ∈ Subgroup.center (V ≃ₗ[R] V) ↔ ∃ u : Rˣ, ∀ v, e v = u • v := by
  classical
  constructor
  · intro he
    let b := Module.Free.chooseBasis R V
    let φ : (V ≃ₗ[R] V) ≃* Matrix.GeneralLinearGroup (Module.Free.ChooseBasisIndex R V) R :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R V).symm.trans
        (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)
    have hφ : φ e ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun g ↦ by
      rw [← φ.apply_symm_apply g, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 he]
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hφ
    obtain ⟨u, hu⟩ := hφ
    have hM : LinearMap.toMatrixAlgEquiv b (e : V →ₗ[R] V) =
        LinearMap.toMatrixAlgEquiv b (algebraMap R (Module.End R V) u) := by
      rw [AlgEquiv.commutes]
      exact (congrArg Units.val hu).symm
    exact ⟨u, fun v ↦ LinearMap.congr_fun ((LinearMap.toMatrixAlgEquiv b).injective hM) v⟩
  · rintro ⟨u, hu⟩
    exact Subgroup.mem_center_iff.2 fun g ↦ LinearEquiv.ext fun v ↦ by
      simp [hu, Units.smul_def]

end LinearEquiv
