/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The centre of `GL n R` acting on column vectors

The centre of `GL n R` consists of the scalar matrices with unit entry, which is Mathlib's
`Matrix.GeneralLinearGroup.center_eq_range_scalar`. Read on column vectors, an invertible matrix is
central exactly when it multiplies every vector by one unit scalar. This is the form in which the
kernel of an action of `GL n R` through its action on `n → R` is identified with the centre.

## Main results

* `Matrix.GeneralLinearGroup.mem_center_iff_exists_forall_mulVec_eq_smul`: an invertible matrix
  is central exactly when it acts on `n → R` as a unit scalar.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **An invertible matrix is central exactly when it acts on column vectors as a unit scalar.** -/
theorem mem_center_iff_exists_forall_mulVec_eq_smul {g : GL n R} :
    g ∈ Subgroup.center (GL n R) ↔ ∃ u : Rˣ, ∀ v : n → R, (g : Matrix n n R) *ᵥ v = u • v := by
  rw [center_eq_range_scalar]
  refine exists_congr fun u ↦ ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    simp [scalar, Units.smul_def]
  · ext i j
    have := congrFun (h (Pi.single j 1)) i
    simp only [mulVec_single_one, Pi.smul_apply, col_apply] at this
    rw [this]
    simp [scalar, scalar_apply, diagonal_apply, Pi.single_apply, Units.smul_def]

end Matrix.GeneralLinearGroup
