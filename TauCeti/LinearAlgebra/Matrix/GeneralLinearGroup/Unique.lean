/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The general linear group in rank one

For a singleton index type `n` (`[Unique n]`) an invertible matrix has a single entry, which is
its determinant. So every element of `GL n R` is the scalar matrix of its determinant, and the
determinant of a scalar matrix is that scalar.

## Main results

* `Matrix.GeneralLinearGroup.eq_scalar_det`: for `[Unique n]`, `M = scalar n (det M)`.
* `Matrix.GeneralLinearGroup.det_scalar_of_unique`: for `[Unique n]`, `det (scalar n a) = a`.
* `Matrix.GeneralLinearGroup.commute_of_unique`: for `[Unique n]`, `GL n R` is commutative.
* `Matrix.GeneralLinearGroup.mem_range_map_iff_det_mem_range`: along a ring hom `f`, an
  invertible matrix comes from the source exactly when its determinant does.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [Unique n] [CommRing R] [CommRing S]

/-- In rank one an invertible matrix is the scalar matrix of its determinant. -/
theorem eq_scalar_det (M : GL n R) : M = scalar n (det M) :=
  ext fun i j ↦ by
    simp [Subsingleton.elim i default, Subsingleton.elim j default, det_unique]

/-- In rank one the determinant of a scalar matrix is the scalar. -/
theorem det_scalar_of_unique (a : Rˣ) : det (scalar n a) = a := by
  rw [det_scalar, Fintype.card_unique, pow_one]

/-- In rank one any two invertible matrices commute, being scalar matrices. -/
theorem commute_of_unique (M N : GL n R) : Commute M N := by
  rw [eq_scalar_det M, eq_scalar_det N]
  exact (Commute.all _ _).map (scalar n)

/-- In rank one an invertible matrix comes from `R` along a ring hom `f : R →+* S` exactly when
its determinant comes from a unit of `R`. -/
theorem mem_range_map_iff_det_mem_range (f : R →+* S) (M : GL n S) :
    M ∈ (map (n := n) f).range ↔ det M ∈ (Units.map (f : R →* S)).range := by
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨scalar n a, ?_⟩⟩
  · rintro ⟨N, rfl⟩
    exact ⟨det N, (GeneralLinearGroup.map_det f N).symm⟩
  · rw [eq_scalar_det M, ← ha, map_scalar]

end Matrix.GeneralLinearGroup
