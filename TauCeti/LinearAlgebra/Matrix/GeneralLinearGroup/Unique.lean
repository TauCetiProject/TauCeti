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

* `Matrix.GeneralLinearGroup.scalar_surjective`: for `[Unique n]`, over a possibly noncommutative
  semiring, every invertible matrix is the scalar matrix of a unit.
* `Matrix.GeneralLinearGroup.eq_scalar_det`: for `[Unique n]`, `M = scalar n (det M)`.
* `Matrix.GeneralLinearGroup.det_scalar_of_unique`: for `[Unique n]`, `det (scalar n a) = a`.
* `Matrix.GeneralLinearGroup.commute_of_subsingleton`: for `[Subsingleton n]`, `GL n R` is
  commutative over a commutative semiring.
* `Matrix.GeneralLinearGroup.det_injective_of_subsingleton`: for `[Subsingleton n]`, an invertible
  matrix is determined by its determinant.
* `Matrix.GeneralLinearGroup.mem_range_map_iff_det_mem_range`: along a ring hom `f`, an
  invertible matrix comes from the source exactly when its determinant does.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n]

/-- For a subsingleton index type any two invertible matrices commute: each has at most one
entry. -/
theorem commute_of_subsingleton [Subsingleton n] [CommSemiring R] (M N : GL n R) :
    Commute M N :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Subsingleton.elim k i, Subsingleton.elim j i, mul_comm]

/-- For a subsingleton index type an invertible matrix is determined by its determinant. -/
theorem det_injective_of_subsingleton [Subsingleton n] [CommRing R] :
    Function.Injective (det : GL n R →* Rˣ) := fun M N h ↦
  ext fun i j ↦ by
    have h' : M.val.det = N.val.det := congrArg Units.val h
    rw [Subsingleton.elim j i]
    rwa [det_eq_elem_of_subsingleton _ i, det_eq_elem_of_subsingleton _ i] at h'

/-- In rank one every invertible matrix is the scalar matrix of a unit, over any semiring. -/
theorem scalar_surjective [Unique n] [Semiring R] :
    Function.Surjective (scalar n : Rˣ →* GL n R) := fun M ↦
  ⟨⟨M default default, M⁻¹ default default,
      by simpa [Matrix.mul_apply] using congrFun (congrFun M.mul_inv default) default,
      by simpa [Matrix.mul_apply] using congrFun (congrFun M.inv_mul default) default⟩,
    Units.ext <| Matrix.ext fun i j ↦ by
      simp [Subsingleton.elim i default, Subsingleton.elim j default]⟩

variable [Unique n] [CommRing R] [CommRing S]

/-- In rank one an invertible matrix is the scalar matrix of its determinant. -/
theorem eq_scalar_det (M : GL n R) : M = scalar n (det M) :=
  ext fun i j ↦ by
    simp [Subsingleton.elim i default, Subsingleton.elim j default, det_unique]

/-- In rank one the determinant of a scalar matrix is the scalar. -/
theorem det_scalar_of_unique (a : Rˣ) : det (scalar n a) = a := by
  rw [det_scalar, Fintype.card_unique, pow_one]

/-- In rank one an invertible matrix comes from `R` along a ring hom `f : R →+* S` exactly when
its determinant comes from a unit of `R`. -/
theorem mem_range_map_iff_det_mem_range (f : R →+* S) (M : GL n S) :
    M ∈ (map (n := n) f).range ↔ det M ∈ (Units.map (f : R →* S)).range := by
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨scalar n a, ?_⟩⟩
  · rintro ⟨N, rfl⟩
    exact ⟨det N, (GeneralLinearGroup.map_det f N).symm⟩
  · rw [eq_scalar_det M, ← ha, map_scalar]

end Matrix.GeneralLinearGroup
