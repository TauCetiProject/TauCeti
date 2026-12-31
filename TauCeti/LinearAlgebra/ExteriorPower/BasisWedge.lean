/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Wedges of distinct basis vectors

Let `b` be a basis of a module over a commutative ring, indexed by any type `I`, and let
`e : Fin n → I` be injective. This file studies the wedge `b (e 0) ∧ ⋯ ∧ b (e (n - 1))` in the
`n`-th exterior power. No order on `I` is needed, and `I` may be infinite.

## Main results

* `Module.Basis.ιMulti_comp_ne_zero`: the wedge is nonzero over a nontrivial ring.
* `Module.Basis.ιMulti_eq_det_submatrix_smul`: the wedge of `n` vectors supported on the
  coordinates `e 0, …, e (n - 1)` is a multiple of it, by the determinant of their coordinates.

The second result computes the action of a matrix or a linear map on the wedge, when the columns
at `e 0, …, e (n - 1)` are supported on these coordinates. For `I = Fin n` and `e = id` it is
`Module.Basis.exteriorPower_ιMulti_eq_det_smul`.
-/

public section

namespace Module.Basis

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} {e : Fin n → I}

/-- **A wedge of distinct basis vectors is nonzero**, over any nontrivial commutative ring. -/
theorem ιMulti_comp_ne_zero [Nontrivial R] (b : Basis I R M) (he : Function.Injective e) :
    exteriorPower.ιMulti R n (b ∘ e) ≠ 0 := by
  classical
  -- The projection to the coordinates in the range of `e` carries it to a generator of the top
  -- exterior power.
  let p : M →ₗ[R] Fin n → R := LinearMap.pi fun i ↦ b.coord (e i)
  have hp : p ∘ b ∘ e = Pi.basisFun R (Fin n) := by
    ext i j
    simp [p, Finsupp.single_apply, Pi.single_apply, he.eq_iff, eq_comm]
  intro h
  have h1 := congrArg (Pi.basisFun R (Fin n)).exteriorPowerTopEquiv
    (congrArg (exteriorPower.map n p) h)
  rw [exteriorPower.map_apply_ιMulti, hp, exteriorPowerTopEquiv_apply_ιMulti, det_self, map_zero,
    map_zero] at h1
  exact one_ne_zero h1

/-- **The wedge of `n` vectors supported on `n` coordinates.** If the coordinates of each of the
vectors `v 0, …, v (n - 1)` in the basis `b` vanish outside the range of the injection
`e : Fin n → I`, then the wedge of the `v j` is the wedge of the `b (e i)` multiplied by the
determinant of the matrix of the coordinates of the `v j` at the `e i`. -/
theorem ιMulti_eq_det_submatrix_smul (b : Basis I R M) (he : Function.Injective e) {v : Fin n → M}
    (hv : ∀ i j, b.toMatrix v i j ≠ 0 → i ∈ Set.range e) :
    exteriorPower.ιMulti R n v =
      ((b.toMatrix v).submatrix e id).det • exteriorPower.ιMulti R n (b ∘ e) := by
  classical
  have hsum : v = fun j ↦ ∑ i, ((b.toMatrix v).submatrix e id).transpose j i • (b ∘ e) i := by
    ext1 j
    have hsupp : (b.repr (v j)).support ⊆ Finset.univ.image e := fun i hi ↦ by
      simpa using hv i j (Finsupp.mem_support_iff.1 hi)
    conv_lhs => rw [← b.linearCombination_repr (v j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hsupp _ (by simp), Finset.sum_image he.injOn]
    simp [toMatrix_apply]
  conv_lhs => rw [hsum]
  rw [exteriorPower.ιMulti_sum_smul, Matrix.det_transpose]

end Module.Basis
