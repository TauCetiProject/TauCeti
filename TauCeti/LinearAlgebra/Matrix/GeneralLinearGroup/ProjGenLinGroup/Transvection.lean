/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Transvections in `PGL`

For indices `i ≠ j`, the transvections `1 + a E_{ij}`, Mathlib's
`Matrix.GeneralLinearGroup.transvection i j`, have pairwise distinct classes in `PGL_n(k)` over
every commutative ring `k`: if a unit scalar multiple of one of them is another, the `(i, i)`
entry shows that the scalar is `1`, and then the `(i, j)` entries agree. So
`a ↦ [1 + a E_{ij}]` is an injective map from `k` to `PGL_n(k)`; for `n = 2` these are the
classes of `[[1, a], [0, 1]]`.

## Main results

* `Matrix.ProjGenLinGroup.mk_transvection_injective`: distinct transvections `1 + a E_{ij}`
  have distinct classes in `PGL_n(k)`.
-/

public section

namespace Matrix.ProjGenLinGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (k : Type*) [CommRing k]

/-- For `i ≠ j`, distinct transvections `1 + a E_{ij}` have distinct classes in `PGL_n(k)`. -/
theorem mk_transvection_injective {i j : n} (hij : i ≠ j) :
    Function.Injective fun a : k ↦ mk (GeneralLinearGroup.transvection i j hij a) := by
  intro a b h
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.1 h
  have hii := congr((($hu : GL n k) : Matrix n n k) i i)
  have hij' := congr((($hu : GL n k) : Matrix n n k) i j)
  simp [GeneralLinearGroup.scalar, Matrix.transvection, hij, hij.symm,
    Matrix.single] at hii hij'
  simpa [hii] using hij'

end Matrix.ProjGenLinGroup
