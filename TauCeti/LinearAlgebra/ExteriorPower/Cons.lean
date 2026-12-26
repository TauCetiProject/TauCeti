/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior products of families built with `Fin.cons`

Frames of a vector space are often assembled with `Fin.cons` and then reindexed by `Fin.cast`
along an equation `d = m + 1 + 1` with the dimension `d`, for instance to fit the exterior power
`⋀^(finrank V) V` of a determinant line. This file records how the exterior product of such a
family scales with its second vector.

## Main results

* `exteriorPower.ιMulti_cons_cons_smul_comp_cast`: scaling the second vector of
  `Fin.cons x (Fin.cons y w)` by `r` scales its exterior product by `r`.
-/

public section

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Scaling the second vector of the family `Fin.cons x (Fin.cons y w)`, reindexed along
`h : d = m + 1 + 1`, by `r` scales its exterior product by `r`. -/
theorem ιMulti_cons_cons_smul_comp_cast {d m : ℕ} (h : d = m + 1 + 1) (r : R) (x y : M)
    (w : Fin m → M) :
    ιMulti R d ((Fin.cons x (Fin.cons (r • y) w) : Fin (m + 1 + 1) → M) ∘ Fin.cast h) =
      r • ιMulti R d ((Fin.cons x (Fin.cons y w) : Fin (m + 1 + 1) → M) ∘ Fin.cast h) := by
  subst h
  have hu (z : M) : (Fin.cons x (Fin.cons z w) : Fin (m + 1 + 1) → M) =
      Function.update (Fin.cons x (Fin.cons y w)) (Fin.succ 0) z := by
    rw [← Fin.cons_update, Fin.update_cons_zero]
  simp only [Fin.cast_refl, Function.comp_id]
  rw [hu (r • y), AlternatingMap.map_update_smul, ← hu]

end exteriorPower
