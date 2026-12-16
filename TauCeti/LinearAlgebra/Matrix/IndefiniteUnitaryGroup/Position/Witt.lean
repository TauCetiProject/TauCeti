/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Positions are conjugate under the unitary group

For a position `(v, i₀)` of `U(J')` in `U(J)` (`TauCeti.IsUnitaryPosition`) with `J` hermitian,
the Gram matrix of the combined family `[i₀ v]` is determined by `J'` and by the norm of the last
vector `v_{d+1}`. Over a field whose involution is not the identity, with `J` hermitian and
invertible and `J'` invertible, Witt's theorem therefore carries two positions with the same norm
of `v_{d+1}` to one another by an element of `U(J)`
(`TauCeti.IsUnitaryPosition.exists_mul_eq_of_gram_last_eq`).

## Attribution

The use of Witt's theorem on the combined family follows
`New.DiscreteSeries.IsPosition.exists_mul_eq_frameCols_and_besselLength_le` in
`grh/src/New/Spanning/Bessel/LargeFunction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated there for one target position in a real group.
-/

public section

open Matrix

namespace TauCeti

namespace IsUnitaryPosition

variable {K : Type*} [Field K] [StarRing K] {n m : Type*} [Fintype n] [Fintype m]
  [DecidableEq n] {d : ℕ} {J : Matrix n n K} {J' : Matrix m m K}
  {v w : Matrix n (Fin (d + 1)) K} {i₀ j₀ : Matrix n m K}

/-- **Witt's theorem for positions.** Over a field whose involution is not the identity, let `J`
be hermitian and invertible and `J'` injective (equivalently invertible). Two positions
`(v, i₀)` and `(w, j₀)` of `U(J')` in `U(J)` whose last vectors have the same norm are carried to
one another by an element of `U(J)`: `g i₀ = j₀` and `g v = w`. -/
theorem exists_mul_eq_of_gram_last_eq (hσ : ∃ z : K, star z ≠ z) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : Function.Injective J'.mulVec)
    (hP : IsUnitaryPosition J J' d v i₀)
    (hQ : IsUnitaryPosition J J' d w j₀)
    (h : (vᴴ * J * v) (Fin.last d) (Fin.last d) = (wᴴ * J * w) (Fin.last d) (Fin.last d)) :
    ∃ g : unitaryGroupOf J,
      ((g : GL n K) : Matrix n n K) * i₀ = j₀ ∧ ((g : GL n K) : Matrix n n K) * v = w := by
  classical
  have hJ'u : IsUnit J'.det := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hJ')
  obtain ⟨g, -, hg⟩ := unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq hσ hJ
    (Nondegenerate.of_det_ne_zero hJu.ne_zero).separatingLeft (G := ⊤)
    (fun _ _ _ ↦ Subgroup.mem_top _)
    ((hP.exists_mul_fromCols_eq_one hJ'u).elim fun _ hW ↦ mulVec_injective_of_mul_eq_one hW)
    ((hQ.exists_mul_fromCols_eq_one hJ'u).elim fun _ hW ↦ mulVec_injective_of_mul_eq_one hW)
    (by rw [hP.gram_fromCols hJ, hQ.gram_fromCols hJ, hP.gram_eq_single, hQ.gram_eq_single, h])
  rw [mul_fromCols, fromCols_ext_iff] at hg
  exact ⟨g, hg⟩

end IsUnitaryPosition

end TauCeti
