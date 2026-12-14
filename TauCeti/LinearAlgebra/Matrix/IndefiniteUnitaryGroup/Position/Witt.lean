/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection

/-!
# Positions are conjugate under the unitary group

A position `(v, i₀)` of `U(J')` in `U(J)` (`TauCeti.IsUnitaryPosition`) is a family of
independent vectors `v₁, …, v_{d+1}`, isotropic and orthogonal except that `v_{d+1}` has norm
`±1`, together with an isometry `i₀` of the form `J'` into their orthogonal complement. For
hermitian `J`, the Gram matrix of the combined family `[i₀ v]` is then determined by `J'` and by
the norm of `v_{d+1}`. By Witt's theorem two positions with the same norm of `v_{d+1}` are
carried to one another by an element of `U(J)`.

## Main results

* `TauCeti.IsUnitaryPosition.exists_mul_eq_of_gram_last_eq`: over a field whose involution is
  not the identity, for `J` hermitian and invertible and `J'` invertible, two positions `(v, i₀)`
  and `(w, j₀)` with `⟨v_{d+1}, v_{d+1}⟩ = ⟨w_{d+1}, w_{d+1}⟩` satisfy `g i₀ = j₀` and `g v = w`
  for some `g ∈ U(J)`.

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
  [DecidableEq n] [DecidableEq m] {d : ℕ} {J : Matrix n n K} {J' : Matrix m m K}
  {v w : Matrix n (Fin (d + 1)) K} {i₀ j₀ : Matrix n m K}

/-- **Witt's theorem for positions.** Over a field whose involution is not the identity, let `J`
be hermitian and invertible and `J'` invertible. Two positions `(v, i₀)` and `(w, j₀)` of `U(J')`
in `U(J)` whose last vectors have the same norm are carried to one another by an element of
`U(J)`: `g i₀ = j₀` and `g v = w`. -/
theorem exists_mul_eq_of_gram_last_eq (hσ : ∃ z : K, star z ≠ z) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : IsUnit J'.det) (hP : IsUnitaryPosition J J' d v i₀)
    (hQ : IsUnitaryPosition J J' d w j₀)
    (h : (vᴴ * J * v) (Fin.last d) (Fin.last d) = (wᴴ * J * w) (Fin.last d) (Fin.last d)) :
    ∃ g : unitaryGroupOf J,
      ((g : GL n K) : Matrix n n K) * i₀ = j₀ ∧ ((g : GL n K) : Matrix n n K) * v = w := by
  obtain ⟨g, -, hg⟩ := unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq hσ hJ
    (Nondegenerate.of_det_ne_zero hJu.ne_zero).separatingLeft (G := ⊤)
    (fun _ _ _ ↦ Subgroup.mem_top _) (hP.injective_mulVec_fromCols hJ')
    (hQ.injective_mulVec_fromCols hJ')
    (by rw [hP.gram_fromCols hJ, hQ.gram_fromCols hJ, hP.gram_eq_of_gram_last_eq hQ h])
  rw [mul_fromCols, fromCols_ext_iff] at hg
  exact ⟨g, hg⟩

end IsUnitaryPosition

end TauCeti
