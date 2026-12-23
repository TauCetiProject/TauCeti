/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Semilinear companion maps

Let `Φ` be a `σ`-semilinear endomorphism of an `R`-module `V`, and let `w ∈ V` satisfy
`Φ ^ (n + 1) w = ∑ aᵢ Φ ^ i w`, where `i` runs from `0` to `n`. Then `Φ` maps the span of
`w, Φ w, …, Φ ^ n w` into itself. On the coefficients of linear combinations of these vectors it is
given by the *companion map* of `a`, the `σ`-semilinear endomorphism
`x ↦ (σ xₙ a₀, σ x₀ + σ xₙ a₁, …, σ xₙ₋₁ + σ xₙ aₙ)` of `R ^ (n + 1)`. This is `x ↦ C σ(x)` for the
companion matrix `C` of `X ^ (n + 1) - ∑ aᵢ X ^ i`, that is, for `C = Matrix.companion a`.

If `w` is a cyclic vector, that is, if `w, Φ w, …, Φ ^ n w` is a basis of `V`, then the companion
map is `Φ` in coordinates.

## Main declarations

* `LinearMap.companionMap`: the companion map.
* `LinearMap.companionMap_eq_mulVecSemilinear`: it is the action of the matrix `Matrix.companion a`.
* `LinearMap.sum_companionMap_smul`: the map `x ↦ ∑ xᵢ Φ ^ i w` intertwines the companion map with
  `Φ`.
-/

public section

open Finset Function

namespace LinearMap

variable {R : Type*} [CommSemiring R] {σ : R →+* R} {n : ℕ} {a : Fin (n + 1) → R}

/-- The semilinear companion map of `a`: the action of `Φ` on the coefficients of linear
combinations of `w, Φ w, …, Φ ^ n w`, for a `σ`-semilinear map `Φ` with
`Φ ^ (n + 1) w = ∑ aᵢ Φ ^ i w`. It is `x ↦ C σ(x)` for the companion matrix
`C = Matrix.companion a`, which has ones on the subdiagonal and last column `a`. -/
noncomputable def companionMap (σ : R →+* R) (a : Fin (n + 1) → R) :
    (Fin (n + 1) → R) →ₛₗ[σ] (Fin (n + 1) → R) :=
  (Matrix.companion a).mulVecSemilinear σ

/-- The companion map of `a` is `x ↦ C σ(x)` for the companion matrix `C = Matrix.companion a`. -/
theorem companionMap_eq_mulVecSemilinear :
    companionMap σ a = (Matrix.companion a).mulVecSemilinear σ :=
  (rfl)

/-- The coordinate of index `0` of the companion map. -/
@[simp]
theorem companionMap_apply_zero (x : Fin (n + 1) → R) :
    companionMap σ a x 0 = σ (x (Fin.last n)) * a 0 := by
  simp [companionMap, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

/-- The coordinates of positive index of the companion map. -/
@[simp]
theorem companionMap_apply_succ (x : Fin (n + 1) → R) (i : Fin n) :
    companionMap σ a x i.succ = σ (x i.castSucc) + σ (x (Fin.last n)) * a i.succ := by
  simp [companionMap, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

/-- If `Φ ^ (n + 1) w = ∑ aᵢ Φ ^ i w`, then the map `x ↦ ∑ xᵢ Φ ^ i w` intertwines the companion
map of `a` with `Φ`. -/
theorem sum_companionMap_smul {V : Type*} [AddCommMonoid V] [Module R V] (Φ : V →ₛₗ[σ] V) {w : V}
    (hw : ∑ i, a i • Φ^[i] w = Φ^[n + 1] w) (x : Fin (n + 1) → R) :
    ∑ i, companionMap σ a x i • Φ^[i] w = Φ (∑ i, x i • Φ^[i] w) := by
  rw [map_sum, Fin.sum_univ_castSucc (n := n) (fun i => Φ (x i • Φ^[i] w))]
  simp only [map_smulₛₗ, ← iterate_succ_apply', Fin.val_castSucc, Fin.val_last]
  rw [← hw, smul_sum, Fin.sum_univ_succ, companionMap_apply_zero, Fin.sum_univ_succ (n := n)
    (fun i => σ (x (Fin.last n)) • a i • Φ^[i] w)]
  simp only [companionMap_apply_succ, add_smul, mul_smul, sum_add_distrib, Fin.val_succ]
  exact add_left_comm ..

end LinearMap
