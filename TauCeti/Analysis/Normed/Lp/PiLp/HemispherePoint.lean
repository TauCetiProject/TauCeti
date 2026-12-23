/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Fin.PartialProd

/-!
# Points of the upper hemisphere in Euclidean coordinate spaces over an `ℝ`-algebra

Let `𝕜` be a seminormed ring that is an `ℝ`-algebra, such as `ℝ`, `ℂ` or the quaternions `ℍ`, and
write `𝕜ᵏ` for `PiLp 2 fun _ : Fin k ↦ 𝕜`. For `v ∈ 𝕜ᵏ`, `TauCeti.hemispherePoint n v ∈ 𝕜ⁿ⁺¹`
lists the coordinates of `v`, then the real number `√(1 - ‖v‖²)`, then zeros. When `𝕜` is a
normed `ℝ`-algebra with `‖1‖ = 1` and `k ≤ n`, it sends the closed unit disk of `𝕜ᵏ` into the unit
sphere of `𝕜ⁿ⁺¹` (`TauCeti.norm_hemispherePoint`), to unit vectors whose coordinate `k` is real
and nonnegative. The characteristic maps of the standard CW structures on projective spaces are
built from these points.

Its left inverse is `EuclideanSpace.take`, which keeps the first `k` coordinates of a vector of
`𝕜ⁿ⁺¹` (`TauCeti.take_hemispherePoint`).

## Main declarations

* `TauCeti.hemispherePoint`: the vector `(v, √(1 - ‖v‖²), 0, …, 0)` of `𝕜ⁿ⁺¹` over `v ∈ 𝕜ᵏ`.
* `TauCeti.norm_hemispherePoint`: for `k ≤ n` and `‖v‖ ≤ 1`, it is a unit vector.
* `TauCeti.take_hemispherePoint`: `EuclideanSpace.take` is a left inverse of `hemispherePoint`.
-/

public section

noncomputable section

namespace TauCeti

variable {𝕜 : Type*}

section Algebra

variable [SeminormedRing 𝕜] [Algebra ℝ 𝕜]

variable (n : ℕ) in
/-- The vector of `𝕜ⁿ⁺¹` lying over `v ∈ 𝕜ᵏ`: its first `k` coordinates are those of `v`, its
coordinate `k` is the real number `√(1 - ‖v‖²)`, and the remaining ones vanish. For `k ≤ n` and
`‖v‖ ≤ 1` it lies on the unit sphere (`TauCeti.norm_hemispherePoint`). -/
def hemispherePoint {k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ 𝕜) : PiLp 2 fun _ : Fin (n + 1) ↦ 𝕜 :=
  WithLp.toLp 2 fun j =>
    if h : (j : ℕ) < k then v ⟨j, h⟩ else if (j : ℕ) = k then algebraMap ℝ 𝕜 √(1 - ‖v‖ ^ 2)
    else 0

/-- The coordinates of `hemispherePoint n v` before `k` are those of `v`. -/
theorem hemispherePoint_apply_of_lt {n k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ 𝕜) {j : Fin (n + 1)}
    (hj : (j : ℕ) < k) : hemispherePoint n v j = v ⟨j, hj⟩ := by
  simp [hemispherePoint, hj]

/-- The coordinate `k` of `hemispherePoint n v` is the real number `√(1 - ‖v‖²)`. -/
theorem hemispherePoint_apply_of_eq {n k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ 𝕜) {j : Fin (n + 1)}
    (hj : (j : ℕ) = k) : hemispherePoint n v j = algebraMap ℝ 𝕜 √(1 - ‖v‖ ^ 2) := by
  simp [hemispherePoint, hj]

/-- The coordinates of `hemispherePoint n v` beyond `k` vanish. -/
theorem hemispherePoint_apply_of_gt {n k : ℕ} (v : PiLp 2 fun _ : Fin k ↦ 𝕜) {j : Fin (n + 1)}
    (hj : k < (j : ℕ)) : hemispherePoint n v j = 0 := by
  simp [hemispherePoint, hj.not_gt, hj.ne']

/-- The coordinate `Fin.castLE hk j` of `hemispherePoint n v` is the coordinate `j` of `v`. -/
@[simp]
theorem hemispherePoint_apply_castLE {n k : ℕ} (hk : k ≤ n + 1) (v : PiLp 2 fun _ : Fin k ↦ 𝕜)
    (j : Fin k) : hemispherePoint n v (Fin.castLE hk j) = v j :=
  hemispherePoint_apply_of_lt v (j := Fin.castLE hk j) j.is_lt

/-- `EuclideanSpace.take` is a left inverse of `hemispherePoint n` on `𝕜ᵏ`. -/
@[simp]
theorem take_hemispherePoint {n k : ℕ} (hk : k ≤ n + 1) (v : PiLp 2 fun _ : Fin k ↦ 𝕜) :
    EuclideanSpace.take hk (hemispherePoint n v) = v :=
  PiLp.ext fun j => by rw [EuclideanSpace.take_apply, hemispherePoint_apply_castLE]

end Algebra

section NormedAlgebra

variable [SeminormedRing 𝕜] [NormedAlgebra ℝ 𝕜]

/-- `hemispherePoint n` is continuous. -/
theorem continuous_hemispherePoint {n k : ℕ} :
    Continuous (hemispherePoint n : (PiLp 2 fun _ : Fin k ↦ 𝕜) → _) :=
  (PiLp.continuous_toLp _ _).comp <| continuous_pi fun j => by
    split_ifs
    · exact PiLp.continuous_apply _ _ _
    · exact (continuous_algebraMap ℝ 𝕜).comp (by fun_prop)
    · exact continuous_const

/-- For `k ≤ n`, `hemispherePoint n` maps the closed unit disk of `𝕜ᵏ` into the unit sphere
of `𝕜ⁿ⁺¹`. -/
theorem norm_hemispherePoint [NormOneClass 𝕜] {n k : ℕ} {v : PiLp 2 fun _ : Fin k ↦ 𝕜}
    (hk : k ≤ n) (hv : ‖v‖ ≤ 1) : ‖hemispherePoint n v‖ = 1 := by
  have hsq : ‖hemispherePoint n v‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_eq_sum_castLE_add ⟨k, by omega⟩ _
      fun j hj => by simp [hemispherePoint_apply_of_gt v hj],
      hemispherePoint_apply_of_eq v rfl]
    simp only [hemispherePoint_apply_castLE, ← PiLp.norm_sq_eq_of_L2 _ v, norm_algebraMap',
      Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2)]
    ring
  nlinarith [norm_nonneg (hemispherePoint n v)]

end NormedAlgebra

end TauCeti
