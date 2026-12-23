/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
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

Its left inverse `TauCeti.truncateCoords i` keeps the first `i` coordinates of a vector of `𝕜ⁿ⁺¹`
(`TauCeti.truncateCoords_hemispherePoint`). When the coordinates beyond `i` vanish, the squared norm
of a vector is that of its first `i` coordinates plus the squared norm of coordinate `i`
(`TauCeti.norm_truncateCoords_sq_add_sq`).

## Main declarations

* `TauCeti.hemispherePoint`: the vector `(v, √(1 - ‖v‖²), 0, …, 0)` of `𝕜ⁿ⁺¹` over `v ∈ 𝕜ᵏ`.
* `TauCeti.norm_hemispherePoint`: for `k ≤ n` and `‖v‖ ≤ 1`, it is a unit vector.
* `TauCeti.truncateCoords`: the first `i` coordinates of a vector of `𝕜ⁿ⁺¹`.
* `TauCeti.norm_truncateCoords_sq_add_sq`: the squared norm of a vector whose coordinates beyond `i`
  vanish splits into that of its first `i` coordinates and that of coordinate `i`.
-/

public section

noncomputable section

namespace TauCeti

variable {𝕜 : Type*}

/-- The first `i` coordinates of a vector of `𝕜ⁿ⁺¹`. -/
def truncateCoords {n : ℕ} (i : Fin (n + 1)) (y : PiLp 2 fun _ : Fin (n + 1) ↦ 𝕜) :
    PiLp 2 fun _ : Fin i ↦ 𝕜 :=
  WithLp.toLp 2 fun j => y (Fin.castLE i.is_lt.le j)

/-- Coordinate `j` of `truncateCoords i y` is coordinate `j` of `y`. -/
@[simp]
theorem truncateCoords_apply {n : ℕ} (i : Fin (n + 1)) (y : PiLp 2 fun _ : Fin (n + 1) ↦ 𝕜)
    (j : Fin i) : truncateCoords i y j = y (Fin.castLE i.is_lt.le j) :=
  (rfl)

/-- `truncateCoords i` is continuous. -/
theorem continuous_truncateCoords [TopologicalSpace 𝕜] {n : ℕ} (i : Fin (n + 1)) :
    Continuous (truncateCoords (𝕜 := 𝕜) i) :=
  (PiLp.continuous_toLp _ _).comp <| continuous_pi fun _ => PiLp.continuous_apply _ _ _

/-- For a vector whose coordinates beyond `i` vanish, the squared norm splits into that of its
first `i` coordinates and the squared norm of coordinate `i`. -/
theorem norm_truncateCoords_sq_add_sq [SeminormedAddCommGroup 𝕜] {n : ℕ} {i : Fin (n + 1)}
    {y : PiLp 2 fun _ : Fin (n + 1) ↦ 𝕜} (hy : ∀ j : Fin (n + 1), i < j → y j = 0) :
    ‖truncateCoords i y‖ ^ 2 + ‖y i‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_eq_sum_castLE_add i _ fun j hj => by rw [hy j hj, norm_zero, sq, zero_mul]]
  simp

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

/-- `truncateCoords i` is a left inverse of `hemispherePoint n` on `𝕜ⁱ`. -/
@[simp]
theorem truncateCoords_hemispherePoint {n : ℕ} (i : Fin (n + 1))
    (v : PiLp 2 fun _ : Fin i ↦ 𝕜) : truncateCoords i (hemispherePoint n v) = v := by
  refine PiLp.ext fun j => ?_
  rw [truncateCoords_apply, hemispherePoint_apply_of_lt v (j := Fin.castLE i.is_lt.le j) j.is_lt]
  rfl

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
      fun j hj => by rw [hemispherePoint_apply_of_gt v hj, norm_zero, sq, zero_mul],
      hemispherePoint_apply_of_eq v rfl, norm_algebraMap', Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2)]
    have hc (j : Fin k) : hemispherePoint n v (Fin.castLE (by omega) j) = v j := by
      simp [hemispherePoint]
    simp only [hc, ← PiLp.norm_sq_eq_of_L2 _ v]
    ring
  nlinarith [norm_nonneg (hemispherePoint n v)]

end NormedAlgebra

end TauCeti
