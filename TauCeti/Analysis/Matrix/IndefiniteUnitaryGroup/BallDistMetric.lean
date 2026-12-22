/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Isometry

/-!
# The distance on the unit ball is a metric, and its geodesics

On the open unit ball of `EuclideanSpace 𝕜 q`, `𝕜 = ℝ` or `ℂ`, the function `TauCeti.ballDist` is a
metric: it satisfies the triangle inequality and vanishes only on the diagonal. Both follow from
the invariance under `U(1, q)`, which acts transitively, so that one of the points may be taken to
be the origin. There the triangle inequality is `‖1 - ⟪x, z⟫‖ ≤ 1 + ‖x‖ ‖z‖` and the addition
formula for `cosh`.

For a unit vector `v` the curve `s ↦ tanh (s / √2) • v` is a geodesic line through the origin: the
distance of the points of parameters `s` and `t` is `|s - t|`. Any two points of the ball lie on an
image of such a curve under `U(1, q)`.

## Main results

* `TauCeti.cosh_ballDist_div_sq`:
  `cosh² (d(w, w') / √2) = ‖1 - ⟪w, w'⟫‖² / ((1 - ‖w‖²) (1 - ‖w'‖²))`.
* `TauCeti.ballDist_triangle`: the triangle inequality.
* `TauCeti.ballDist_eq_zero_iff`: the distance of distinct points is not `0`.
* `TauCeti.ballDist_tanh_smul`: the curves `s ↦ tanh (s / √2) • v` are geodesic lines.
* `TauCeti.exists_ballMap_eq_tanh_smul`: any two points lie on a geodesic line.
* `TauCeti.setOf_ballDist_zero_le`: the metric balls about the origin are Euclidean balls.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Matrix.GeneralLinearGroup Real TauCeti.Matrix

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] {x y z w w' : EuclideanSpace 𝕜 q}

/-- **The distance on the ball in terms of the Hermitian form**:
`cosh² (d(w, w') / √2) = ‖1 - ⟪w, w'⟫‖² / ((1 - ‖w‖²) (1 - ‖w'‖²))` for `w` and `w'` in the open
unit ball. -/
theorem cosh_ballDist_div_sq (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    cosh (ballDist w w' / √2) ^ 2 =
      ‖1 - inner 𝕜 w w'‖ ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) := by
  have h : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg w'])
  rw [ballDist_def, mul_div_cancel_left₀ _ (by positivity),
    cosh_arcosh (one_le_norm_one_sub_inner_div_sqrt hw hw'), div_pow, sq_sqrt h]

/-- The triangle inequality with the origin as middle point. -/
private theorem ballDist_le_add_zero (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    ballDist x z ≤ ballDist x 0 + ballDist 0 z := by
  have hx' : ‖x‖ ∈ Set.Ioo (-1) 1 := ⟨by linarith [norm_nonneg x], hx⟩
  have hz' : ‖z‖ ∈ Set.Ioo (-1) 1 := ⟨by linarith [norm_nonneg z], hz⟩
  have h1 := one_le_norm_one_sub_inner_div_sqrt hx hz
  have hxp : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hs : 0 ≤ artanh ‖x‖ + artanh ‖z‖ :=
    add_nonneg (artanh_nonneg (norm_nonneg x)) (artanh_nonneg (norm_nonneg z))
  rw [ballDist_comm x 0, ballDist_zero_left, ballDist_zero_left, ← mul_add, ballDist_def]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg 2)
  rw [← arcosh_cosh hs]
  refine (arcosh_le_arcosh (zero_lt_one.trans_le h1) (cosh_pos _)).2 ?_
  rw [cosh_add, cosh_artanh hx', cosh_artanh hz', sinh_artanh hx', sinh_artanh hz',
    sqrt_mul hxp, div_mul_div_comm, div_mul_div_comm, ← add_div, one_mul]
  gcongr
  calc ‖1 - inner 𝕜 x z‖ ≤ ‖(1 : 𝕜)‖ + ‖inner 𝕜 x z‖ := norm_sub_le _ _
    _ ≤ 1 + ‖x‖ * ‖z‖ := by rw [norm_one]; gcongr; exact norm_inner_le_norm x z

section Transitive

variable [DecidableEq q]

/-- Every pair of points of the ball is the image under an element of `U(1, q)` of a pair whose
first point is the origin. -/
private theorem exists_eq_ballMap (hy : ‖y‖ < 1) (hx : ‖x‖ < 1) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜, ∃ x' : EuclideanSpace 𝕜 q, ‖x'‖ < 1 ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜) 0 = y ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜) x' = x := by
  obtain ⟨g, hg⟩ := indefiniteUnitaryGroup.exists_ballMap_zero_eq hy
  have hd := ballMapDenom_ne_zero (inv_mem g.property) hx.le
  exact ⟨g, ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜)⁻¹ x,
    (norm_ballMap_lt_one_iff (inv_mem g.property) hd).2 hx, hg, ballMap_ballMap_inv hd⟩

end Transitive

/-- **The triangle inequality** for the distance on the open unit ball. The third point need not lie
in the ball: if it does not, its distances from the other two are the junk value `0`. -/
theorem ballDist_triangle (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (z : EuclideanSpace 𝕜 q) :
    ballDist x z ≤ ballDist x y + ballDist y z := by
  classical
  rcases le_or_gt 1 ‖z‖ with hz | hz
  · rw [ballDist_eq_zero_of_mul_nonpos (w := x) (w' := z) (mul_nonpos_of_nonneg_of_nonpos
      (by nlinarith [norm_nonneg x]) (by nlinarith))]
    exact add_nonneg (ballDist_nonneg hx.le y) (ballDist_nonneg hy.le z)
  obtain ⟨g, x', hx', rfl, rfl⟩ := exists_eq_ballMap hy hx
  have hd {w : EuclideanSpace 𝕜 q} (hw : ‖w‖ < 1) := ballMapDenom_ne_zero g.property hw.le
  have hi := ballMapDenom_ne_zero (inv_mem g.property) hz.le
  have hz' := (norm_ballMap_lt_one_iff (inv_mem g.property) hi).2 hz
  have h0 : ‖(0 : EuclideanSpace 𝕜 q)‖ < 1 := by simp
  rw [← ballMap_ballMap_inv hi, ballDist_ballMap g.property (hd hx') (hd hz'),
    ballDist_ballMap g.property (hd hx') (hd h0), ballDist_ballMap g.property (hd h0) (hd hz')]
  exact ballDist_le_add_zero hx' hz'

/-- **The distance on the open unit ball separates points.** -/
theorem ballDist_eq_zero_iff (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) : ballDist w w' = 0 ↔ w = w' := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ballDist_self w⟩
  obtain ⟨g, x, hx, rfl, rfl⟩ := exists_eq_ballMap hw hw'
  have h0 : ‖(0 : EuclideanSpace 𝕜 q)‖ < 1 := by simp
  rw [ballDist_ballMap g.property (ballMapDenom_ne_zero g.property h0.le)
    (ballMapDenom_ne_zero g.property hx.le), ballDist_zero_left, mul_eq_zero,
    artanh_eq_zero_iff] at h
  have hx0 : x = 0 := by
    rcases h with h | h | h | h
    · simp at h
    · linarith [norm_nonneg x]
    · exact norm_eq_zero.1 h
    · linarith
  rw [hx0]

/-- Distinct points of the open unit ball have positive distance. -/
theorem ballDist_pos_iff (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) : 0 < ballDist w w' ↔ w ≠ w' := by
  rw [(ballDist_nonneg hw.le w').lt_iff_ne', ne_eq, ballDist_eq_zero_iff hw hw']

/-- **The metric balls about the origin** are Euclidean balls: the points of the open unit ball at
distance at most `r` from the origin form the closed ball of radius `tanh (r / √2)`. In particular
they form a compact set. -/
theorem setOf_ballDist_zero_le (r : ℝ) :
    {w : EuclideanSpace 𝕜 q | ‖w‖ < 1 ∧ ballDist 0 w ≤ r} =
      Metric.closedBall 0 (tanh (r / √2)) := by
  have h2 : 0 < √2 := by positivity
  have ht := tanh_bijOn.mapsTo (Set.mem_univ (r / √2))
  ext w
  have h : ‖w‖ < 1 → (ballDist 0 w ≤ r ↔ ‖w‖ ≤ tanh (r / √2)) := fun hw ↦ by
    rw [ballDist_zero_left, mul_comm, ← le_div_iff₀ h2, ← artanh_tanh (r / √2),
      artanh_le_artanh_iff ⟨by linarith [norm_nonneg w], hw⟩ ht, artanh_tanh]
  rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  exact ⟨fun ⟨hw, hr⟩ ↦ (h hw).1 hr, fun hr ↦ ⟨hr.trans_lt ht.2, (h (hr.trans_lt ht.2)).2 hr⟩⟩

/-! ### Geodesics -/

/-- **Geodesic lines through the origin**: for a unit vector `v` the curve `s ↦ tanh (s / √2) • v`
is an isometric embedding of the line, `d(tanh (s / √2) • v, tanh (t / √2) • v) = |s - t|`. -/
theorem ballDist_tanh_smul {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1) (s t : ℝ) :
    ballDist ((tanh (s / √2) : 𝕜) • v) ((tanh (t / √2) : 𝕜) • v) = |s - t| := by
  have h2 : 0 < √2 := by positivity
  have h (a b : ℝ) : ‖1 - inner 𝕜 ((tanh a : 𝕜) • v) ((tanh b : 𝕜) • v)‖ /
      √((1 - ‖(tanh a : 𝕜) • v‖ ^ 2) * (1 - ‖(tanh b : 𝕜) • v‖ ^ 2)) = cosh (a - b) := by
    have hn (c : ℝ) : 1 - ‖(tanh c : 𝕜) • v‖ ^ 2 = (cosh c ^ 2)⁻¹ := by
      rw [norm_smul, hv, mul_one, RCLike.norm_ofReal, sq_abs, tanh_eq_sinh_div_cosh, div_pow]
      have := cosh_sq c
      have := cosh_pos c
      field_simp
      linarith
    have hi : 1 - inner 𝕜 ((tanh a : 𝕜) • v) ((tanh b : 𝕜) • v) =
        ((cosh (a - b) / (cosh a * cosh b) : ℝ) : 𝕜) := by
      have hr : 1 - tanh a * tanh b = cosh (a - b) / (cosh a * cosh b) := by
        have := cosh_pos a
        have := cosh_pos b
        rw [cosh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
        field_simp
      rw [← hr, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp
    have := cosh_pos a
    have := cosh_pos b
    have := cosh_pos (a - b)
    rw [hn, hn, hi, RCLike.norm_ofReal, abs_of_pos (by positivity), ← mul_inv, ← mul_pow,
      sqrt_inv, sqrt_sq (by positivity)]
    field_simp
  rw [ballDist_def, h, ← cosh_abs, arcosh_cosh (abs_nonneg _), ← sub_div, abs_div,
    abs_of_pos h2, mul_div_cancel₀ _ h2.ne']

/-- **Any two points of the ball lie on a geodesic line**: for `w` and `w'` in the open unit ball
there are `g ∈ U(1, q)` and a unit vector `v` such that `w` and `w'` are the points of parameters
`0` and `d(w, w')` of the image under `g` of the geodesic line `s ↦ tanh (s / √2) • v`. -/
theorem exists_ballMap_eq_tanh_smul [DecidableEq q] [Nonempty q] (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜, ∃ v : EuclideanSpace 𝕜 q, ‖v‖ = 1 ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜) 0 = w ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜)
        ((tanh (ballDist w w' / √2) : 𝕜) • v) = w' := by
  obtain ⟨g, x, hx, rfl, rfl⟩ := exists_eq_ballMap hw hw'
  have h0 : ‖(0 : EuclideanSpace 𝕜 q)‖ < 1 := by simp
  obtain ⟨v, hv, hvx⟩ : ∃ v : EuclideanSpace 𝕜 q, ‖v‖ = 1 ∧ (‖x‖ : 𝕜) • v = x := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨EuclideanSpace.single (Classical.arbitrary q) 1, by simp, by simp⟩
    · have hn : (‖x‖ : 𝕜) ≠ 0 := by simpa using hx0
      exact ⟨(‖x‖ : 𝕜)⁻¹ • x, by simp [norm_smul, hx0], smul_inv_smul₀ hn x⟩
  refine ⟨g, v, hv, rfl, ?_⟩
  rw [ballDist_ballMap g.property (ballMapDenom_ne_zero g.property h0.le)
    (ballMapDenom_ne_zero g.property hx.le), ballDist_zero_left,
    mul_div_cancel_left₀ _ (by positivity), tanh_artanh ⟨by linarith [norm_nonneg x], hx⟩, hvx]

end TauCeti
