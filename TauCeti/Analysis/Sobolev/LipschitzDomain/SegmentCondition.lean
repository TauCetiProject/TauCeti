/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

/-!
# The segment condition in a Lipschitz chart

Inside the cylinder of a boundary chart, `Ω` is the region above the graph of an `L`-Lipschitz
function. Translating a point of `Ω` upwards by `s` therefore leaves room for a ball of radius
`s / (L + 1)` around the translated point: the part of this ball in the cylinder lies in `Ω`
(`Set.IsLipschitzChart.mem_of_dist_add_smul_le`). A function on `Ω`, translated by `s` along the
chart normal and mollified at a radius `r` with `(L + 1) r ≤ s`, is thus smooth up to the boundary
near the centre of the chart, and its values only see `Ω`.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., §4.7 and Theorem 3.22.
-/

public section

namespace Set

open TauCeti
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Omega : Set F} {L : ℝ≥0}
  {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}

/-- **The segment condition in a chart.** Let `x ∈ Ω` lie in the cylinder of a chart whose graph is
`L`-Lipschitz, and let `n` be the upward unit normal of the chart. If `(L + 1) r ≤ s`, every point
of the cylinder at distance at most `r` from `x + s n` lies in `Ω`. -/
theorem IsLipschitzChart.mem_of_dist_add_smul_le (h : Omega.IsLipschitzChart e φ L a b)
    {x z : F} (hx : x ∈ Omega) (hxC : e x ∈ normalCylinder a b) (hzC : e z ∈ normalCylinder a b)
    {r s : ℝ} (hrs : (L + 1) * r ≤ s)
    (hz : dist z (x + s • e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) ≤ r) :
    z ∈ Omega := by
  have hxΩ := (h.mem_iff hxC).1 hx
  refine (h.mem_iff hzC).2 ?_
  -- In chart coordinates `e z = e x + s (1, 0) + w` with `‖w‖ ≤ r`.
  set y := x + s • e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
  set w := e z - e y with hw
  have hwr : ‖w‖ ≤ r := by rwa [hw, ← dist_eq_norm, e.dist_map]
  have hez : e z = e x + s • WithLp.toLp 2 ((1 : ℝ), (0 : E)) + w := by
    rw [hw, e.map_add_smul, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
  have hfst : (e z).fst = (e x).fst + s + w.fst := by simp [hez]
  have hsnd : (e z).snd = (e x).snd + w.snd := by simp [hez]
  have hw1 : -r ≤ w.fst := by
    have := WithLp.norm_fst_le (x := w)
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le w.fst]
  have hw2 : ‖w.snd‖ ≤ r := (WithLp.norm_snd_le (x := w)).trans hwr
  have hLip : φ (e z).snd ≤ φ (e x).snd + L * r := by
    have h' := h.lipschitzWith.dist_le_mul (e z).snd (e x).snd
    rw [Real.dist_eq, hsnd, dist_eq_norm, add_sub_cancel_left] at h'
    have hL : (L : ℝ) * ‖w.snd‖ ≤ L * r := mul_le_mul_of_nonneg_left hw2 L.coe_nonneg
    rw [hsnd]
    linarith [le_abs_self (φ ((e x).snd + w.snd) - φ (e x).snd)]
  rw [hfst]
  linarith

end Set
