/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# The segment condition in a Lipschitz chart

Inside the cylinder of a boundary chart, `Ω` is the region above the graph of an `L`-Lipschitz
function. Translating a point of `Ω` upwards by `s` therefore leaves room for a ball of radius
`s / (L + 1)` around the translated point: the part of this ball in the cylinder lies in `Ω`
(`Set.IsLipschitzChart.mem_of_dist_add_smul_le`). A function on `Ω`, translated by `s` along the
chart normal and mollified at a radius `r` with `(L + 1) r ≤ s`, is thus smooth up to the boundary
near the centre of the chart, and its values only see `Ω`. Near a given point of the cylinder there
are such translations and bumps with radii tending to zero
(`Set.IsLipschitzChart.exists_opens_exists_seq_closedBall_add_subset`).

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., §4.7 and Theorem 3.22.
-/

public section

namespace Set

open Filter Metric TauCeti TopologicalSpace
open scoped NNReal Topology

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

/-- **Shifts that move a bump ball into `Ω`.** Near a point `x₀` of the cylinder of a Lipschitz
chart there are bumps `ψ k` with radii tending to zero and vectors `v k → 0` such that, for every
`x ∈ Ω` near `x₀`, the ball of radius `(ψ k).rOut` around `x + v k` lies in `Ω`. -/
theorem IsLipschitzChart.exists_opens_exists_seq_closedBall_add_subset
    (h : Omega.IsLipschitzChart e φ L a b) {x₀ : F} (hx₀ : e x₀ ∈ normalCylinder a b) :
    ∃ (N : Opens F) (ψ : ℕ → ContDiffBump (0 : F)) (v : ℕ → F), x₀ ∈ N ∧
      Tendsto (fun k => (ψ k).rOut) atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      ∀ k, ∀ x ∈ Omega ∩ N, closedBall (x + v k) (ψ k).rOut ⊆ Omega := by
  obtain ⟨ρ, hρ, hρC⟩ := Metric.isOpen_iff.1
    ((isOpen_normalCylinder a b).preimage e.continuous) x₀ hx₀
  set n : F := e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
  have hn : ‖n‖ = 1 := by simp [n]
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hR : 0 < ρ / 4 / (L + 1) := by positivity
  set ψ : ℕ → ContDiffBump (0 : F) := ContDiffBump.shrinking hR
  have hψ0 : Tendsto (fun k => (ψ k).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hR
  -- The shift is `s k = (L + 1) (ψ k).rOut ≤ ρ / 4` along the normal.
  set s : ℕ → ℝ := fun k => (L + 1) * (ψ k).rOut
  have hs0 : ∀ k, 0 ≤ s k := fun k => mul_nonneg hL.le (ψ k).rOut_pos.le
  have hs : ∀ k, s k ≤ ρ / 4 := fun k =>
    (mul_le_mul_of_nonneg_left (ContDiffBump.rOut_shrinking_le hR k) hL.le).trans_eq
      (mul_div_cancel₀ _ hL.ne')
  have hrs : ∀ k, (ψ k).rOut ≤ s k := fun k =>
    le_mul_of_one_le_left (ψ k).rOut_pos.le (by linarith [L.coe_nonneg])
  refine ⟨⟨ball x₀ (ρ / 2), isOpen_ball⟩, ψ, fun k => s k • n, mem_ball_self (by positivity), hψ0,
    by simpa using (hψ0.const_mul ((L : ℝ) + 1)).smul_const n, fun k x hx z hz => ?_⟩
  have hxN : dist x x₀ < ρ / 2 := hx.2
  have hshift : dist (x + s k • n) x = s k := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_of_nonneg (hs0 k)]
  rw [mem_closedBall] at hz
  refine h.mem_of_dist_add_smul_le hx.1 (hρC (mem_ball.2 (by linarith))) (hρC (mem_ball.2 ?_))
    le_rfl hz
  linarith [dist_triangle z (x + s k • n) x₀, dist_triangle (x + s k • n) x x₀, hs k, hrs k]

end Set
