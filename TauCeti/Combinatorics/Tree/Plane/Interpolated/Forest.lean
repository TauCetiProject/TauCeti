/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WalkRecords
public import TauCeti.Topology.ContinuousMap.RunningInf

/-!
# The interpolated walk and height process of a forest

An offspring sequence `x : ℕ → ℕ` codes a forest of plane trees, with walk `S = forestWalk x`,
running minimum `I = forestWalkInf x` and height process `H = forestHeight x`. This file compares
continuous paths obtained from these sequences by linear interpolation on `[0, 1]`.

* `TauCeti.dist_runningInf_interpolate_forestWalk_le`: the running infimum of the interpolated walk
  is close to the interpolation of `I`, because `S` goes down by at most `1` at each step.
* `TauCeti.dist_interpolate_forestHeight_le`: if `H` is close to `(2 / s²) (S - I)` at the vertices
  `k ≤ n`, the interpolation of `H / √n` is close to `2 / s` times the height of the interpolation
  of `S / (s √n)` above its running infimum.

For independent offspring numbers of mean `1` and variance `s² ∈ (0, ∞)`, the hypothesis of the
second statement holds with high probability at the scale `√n`, and the statement gives the limit in
distribution of the interpolated height process from the one of the walk.
-/

public section

open unitInterval

namespace TauCeti

/-- The walk of a forest goes down by at most `1` at each step. So the running infimum of the walk
divided by `c ≥ 0` and interpolated is at uniform distance at most `1 / c` from the interpolation of
the running minimum of the walk divided by `c`. For `c = 0` both paths are `0`, as division by `0`
gives `0`. -/
theorem dist_runningInf_interpolate_forestWalk_le {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (x : ℕ → ℕ) :
    dist (interpolate n fun k ↦ (forestWalk x k : ℝ) / c).runningInf
      (interpolate n fun k ↦ (forestWalkInf x k : ℝ) / c) ≤ 1 / c := by
  have hinf (k : ℕ) : (forestWalkInf x k : ℝ) / c =
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun j ↦ (forestWalk x j : ℝ) / c := by
    rw [intCast_forestWalkInf]
    exact Finset.apply_inf'_eq_inf'_comp _ (· / c) fun a b ↦ (min_div_div_right hc a b).symm
  simp only [hinf]
  refine dist_runningInf_interpolate_le (by positivity) fun k _ ↦ ?_
  rw [← sub_div, forestWalk_succ]
  gcongr
  push_cast
  linarith [(x k).cast_nonneg (α := ℝ)]

/-- **From the walk to the height process, for one forest.** Let `s ≥ 0` and `n ≥ 1`. If the height
of each vertex `k ≤ n` differs from `2 / s²` times the height of the walk above its running minimum
by at most `M √n`, the interpolated height process divided by `√n` is at uniform distance at most
`M + 2 / (s² √n)` from `2 / s` times the height above its running infimum of the interpolated walk
divided by `s √n`. For `s = 0` the quotients by `s` are `0`. -/
theorem dist_interpolate_forestHeight_le {s M : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n)
    {x : ℕ → ℕ} (h : ∀ k ≤ n,
      |(forestHeight x k : ℝ) - 2 / s ^ 2 * (forestWalk x k - forestWalkInf x k)| ≤ M * √n) :
    let W : C(I, ℝ) := interpolate n fun k ↦ (forestWalk x k : ℝ) / (s * √n)
    dist (interpolate n fun k ↦ (forestHeight x k : ℝ) / √n) ((2 / s) • (W - W.runningInf)) ≤
      M + 2 / (s ^ 2 * √n) := by
  intro W
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let J : C(I, ℝ) := interpolate n fun k ↦ (forestWalkInf x k : ℝ) / (s * √n)
  have hJ : dist W.runningInf J ≤ 1 / (s * √n) :=
    dist_runningInf_interpolate_forestWalk_le (by positivity) n x
  have hH : dist (interpolate n fun k ↦ (forestHeight x k : ℝ) / √n) ((2 / s) • (W - J)) ≤ M := by
    have heq : (interpolate n fun k ↦ (forestHeight x k : ℝ) / √n) - (2 / s) • (W - J) =
        interpolate n fun k ↦
          ((forestHeight x k : ℝ) - 2 / s ^ 2 * (forestWalk x k - forestWalkInf x k)) / √n := by
      rw [← interpolate_sub, ← interpolate_const_mul, ← interpolate_sub]
      congr 1
      funext k
      ring
    rw [dist_eq_norm, heq]
    refine norm_interpolate_le fun k hk ↦ ?_
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact h k hk
  refine (dist_triangle _ ((2 / s) • (W - J)) _).trans (add_le_add hH ?_)
  calc dist ((2 / s) • (W - J)) ((2 / s) • (W - W.runningInf))
      = 2 / s * dist W.runningInf J := by
        rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), dist_eq_norm]
    _ ≤ 2 / s * (1 / (s * √n)) := by gcongr
    _ = 2 / (s ^ 2 * √n) := by ring

end TauCeti
