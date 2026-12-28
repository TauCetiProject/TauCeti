/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.SierpinskiGasket.LaplacianOne
import TauCeti.Examples.Analysis.SierpinskiGasket.SampledRightHandSide

/-!
# The factor `5^m` in the Laplacian on the Sierpiński gasket

The Laplacian on the gasket is the limit of the level sums `(3/2) 5^m ∑_(y ∼_m x) (u(y) - u(x))`.
This file tests the factor `5^m` on the equation `Δu = 1` with zero values at the corners
`p₀, p₁, p₂`. For a real number `a`, the level-`m` system with factor `a` asks for a function `g`
on the vertices `V_m` with `g(pᵢ) = 0` and `a ∑_(y ∼_m x) (g(y) - g(x)) = 1` at the other vertices
(`IsLevelSolution`).

With the factors `a = (3/2) 5^m` the solutions of the levels restrict to one another: they are the
restrictions of one function `u` on the gasket, with the value `-1/15` at the midpoints of the
sides. For any factor `a ≠ 0` the solution is the multiple `((3/2) 5^m / a) u` of `u`
(`isLevelSolution_iff_eqOn`), so for `m ≥ 1` its value at these midpoints is `-5^m / (10 a)`
(`IsLevelSolution.apply_midpoint`). At level `0` the midpoints are not vertices, and the system
does not determine the values there. Hence:

* the solutions of level `m ≥ 1` with factor `a` and of level `m + k` with factor `b` agree on `V_m`
  exactly when `b = 5^k a` (`IsLevelSolution.eqOn_iff`);
* with the factors `(3/2) c^m`, for `c ≥ 0`, the solutions of two different levels `m, n ≥ 1`
  agree on the vertices they share exactly when `c = 5` (`IsLevelSolution.eqOn_iff_eq_five`);
* in particular they do not agree for `c = 4` (`IsLevelSolution.not_eqOn_four`). The factor `4^m` is
  the one of the second difference quotients on the dyadic grids of an interval, whose scaling
  `1/h²` grows by `4` when the mesh `h` is halved. On the gasket it makes the values at the
  midpoints of the sides `-(1/15) (5/4)^m` for `m ≥ 1`, which tend to `-∞` as `m → ∞`
  (`IsLevelSolution.apply_midpoint_pow`, `tendsto_apply_midpoint_atBot`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.1 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eq. (9).
-/

public section

namespace TauCeti.Examples.SierpinskiGasketScalingFactor

open TauCeti SierpinskiGasket SierpinskiGasketLaplacianOne Set Filter
open SierpinskiGasketSampledRightHandSide (sideMidpoint_mem_vertices
  sideMidpoint_notMem_vertices_zero)

variable {a b c : ℝ} {m n k : ℕ} {g h : Plane → ℝ}

/-- The level-`m` system for `Δu = 1` with the factor `a`: the function `g` vanishes at the corners
and `a ∑_(y ∼_m x) (g(y) - g(x)) = 1` at every other vertex `x` of level `m`. The Laplacian on the
gasket has the factor `a = (3/2) 5^m`. -/
def IsLevelSolution (a : ℝ) (m : ℕ) (g : Plane → ℝ) : Prop :=
  (∀ i, g (corner i) = 0) ∧
    ∀ x ∈ vertices m, x ∉ vertices 0 → a * ∑ y ∈ neighbors m x, (g y - g x) = 1

/-- The defining formula of `IsLevelSolution`. -/
theorem isLevelSolution_def : IsLevelSolution a m g ↔ (∀ i, g (corner i) = 0) ∧
    ∀ x ∈ vertices m, x ∉ vertices 0 → a * ∑ y ∈ neighbors m x, (g y - g x) = 1 :=
  Iff.rfl

/-- **The solutions with an arbitrary factor.** For `a ≠ 0`, the solutions of the level-`m` system
with factor `a` are the functions equal on `V_m` to `(3/2) 5^m / a` times the solution of `Δu = 1`
with zero corner values. -/
theorem isLevelSolution_iff_eqOn (ha : a ≠ 0) :
    IsLevelSolution a m g ↔ EqOn g ((3 / 2 * 5 ^ m / a) • solution) (vertices m) := by
  have hs {x : Plane} (hx : x ∈ vertices m) (hx₀ : x ∉ vertices 0) :
      a * ∑ y ∈ neighbors m x, (((3 / 2 * 5 ^ m / a) • solution) y -
        ((3 / 2 * 5 ^ m / a) • solution) x) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
    rw [← mul_assoc, mul_div_cancel₀ _ ha, mul_sum_neighbors_solution_sub hx hx₀]
  constructor
  · rintro ⟨hg₀, hg⟩
    refine eqOn_vertices_of_levelNetwork_laplacian_mulVec_eq (fun x hx ↦ ?_) fun x hx₀ ↦ ?_
    · obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx
      simp [hg₀]
    · have h := mul_left_cancel₀ ha
        ((hg x x.property hx₀).trans (hs x.property hx₀).symm)
      rw [levelNetwork_laplacian_mulVec_eq_sum_neighbors _ x.property,
        levelNetwork_laplacian_mulVec_eq_sum_neighbors _ x.property]
      simp only [Finset.sum_sub_distrib] at h ⊢
      linear_combination -(5 / 3 : ℝ) ^ m * h
  · intro h
    refine ⟨fun i ↦ by simp [h (corner_mem_vertices m i)], fun x hx hx₀ ↦ ?_⟩
    rw [← hs hx hx₀, h hx]
    congr 1
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [h (mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hy))]

namespace IsLevelSolution

/-- From level `1` on, a system with factor `0` has no solution. -/
theorem ne_zero (hg : IsLevelSolution a m g) (hm : m ≠ 0) : a ≠ 0 := by
  rintro rfl
  simpa using hg.2 _ (monotone_vertices (Nat.one_le_iff_ne_zero.2 hm) (sideMidpoint_mem_vertices 0))
    (sideMidpoint_notMem_vertices_zero 0)

/-- From level `1` on, the solution with factor `a` has the value `-5^m / (10 a)` at the midpoints
of the sides. For `a = (3/2) 5^m` this is `-1/15`. -/
theorem apply_midpoint (hg : IsLevelSolution a m g) (hm : m ≠ 0) (i : Fin 3) :
    g (midpoint ℝ (corner (i + 1)) (corner (i + 2))) = -(5 ^ m / (10 * a)) := by
  have ha := hg.ne_zero hm
  rw [(isLevelSolution_iff_eqOn ha).1 hg
      (monotone_vertices (Nat.one_le_iff_ne_zero.2 hm) (sideMidpoint_mem_vertices i)),
    Pi.smul_apply, solution_midpoint, smul_eq_mul]
  field_simp
  norm_num

/-- From level `1` on, the solution with factor `(3/2) c^m` has the value `-(1/15) (5/c)^m` at the
midpoints of the sides. -/
theorem apply_midpoint_pow (hg : IsLevelSolution (3 / 2 * c ^ m) m g) (hm : m ≠ 0) (i : Fin 3) :
    g (midpoint ℝ (corner (i + 1)) (corner (i + 2))) = -(1 / 15 * (5 / c) ^ m) := by
  have hc := right_ne_zero_of_mul (hg.ne_zero hm)
  rw [hg.apply_midpoint hm, div_pow]
  field_simp
  norm_num

/-- **When level solutions restrict to one another.** A solution of level `m + k` with factor `b`
agrees on `V_m`, `m ≥ 1`, with a solution of level `m` with factor `a` exactly when
`b = 5^k a`. -/
theorem eqOn_iff (hh : IsLevelSolution b (m + k) h) (hg : IsLevelSolution a m g) (hm : m ≠ 0) :
    EqOn h g (vertices m) ↔ b = 5 ^ k * a := by
  have hmk : m + k ≠ 0 := by lia
  have ha := hg.ne_zero hm
  have hb := hh.ne_zero hmk
  constructor
  · intro H
    have h₀ := H (monotone_vertices (Nat.one_le_iff_ne_zero.2 hm) (sideMidpoint_mem_vertices 0))
    rw [hh.apply_midpoint hmk, hg.apply_midpoint hm, pow_add] at h₀
    field_simp at h₀
    exact (neg_injective h₀).symm
  · rintro rfl x hx
    rw [(isLevelSolution_iff_eqOn hb).1 hh (monotone_vertices (Nat.le_add_right m k) hx),
      (isLevelSolution_iff_eqOn ha).1 hg hx, pow_add]
    field_simp

/-- **The factor `5^m` is forced.** With the factors `(3/2) c^m`, `c ≥ 0`, the solutions of the
levels `1 ≤ m < n` agree on `V_m` exactly when `c = 5`. -/
theorem eqOn_iff_eq_five (hh : IsLevelSolution (3 / 2 * c ^ n) n h)
    (hg : IsLevelSolution (3 / 2 * c ^ m) m g) (hc : 0 ≤ c) (hm : m ≠ 0) (hmn : m < n) :
    EqOn h g (vertices m) ↔ c = 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  rw [hh.eqOn_iff hg hm, ← pow_left_inj₀ hc (by norm_num : (0 : ℝ) ≤ 5) (by lia : k ≠ 0),
    show 3 / 2 * c ^ (m + k) = c ^ k * (3 / 2 * c ^ m) by ring]
  exact mul_left_inj' (hg.ne_zero hm)

/-- **The factor `4^m` fails.** With `4^m` in place of `5^m`, the solutions of two different levels
`1 ≤ m < n` do not agree on `V_m`. -/
theorem not_eqOn_four (hh : IsLevelSolution (3 / 2 * 4 ^ n) n h)
    (hg : IsLevelSolution (3 / 2 * 4 ^ m) m g) (hm : m ≠ 0) (hmn : m < n) :
    ¬EqOn h g (vertices m) := by
  rw [hh.eqOn_iff_eq_five hg (by norm_num) hm hmn]
  norm_num

end IsLevelSolution

/-- **A smaller factor makes the level solutions diverge.** With the factors `(3/2) c^m`,
`0 ≤ c < 5`, for instance `c = 4`, the values of the level solutions at the midpoints of the sides
tend to `-∞`. -/
theorem tendsto_apply_midpoint_atBot {g : ℕ → Plane → ℝ}
    (hg : ∀ m, IsLevelSolution (3 / 2 * c ^ m) m (g m)) (hc : 0 ≤ c) (hc₅ : c < 5) (i : Fin 3) :
    Tendsto (fun m ↦ g m (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) atTop atBot := by
  have hc₀ : 0 < c := hc.lt_of_ne' <| by
    simpa using (hg 1).ne_zero one_ne_zero
  have h := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc₀).2 hc₅)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 15)
  refine (tendsto_neg_atTop_atBot.comp h).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  exact ((hg m).apply_midpoint_pow hm i).symm

end TauCeti.Examples.SierpinskiGasketScalingFactor
