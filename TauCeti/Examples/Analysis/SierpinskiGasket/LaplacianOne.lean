/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Harmonic
public import TauCeti.Analysis.SierpinskiGasket.Laplacian
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
import TauCeti.Analysis.SierpinskiGasket.Holder
import TauCeti.Analysis.SierpinskiGasket.LevelForm
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Topology.MetricSpace.Holder

/-!
# The solution of `Δu = 1` on the Sierpiński gasket

The function `solution` satisfies `Δu = 1` on the Sierpiński gasket and vanishes at the corners
`p₀, p₁, p₂` (`isLaplacianOn_solution`). It is explicit. On a cell `F_w` of level `m`, its value at
the image of the midpoint `qᵢ` of the side opposite `pᵢ` is the one given by the `(2/5, 2/5, 1/5)`
rule, which harmonic functions follow, lowered by `(1/3) (1/5)^(m+1)`
(`solution_wordMap_midpoint`). The values at the midpoints of the three sides are therefore `-1/15`
(`solution_midpoint`), and the solution is negative at every vertex other than the corners
(`solution_neg`).

* *The level equations are exact.* For this function the sums `(3/2) 5^m ∑_(y ∼_m x) (u(y) - u(x))`,
  whose limit defines the Laplacian, equal `1` at every vertex outside the corners and at every
  level (`mul_sum_neighbors_solution_sub`). Lowering the rule by `t` at the new vertices of level
  `m + 1` changes the level Laplacian at an old vertex by `t (5/3)^(m+1)` for each of its four
  neighbours, all of them new, and gives it the value `-2 t (5/3)^(m+1)` at a new vertex, which
  has two old and two new neighbours; the two agree with the equations exactly for the `t` above.
* *The level solutions restrict to one another.* The level-`m` system with zero corner values has
  one solution, the restriction of `solution` to `V_m` (`eq_solution_of_mul_sum_eq_one`), so its
  value at the midpoints of the sides is `-1/15` for every `m ≥ 1`.
* *Normal derivatives.* With `L_m` the Laplacian of the level network, `(L_m u)(pᵢ)` is
  `1/3 - (1/3)^(m+1)`, that is `0, 2/9, 8/27, 26/81, …`
  (`levelNetwork_laplacian_mulVec_solution_cornerVertex`), which converges to `1/3`. The three
  limits add up to `1`, the integral of `Δu = 1` over the gasket for its self-similar probability
  measure, in accordance with the Gauss–Green formula. This is where the factor `3/2` in the
  Laplacian shows: with the factor `1` instead, the solution and its normal derivatives would be
  multiplied by `3/2`.
* *The solution is not harmonic* (`not_isHarmonic_solution`): at `qᵢ` its level-`1` differences sum
  to `2/15` (`sum_neighbors_one_solution_sub`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definitions 6.1 and 6.2, Theorems 6.5 and 6.9.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (9) and (10).
-/

public section

noncomputable section

namespace TauCeti.Examples.SierpinskiGasketLaplacianOne

open TauCeti SierpinskiGasket Set Filter Topology
open scoped Matrix NNReal

/-! ### Construction -/

/-- The solution of level `m`: zero on the corners, and at each later level the
`(2/5, 2/5, 1/5)` rule lowered by `(1/3) (1/5)^(m+1)` at the new vertices. -/
private def levelSolution : ℕ → Plane → ℝ
  | 0 => 0
  | m + 1 => ruleExtension m (levelSolution m) -
      (vertices m : Set Plane)ᶜ.indicator fun _ ↦ 1 / 3 * (1 / 5) ^ (m + 1)

private theorem eqOn_levelSolution_of_le {m n : ℕ} (hmn : m ≤ n) :
    EqOn (levelSolution n) (levelSolution m) (vertices m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun _ _ ↦ rfl
  | succ n hmn ih =>
    intro x hx
    have hx' := monotone_vertices hmn hx
    simp [levelSolution, eqOn_ruleExtension n _ hx', hx', ih hx]

open Classical in
/-- The common value of the level solutions at a vertex, and `0` off the vertices. -/
private def vertexSolution (x : Plane) : ℝ :=
  if h : ∃ m, x ∈ vertices m then levelSolution (Nat.find h) x else 0

private theorem eqOn_vertexSolution (m : ℕ) :
    EqOn vertexSolution (levelSolution m) (vertices m) := by
  classical
  intro x hx
  have h : ∃ m, x ∈ vertices m := ⟨m, hx⟩
  rw [vertexSolution, dite_eq_left h]
  exact (eqOn_levelSolution_of_le (Nat.find_min' h hx) (Nat.find_spec h)).symm

private theorem vertexSolution_corner (i : Fin 3) : vertexSolution (corner i) = 0 := by
  rw [eqOn_vertexSolution 0 (corner_mem_vertices 0 i), levelSolution, Pi.zero_apply]

private theorem vertexSolution_wordMap_midpoint (w : List (Fin 3)) (i : Fin 3) :
    vertexSolution (sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (vertexSolution (sierpinskiIFS.wordMap w (corner (i + 1))) +
        vertexSolution (sierpinskiIFS.wordMap w (corner (i + 2)))) +
      1 / 5 * vertexSolution (sierpinskiIFS.wordMap w (corner i)) -
      1 / 3 * (1 / 5) ^ (w.length + 1) := by
  obtain ⟨m, w, rfl⟩ : ∃ (m : ℕ) (v : Fin m → Fin 3), w = List.ofFn v :=
    ⟨w.length, w.get, (List.ofFn_get w).symm⟩
  have hc (j : Fin 3) := eqOn_vertexSolution m (mem_vertices.2 ⟨w, j, rfl⟩)
  rw [eqOn_vertexSolution (m + 1) (wordMap_midpoint_mem_vertices_succ w i), hc, hc, hc]
  simp [levelSolution, wordMap_midpoint_notMem_vertices w i]

/-! ### Continuity -/

/-- The values of the vertex solution at the corners of the subcell `Fₐ` of a cell: the rule,
lowered at the two new vertices. -/
private theorem vertexSolution_wordMap_append_corner (w : List (Fin 3)) (a j : Fin 3) :
    vertexSolution (sierpinskiIFS.wordMap (w ++ [a]) (corner j)) =
      if j = a then vertexSolution (sierpinskiIFS.wordMap w (corner a)) else
        (∑ l, vertexSolution (sierpinskiIFS.wordMap w (corner l)) +
          vertexSolution (sierpinskiIFS.wordMap w (corner a)) +
          vertexSolution (sierpinskiIFS.wordMap w (corner j))) / 5 -
            1 / 3 * (1 / 5) ^ (w.length + 1) := by
  simp only [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply, id_eq,
    sierpinskiIFS_apply, cellMap_apply]
  split_ifs with hj
  · rw [hj, midpoint_self]
  · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :
        ∃ i, (a = i + 1 ∧ j = i + 2) ∨ (a = i + 2 ∧ j = i + 1) := by
      revert a j
      decide
    · rw [vertexSolution_wordMap_midpoint,
        ← Equiv.sum_comp (Equiv.addLeft i) fun l ↦
          vertexSolution (sierpinskiIFS.wordMap w (corner l))]
      simp [Fin.sum_univ_three]
      ring
    · rw [midpoint_comm, vertexSolution_wordMap_midpoint,
        ← Equiv.sum_comp (Equiv.addLeft i) fun l ↦
          vertexSolution (sierpinskiIFS.wordMap w (corner l))]
      simp [Fin.sum_univ_three]
      ring

/-- One step of the rule lowered by `t` turns an oscillation `D` into at most `(3/5) D + t`. -/
private theorem abs_sub_le_of_rule {x : Fin 3 → ℝ} {D t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i j, |x i - x j| ≤ D) (a i j : Fin 3) :
    |(if i = a then x a else (∑ l, x l + x a + x i) / 5 - t) -
        (if j = a then x a else (∑ l, x l + x a + x j) / 5 - t)| ≤ 3 / 5 * D + t := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hx 0 0)
  -- The deviation of a new value from the value kept at the corner `a`.
  have key (k : Fin 3) : |x a - (∑ l, x l + x a + x k) / 5| ≤ 3 / 5 * D := by
    have h₁ := abs_le.1 (hx a (a + 1))
    have h₂ := abs_le.1 (hx a (a + 2))
    have h₃ := abs_le.1 (hx a k)
    have hs : ∑ l, x l = x a + x (a + 1) + x (a + 2) := by
      rw [← Equiv.sum_comp (Equiv.addLeft a) x]
      simp [Fin.sum_univ_three]
    rw [hs, abs_le]
    constructor <;> linarith
  have hi := abs_le.1 (key i)
  have hj := abs_le.1 (key j)
  have hij := abs_le.1 (hx i j)
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- The values at the corners of a cell of level `m` differ by at most
`(1/6) ((3/5)^m - (1/5)^m)`. -/
private theorem abs_vertexSolution_wordMap_corner_sub_le (w : List (Fin 3)) (i j : Fin 3) :
    |vertexSolution (sierpinskiIFS.wordMap w (corner i)) -
        vertexSolution (sierpinskiIFS.wordMap w (corner j))| ≤
      1 / 6 * ((3 / 5) ^ w.length - (1 / 5) ^ w.length) := by
  induction w using List.reverseRecOn generalizing i j with
  | nil => simp [IFS.wordMap_nil, vertexSolution_corner]
  | append_singleton w a ih =>
    rw [vertexSolution_wordMap_append_corner, vertexSolution_wordMap_append_corner]
    refine (abs_sub_le_of_rule (by positivity) ih a i j).trans_eq ?_
    rw [List.length_append, List.length_singleton]
    ring

/-- The vertex solution is Hölder continuous on the vertices with the exponent
`log (5/3) / log 2` of harmonic functions. -/
private theorem abs_vertexSolution_sub_le {x y : Plane} (hx : x ∈ vertexSet)
    (hy : y ∈ vertexSet) :
    |vertexSolution x - vertexSolution y| ≤
      5 / 3 * (4 / √3) ^ (Real.log (5 / 3) / Real.log 2) *
        dist x y ^ (Real.log (5 / 3) / Real.log 2) := by
  have htri : ∀ x ∈ vertexSet, ∀ y ∈ vertexSet, ∀ z ∈ vertexSet,
      |vertexSolution x - vertexSolution y| ≤
        |vertexSolution x - vertexSolution z| + |vertexSolution z - vertexSolution y| :=
    fun _ _ _ _ _ _ ↦ abs_sub_le _ _ _
  have hcorner (w : List (Fin 3)) (i j : Fin 3) :
      |vertexSolution (sierpinskiIFS.wordMap w (corner i)) -
        vertexSolution (sierpinskiIFS.wordMap w (corner j))| ≤ 1 / 6 * (3 / 5) ^ w.length := by
    have : (0 : ℝ) < (1 / 5) ^ w.length := by positivity
    linarith [abs_vertexSolution_wordMap_corner_sub_le w i j]
  have hT : vertexSet ⊆ convexHull ℝ (range corner) := fun z hz ↦ by
    obtain ⟨m, hm⟩ := mem_vertexSet.1 hz
    exact mem_convexHull_of_mem_vertices hm
  have h := le_mul_dist_rpow_log_div_log_of_cell_bound (C := 5 / 6) hT subset_rfl
    (fun z hz m ↦ exists_mem_wordMap_image_vertexSet hz m) htri (fun w a _ ha b _ hb ↦ ?_) hx hy
  · convert h using 3
    norm_num
  · convert le_two_mul_mul_pow_div_one_sub_of_corner_bound (by norm_num) htri hcorner ha hb using 1
    ring

/-- The solution of `Δu = 1` on the Sierpiński gasket with the value `0` at the three corners. It
is determined on the vertices by `solution_corner` and `solution_wordMap_midpoint`, and is extended
to the gasket by limits along the vertices. -/
def solution : Plane → ℝ :=
  extendFrom vertexSet vertexSolution

private theorem solution_extends :
    EqOn solution vertexSolution vertexSet ∧ ContinuousOn solution (closure vertexSet) := by
  have hβ : 0 < Real.log (5 / 3) / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have h : HolderOnWith (5 / 3 * (4 / √3) ^ (Real.log (5 / 3) / Real.log 2)).toNNReal
      (Real.log (5 / 3) / Real.log 2).toNNReal vertexSolution vertexSet := by
    refine .of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hβ.le]
    exact abs_vertexSolution_sub_le hx hy
  have h' := h.extendFrom_closure (Real.toNNReal_pos.2 hβ)
  exact ⟨h'.1, h'.2.continuousOn (Real.toNNReal_pos.2 hβ)⟩

/-- The solution vanishes at the corners. -/
@[simp]
theorem solution_corner (i : Fin 3) : solution (corner i) = 0 := by
  rw [solution_extends.1 (vertices_subset_vertexSet 0 (corner_mem_vertices 0 i)),
    vertexSolution_corner]

/-- **The values of the solution.** At the image `F_w(qᵢ)` of the midpoint of the side opposite the
corner `pᵢ`, under a word `w` of length `m`, the solution is `(1/3) (1/5)^(m+1)` less than the
value given by the `(2/5, 2/5, 1/5)` rule of harmonic functions. -/
theorem solution_wordMap_midpoint (w : List (Fin 3)) (i : Fin 3) :
    solution (sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (solution (sierpinskiIFS.wordMap w (corner (i + 1))) +
        solution (sierpinskiIFS.wordMap w (corner (i + 2)))) +
      1 / 5 * solution (sierpinskiIFS.wordMap w (corner i)) -
      1 / 3 * (1 / 5) ^ (w.length + 1) := by
  have hc (j : Fin 3) := solution_extends.1 (wordMap_corner_mem_vertexSet w j)
  rw [solution_extends.1 (wordMap_midpoint_mem_vertexSet w _ _), hc, hc, hc,
    vertexSolution_wordMap_midpoint]

/-- **The solution at the midpoints of the sides** is `-1/15`. -/
theorem solution_midpoint (i : Fin 3) :
    solution (midpoint ℝ (corner (i + 1)) (corner (i + 2))) = -1 / 15 := by
  have h := solution_wordMap_midpoint [] i
  simp only [IFS.wordMap_nil, id_eq, solution_corner, List.length_nil] at h
  rw [h]
  norm_num

/-- The solution is continuous on the gasket. -/
theorem continuousOn_solution {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) :
    ContinuousOn solution K :=
  closure_vertexSet hK ▸ solution_extends.2

/-- The solution is negative at every vertex other than the corners. -/
theorem solution_neg {x : Plane} (hx : x ∈ vertexSet) (hx₀ : x ∉ vertices 0) :
    solution x < 0 := by
  obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
  clear hx
  induction m generalizing x with
  | zero => exact absurd hm hx₀
  | succ m ih =>
    obtain hm | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hm
    · exact ih hx₀ hm
    · have hc (j : Fin 3) : solution (sierpinskiIFS.wordMap (List.ofFn w) (corner j)) ≤ 0 := by
        by_cases h : sierpinskiIFS.wordMap (List.ofFn w) (corner j) ∈ vertices 0
        · obtain ⟨k, hk⟩ := mem_vertices_zero.1 h
          rw [← hk, solution_corner]
        · exact (ih h (mem_vertices.2 ⟨w, j, rfl⟩)).le
      rw [solution_wordMap_midpoint]
      have hp : (0 : ℝ) < (1 / 5) ^ ((List.ofFn w).length + 1) := by positivity
      linarith [hc i, hc (i + 1), hc (i + 2)]

/-! ### The level Laplacians -/

section Defect

/- Throughout this section the values of `v` at the new vertices of level `m + 1` are less by `t`
than those given by the `(2/5, 2/5, 1/5)` rule. -/
variable {m : ℕ} {v : Plane → ℝ} {t : ℝ}
  (hv : ∀ (w : Fin m → Fin 3) (i : Fin 3),
    v (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (v (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
        v (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
      1 / 5 * v (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) - t)

/-- The rule extension of `v` from level `m` has the same energy at levels `m` and `m + 1`; by
`energy_succ_eq_iff` this says that it follows the rule between these levels. -/
private theorem energy_succ_ruleExtension_self (m : ℕ) (v : Plane → ℝ) :
    energy (m + 1) (ruleExtension m v) = energy m (ruleExtension m v) :=
  (energy_succ_ruleExtension m v).trans (energy_congr (eqOn_ruleExtension m v).symm)

include hv

/-- At a new vertex `v` is less by `t` than its rule extension. -/
private theorem ruleExtension_sub_eq {x : Plane} (hx : x ∈ vertices (m + 1))
    (hx' : x ∉ vertices m) : v x = ruleExtension m v x - t := by
  obtain h | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hx
  · exact absurd h hx'
  · rw [hv, ruleExtension_wordMap_midpoint]

/-- At an old vertex the defect `t` adds `t (5/3)^(m+1)` to the Laplacian for each neighbour. -/
private theorem laplacian_succ_of_mem {x : Plane} (hx : x ∈ vertices m) :
    ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y) ⟨x, vertices_subset_vertices_succ m hx⟩ =
      ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) ⟨x, hx⟩ +
        t * (5 / 3) ^ (m + 1) * (neighbors (m + 1) x).card := by
  have h := levelNetwork_laplacian_mulVec_succ_of_rule_of_mem
    ((energy_succ_eq_iff m _).1 (energy_succ_ruleExtension_self m v)) hx
  have hR : (fun y : ↥(vertices m) ↦ ruleExtension m v y) = fun y : ↥(vertices m) ↦ v y :=
    funext fun y ↦ eqOn_ruleExtension m v y.property
  rw [hR] at h
  rw [← h, levelNetwork_laplacian_mulVec_eq_sum_neighbors,
    levelNetwork_laplacian_mulVec_eq_sum_neighbors, eqOn_ruleExtension m v hx,
    Finset.sum_congr rfl fun y hy ↦ by
      rw [ruleExtension_sub_eq hv (mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hy))
        (Finset.disjoint_left.1 (disjoint_neighbors_succ_vertices hx) hy), ← sub_add],
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- At a new vertex, which has two old and two new neighbours, the Laplacian is
`-2 t (5/3)^(m+1)`. -/
private theorem laplacian_succ_of_notMem {x : Plane} (hx : x ∈ vertices (m + 1))
    (hx' : x ∉ vertices m) :
    ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y) ⟨x, hx⟩ = -(2 * t * (5 / 3) ^ (m + 1)) := by
  classical
  have h := levelNetwork_laplacian_mulVec_succ_of_rule_of_notMem
    ((energy_succ_eq_iff m _).1 (energy_succ_ruleExtension_self m v)) hx hx'
  rw [levelNetwork_laplacian_mulVec_eq_sum_neighbors, mul_eq_zero,
    or_iff_right (by positivity)] at h
  -- At the old neighbours `v` agrees with its rule extension, at the new ones the defects cancel.
  have hsum : ∀ y ∈ neighbors (m + 1) x, v x - v y =
      ruleExtension m v x - ruleExtension m v y - if y ∈ vertices m then t else 0 := by
    intro y hy
    rw [ruleExtension_sub_eq hv hx hx']
    split_ifs with h
    · rw [eqOn_ruleExtension m v h]
      ring
    · rw [ruleExtension_sub_eq hv (mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hy)) h]
      ring
  rw [levelNetwork_laplacian_mulVec_eq_sum_neighbors, Finset.sum_congr rfl hsum,
    Finset.sum_sub_distrib, h, ← Finset.sum_filter, Finset.sum_const,
    card_filter_neighbors_succ_mem_vertices hx hx', nsmul_eq_mul]
  push_cast
  ring

end Defect

/-- **The level Laplacians at the corners.** `(L_m u)(pᵢ) = 1/3 - (1/3)^(m+1)`: the values are
`0, 2/9, 8/27, 26/81, …`. -/
theorem levelNetwork_laplacian_mulVec_solution_cornerVertex (m : ℕ) (i : Fin 3) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ solution y) (cornerVertex m i) =
      1 / 3 - (1 / 3) ^ (m + 1) := by
  induction m with
  | zero =>
    have h : (fun y : ↥(vertices 0) ↦ solution y) = 0 := by
      funext y
      obtain ⟨j, hj⟩ := mem_vertices_zero.1 y.property
      rw [← hj, solution_corner, Pi.zero_apply]
    rw [h, Matrix.mulVec_zero]
    norm_num
  | succ m ih =>
    have hv (w : Fin m → Fin 3) (i : Fin 3) := solution_wordMap_midpoint (List.ofFn w) i
    simp only [List.length_ofFn] at hv
    have h := laplacian_succ_of_mem hv (corner_mem_vertices m i)
    rw [card_neighbors_corner] at h
    have hi (n : ℕ) : cornerVertex n i = ⟨corner i, corner_mem_vertices n i⟩ :=
      Subtype.ext (coe_cornerVertex n i)
    rw [hi] at ih ⊢
    rw [h, ih]
    have : (1 / 5 : ℝ) ^ (m + 1) * (5 / 3) ^ (m + 1) = (1 / 3) ^ (m + 1) := by
      rw [← mul_pow]
      norm_num
    rw [pow_succ _ (m + 1)]
    push_cast
    linear_combination 2 / 3 * this

/-- **The level equations.** At every vertex of level `m` outside the corners the solution has
level Laplacian `-(2/3) (1/3)^m`. -/
theorem levelNetwork_laplacian_mulVec_solution {m : ℕ} {x : Plane} (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ solution y) ⟨x, hx⟩ = -(2 / 3 * (1 / 3) ^ m) := by
  induction m with
  | zero => exact absurd hx hx₀
  | succ m ih =>
    have hv (w : Fin m → Fin 3) (i : Fin 3) := solution_wordMap_midpoint (List.ofFn w) i
    simp only [List.length_ofFn] at hv
    have this : (1 / 5 : ℝ) ^ (m + 1) * (5 / 3) ^ (m + 1) = (1 / 3) ^ (m + 1) := by
      rw [← mul_pow]
      norm_num
    by_cases hx' : x ∈ vertices m
    · rw [laplacian_succ_of_mem hv hx', ih hx',
        card_neighbors_of_notMem_vertices_zero hx hx₀]
      rw [pow_succ (1 / 3 : ℝ)] at this ⊢
      push_cast
      linear_combination 4 / 3 * this
    · rw [laplacian_succ_of_notMem hv hx hx']
      linear_combination -(2 / 3) * this

/-- **The level equations as sums over neighbours.** At every vertex `x` of level `m` outside the
corners, `(3/2) 5^m ∑_(y ∼_m x) (u(y) - u(x)) = 1` exactly, with no error term. -/
theorem mul_sum_neighbors_solution_sub {m : ℕ} {x : Plane} (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0) :
    3 / 2 * 5 ^ m * ∑ y ∈ neighbors m x, (solution y - solution x) = 1 := by
  have h := levelNetwork_laplacian_mulVec_solution hx hx₀
  rw [levelNetwork_laplacian_mulVec_eq_sum_neighbors] at h
  have h₁ : ∑ y ∈ neighbors m x, (solution y - solution x) =
      -∑ y ∈ neighbors m x, (solution x - solution y) := by
    simp
  have h₂ : (5 : ℝ) ^ m = 3 ^ m * (5 / 3) ^ m := by
    rw [← mul_pow]
    norm_num
  have h₃ : (3 : ℝ) ^ m * (1 / 3) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  rw [h₁, h₂]
  linear_combination -(3 / 2 * 3 ^ m) * h + h₃

/-- **The solution solves `Δu = 1`** on the Sierpiński gasket. -/
theorem isLaplacianOn_solution {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) :
    IsLaplacianOn K solution 1 := by
  refine isLaplacianOn_def.2 ⟨continuousOn_solution hK, continuousOn_const,
    fun ε hε ↦ ⟨0, fun m _ x hx ↦ ?_⟩⟩
  have h₃ : (3 : ℝ) ^ m * (1 / 3) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  rw [levelNetwork_laplacian_mulVec_solution x.property hx, Pi.one_apply,
    show -(3 / 2 * 3 ^ m) * -(2 / 3 * (1 / 3) ^ m) - (1 : ℝ) = 0 by linear_combination h₃, abs_zero]
  exact hε.le

/-- **The level solutions restrict to one another.** For every `m`, the only function `g` on `V_m`
vanishing at the corners with `(3/2) 5^m ∑_(y ∼_m x) (g(y) - g(x)) = 1` at the other vertices is the
restriction of `solution` to `V_m`. In particular `g(qᵢ) = -1/15` for every `m ≥ 1`
(`solution_midpoint`). -/
theorem eq_solution_of_mul_sum_eq_one {m : ℕ} {g : ↥(vertices m) → ℝ}
    (hg₀ : ∀ i, g (cornerVertex m i) = 0)
    (hg : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      3 / 2 * 5 ^ m * ∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, (g y - g x) = 1) :
    g = fun x : ↥(vertices m) ↦ solution x := by
  refine (existsUnique_levelNetwork_laplacian_mulVec_eq m (fun _ ↦ 0)
    fun _ ↦ -(2 / 3 * (1 / 3) ^ m)).unique ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    ⟨fun x hx ↦ ?_, fun x hx ↦ levelNetwork_laplacian_mulVec_solution x.property hx⟩
  · obtain ⟨i, rfl⟩ := exists_cornerVertex_eq_iff.2 hx
    exact hg₀ i
  · have h := hg x hx
    rw [← neg_neg (∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, (g y - g x)),
      ← Finset.sum_neg_distrib] at h
    simp only [neg_sub] at h
    rw [levelNetwork_laplacian_mulVec_apply]
    have h₅ : (5 / 3 : ℝ) ^ m = 5 ^ m * (1 / 3) ^ m := by
      rw [← mul_pow]
      norm_num
    rw [h₅]
    linear_combination -(2 / 3 * (1 / 3) ^ m) * h
  · obtain ⟨i, hi⟩ := mem_vertices_zero.1 hx
    rw [← hi, solution_corner]

/-- **The normal derivatives of the solution** at the corners are `1/3`: the level values
`(5/3)^m ∑_(y ∼_m pᵢ) (u(pᵢ) - u(y))` converge to `1/3`. Their sum over the corners is `1`, the
mass of the gasket, as the Gauss–Green formula requires. -/
theorem tendsto_levelNetwork_laplacian_mulVec_solution_cornerVertex (i : Fin 3) :
    Tendsto (fun m ↦ ((levelNetwork m).laplacian *ᵥ fun y ↦ solution y) (cornerVertex m i)) atTop
      (𝓝 (1 / 3)) := by
  simp only [levelNetwork_laplacian_mulVec_solution_cornerVertex]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  rw [show 𝓝 (1 / 3 : ℝ) = 𝓝 (1 / 3 - 0) by rw [sub_zero]]
  exact h.const_sub (1 / 3)

/-- At the midpoint `qᵢ` of a side the level-`1` differences of the solution sum to `2/15`. -/
theorem sum_neighbors_one_solution_sub (i : Fin 3) :
    ∑ y ∈ neighbors 1 (midpoint ℝ (corner (i + 1)) (corner (i + 2))),
      (solution y - solution (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) = 2 / 15 := by
  have hx := wordMap_midpoint_mem_vertices_succ (Fin.elim0 : Fin 0 → Fin 3) i
  have hx₀ := wordMap_midpoint_notMem_vertices (Fin.elim0 : Fin 0 → Fin 3) i
  simp only [List.ofFn_zero, IFS.wordMap_nil, id_eq] at hx hx₀
  linarith [mul_sum_neighbors_solution_sub hx hx₀]

/-- The solution is not harmonic. -/
theorem not_isHarmonic_solution : ¬IsHarmonic solution := by
  intro h
  have hx := wordMap_midpoint_mem_vertices_succ (Fin.elim0 : Fin 0 → Fin 3) 0
  have hx₀ := wordMap_midpoint_notMem_vertices (Fin.elim0 : Fin 0 → Fin 3) 0
  have h' := (levelNetwork 1).harmonicAt_iff_laplacian_mulVec_apply_eq_zero.1
    (isHarmonic_def.1 h 1 ⟨_, hx⟩ hx₀)
  rw [levelNetwork_laplacian_mulVec_solution hx hx₀] at h'
  norm_num at h'

end TauCeti.Examples.SierpinskiGasketLaplacianOne
