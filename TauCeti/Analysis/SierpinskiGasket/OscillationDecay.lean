/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import TauCeti.Analysis.SierpinskiGasket.CellSeparation
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph

/-!
# Oscillation decay under the `(2/5, 2/5, 1/5)` rule

A function `g` on the plane *follows the rule* (`FollowsRule`) when in every cell `F_w(T)` of
every level the value of `g` at the midpoint of each side is `2/5` of the values at the two ends
of that side plus `1/5` of the value at the opposite corner. The rule constrains only the values
on the vertex set `V_*`, so whether `g` follows it depends only on `g` on `V_*`
(`FollowsRule.congr`). On `V_*` these are the functions built level by level by harmonic extension
of their corner values on the Sierpiński gasket; values off `V_*` are unconstrained.

On the cell `F_i`, the corners `pᵢ` and `midpoint(pᵢ, pⱼ)`, `j ≠ i`, of the smaller triangle carry
the values `Aᵢ a` of the rule matrix `ruleMatrix i` applied to the corner values `a` of `g`
(`FollowsRule.comp_cellMap_comp_corner`). Each `Aᵢ` has nonnegative rows summing to `1`, so it
maps a vector into the range of its entries (`ruleMatrix_mulVec_mem_Icc`), and it contracts the
oscillation `max - min` by the factor `3/5` (`sup'_sub_inf'_ruleMatrix_mulVec_le`), which is
attained (`ruleMatrix_zero_mulVec_single`). Iterating over words gives, for a function that
follows the rule:

* the maximum principle on the vertices: on `V_*`, `g` takes values between its least and its
  greatest corner value (`FollowsRule.mapsTo_vertexSet`);
* oscillation decay: on the vertices of `V_*` in a cell of level `m`, `g` oscillates by at most
  `(3/5)^m` times its oscillation on the corners of the triangle
  (`FollowsRule.abs_wordMap_sub_wordMap_le`, from the bound on the corners of the cell,
  `FollowsRule.sup'_sub_inf'_comp_wordMap_comp_corner_le`).

Combined with the separation of cells (`exists_common_corner_of_dist_lt`), two vertices at
distance less than the altitude `(√3/2) 2^(-m)` of a cell of level `m` take values differing by at
most `2 (3/5)^m` times the corner oscillation (`FollowsRule.abs_sub_le_of_dist_lt`). Hence a
function following the rule is uniformly continuous on `V_*`
(`FollowsRule.uniformContinuousOn_vertexSet`). Since `V_*` is dense in the gasket, this is the
estimate needed to extend such a function continuously from `V_*` to the gasket.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, the matrices `A_s` of (2.2), Lemma 4.6 and Theorem 4.7.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208, the
  `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti.SierpinskiGasket

/-! ### The rule matrices -/

/-- The rule matrix `Aᵢ` of the cell `Fᵢ`. Row `i` is the unit vector at `i`; a row `j ≠ i` has
the weight `2/5` at `i` and at `j` and `1/5` at the third index. Applied to the corner values of a
function following the `(2/5, 2/5, 1/5)` rule, it gives the corner values on the cell `Fᵢ`. -/
def ruleMatrix (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j l ↦
    if j = i then (if l = i then 1 else 0) else if l = i ∨ l = j then 2 / 5 else 1 / 5

/-- The entries of a rule matrix. -/
theorem ruleMatrix_apply (i j l : Fin 3) :
    ruleMatrix i j l =
      if j = i then (if l = i then 1 else 0) else if l = i ∨ l = j then 2 / 5 else 1 / 5 :=
  (rfl)

/-- The rule matrix `Aᵢ` keeps the value at the corner `i`, and at a corner `j ≠ i` it takes
`2/5` of the values at `i` and at `j` plus `1/5` of the value at the third corner, written here as
`(∑ₗ aₗ + aᵢ + aⱼ) / 5`. -/
theorem ruleMatrix_mulVec_apply (i : Fin 3) (a : Fin 3 → ℝ) (j : Fin 3) :
    (ruleMatrix i *ᵥ a) j = if j = i then a i else (∑ l, a l + a i + a j) / 5 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, ruleMatrix_apply, Fin.sum_univ_three] <;> ring

/-- Every entry of `Aᵢ a` lies between the least and the greatest entry of `a`: the rows of `Aᵢ`
are nonnegative and sum to `1`. -/
theorem ruleMatrix_mulVec_mem_Icc (i : Fin 3) (a : Fin 3 → ℝ) (j : Fin 3) :
    (ruleMatrix i *ᵥ a) j ∈
      Set.Icc (univ.inf' univ_nonempty a) (univ.sup' univ_nonempty a) := by
  have lo (l : Fin 3) : univ.inf' univ_nonempty a ≤ a l := inf'_le _ (mem_univ l)
  have hi (l : Fin 3) : a l ≤ univ.sup' univ_nonempty a := le_sup' _ (mem_univ l)
  rw [ruleMatrix_mulVec_apply, Fin.sum_univ_three]
  split_ifs
  · exact ⟨lo i, hi i⟩
  · constructor <;>
      linarith [lo 0, lo 1, lo 2, lo i, lo j, hi 0, hi 1, hi 2, hi i, hi j]

/-- **The rule contracts oscillation by `3/5`.** The oscillation `max - min` of `Aᵢ a` is at most
`3/5` times that of `a`. -/
theorem sup'_sub_inf'_ruleMatrix_mulVec_le (i : Fin 3) (a : Fin 3 → ℝ) :
    univ.sup' univ_nonempty (ruleMatrix i *ᵥ a) - univ.inf' univ_nonempty (ruleMatrix i *ᵥ a) ≤
      3 / 5 * (univ.sup' univ_nonempty a - univ.inf' univ_nonempty a) := by
  have lo (l : Fin 3) : univ.inf' univ_nonempty a ≤ a l := inf'_le _ (mem_univ l)
  have hi (l : Fin 3) : a l ≤ univ.sup' univ_nonempty a := le_sup' _ (mem_univ l)
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty (ruleMatrix i *ᵥ a)
  obtain ⟨l, -, hl⟩ := exists_mem_eq_inf' univ_nonempty (ruleMatrix i *ᵥ a)
  rw [hj, hl, ruleMatrix_mulVec_apply, ruleMatrix_mulVec_apply]
  rcases eq_or_ne j l with rfl | hjl
  · rw [sub_self]
    exact mul_nonneg (by norm_num) (by linarith [lo 0, hi 0])
  have := lo 0; have := lo 1; have := lo 2; have := hi 0; have := hi 1; have := hi 2
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_three] at hjl ⊢ <;> linarith

/-- The factor `3/5` of `sup'_sub_inf'_ruleMatrix_mulVec_le` is attained: the corner values
`(1, 0, 0)` of oscillation `1` give the corner values `(1, 2/5, 2/5)` on the cell `F₀`, of
oscillation `3/5`. -/
theorem ruleMatrix_zero_mulVec_single : ruleMatrix 0 *ᵥ Pi.single 0 1 = ![1, 2 / 5, 2 / 5] := by
  ext j
  fin_cases j <;> simp [ruleMatrix_mulVec_apply] <;> norm_num

/-! ### Functions following the rule -/

/-- A function `g` *follows the `(2/5, 2/5, 1/5)` rule* when, for every word `w` and every
corner `i`, its value at the image `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` of the midpoint of the side
opposite `pᵢ` is `2/5` of the values at the images of the two ends of that side plus `1/5` of the
value at the image of `pᵢ`. The rule constrains only the values of `g` on `V_*`; values off `V_*`
are unconstrained. -/
def FollowsRule (g : Plane → ℝ) : Prop :=
  ∀ (w : List (Fin 3)) (i : Fin 3),
    g (sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (g (sierpinskiIFS.wordMap w (corner (i + 1))) +
        g (sierpinskiIFS.wordMap w (corner (i + 2)))) +
        1 / 5 * g (sierpinskiIFS.wordMap w (corner i))

/-- The defining property of `FollowsRule`. -/
theorem followsRule_iff {g : Plane → ℝ} :
    FollowsRule g ↔ ∀ (w : List (Fin 3)) (i : Fin 3),
      g (sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
        2 / 5 * (g (sierpinskiIFS.wordMap w (corner (i + 1))) +
          g (sierpinskiIFS.wordMap w (corner (i + 2)))) +
          1 / 5 * g (sierpinskiIFS.wordMap w (corner i)) :=
  Iff.rfl

/-- Constant functions follow the rule. -/
@[simp]
theorem followsRule_const (c : ℝ) : FollowsRule fun _ ↦ c := by
  intro w i
  ring

/-- The image of a corner under a word is a vertex of `V_*`. -/
private theorem wordMap_corner_mem_vertexSet (w : List (Fin 3)) (i : Fin 3) :
    sierpinskiIFS.wordMap w (corner i) ∈ vertexSet :=
  vertices_subset_vertexSet _ (wordMap_corner_mem_vertices w i)

/-- The image of the midpoint of a side under a word is a vertex of `V_*`: it is the image
`F_{w ++ [j]}(pₖ)` of a corner under a longer word. -/
private theorem wordMap_midpoint_mem_vertexSet (w : List (Fin 3)) (j k : Fin 3) :
    sierpinskiIFS.wordMap w (midpoint ℝ (corner j) (corner k)) ∈ vertexSet := by
  have h := wordMap_corner_mem_vertexSet (w ++ [j]) k
  simpa [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil] using h

namespace FollowsRule

variable {f g : Plane → ℝ}

/-- Whether a function follows the rule depends only on its values on `V_*`. -/
theorem congr (hg : FollowsRule g) (h : Set.EqOn f g vertexSet) : FollowsRule f := by
  intro w i
  rw [h (wordMap_midpoint_mem_vertexSet w _ _), h (wordMap_corner_mem_vertexSet w _),
    h (wordMap_corner_mem_vertexSet w _), h (wordMap_corner_mem_vertexSet w _)]
  exact hg w i

/-- The sum of two functions following the rule follows the rule. -/
theorem add (hf : FollowsRule f) (hg : FollowsRule g) : FollowsRule (f + g) := by
  intro w i
  simp only [Pi.add_apply]
  linear_combination hf w i + hg w i

/-- A scalar multiple of a function following the rule follows the rule. -/
theorem const_smul (hg : FollowsRule g) (c : ℝ) : FollowsRule (c • g) := by
  intro w i
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hg w i

/-- The negation of a function following the rule follows the rule. -/
theorem neg (hg : FollowsRule g) : FollowsRule (-g) := by
  intro w i
  simp only [Pi.neg_apply]
  linear_combination -hg w i

/-- The difference of two functions following the rule follows the rule. -/
theorem sub (hf : FollowsRule f) (hg : FollowsRule g) : FollowsRule (f - g) := by
  intro w i
  simp only [Pi.sub_apply]
  linear_combination hf w i - hg w i

/-- The restriction `g ∘ F_u` of a function following the rule to a cell follows the rule. -/
theorem comp_wordMap (hg : FollowsRule g) (u : List (Fin 3)) :
    FollowsRule (g ∘ sierpinskiIFS.wordMap u) := by
  intro w i
  simpa only [Function.comp_apply, IFS.wordMap_append] using hg (u ++ w) i

/-- The restriction `g ∘ Fᵢ` of a function following the rule to a cell of level `1` follows the
rule. -/
theorem comp_cellMap (hg : FollowsRule g) (i : Fin 3) : FollowsRule (g ∘ cellMap i) := by
  simpa [IFS.wordMap_cons, IFS.wordMap_nil] using hg.comp_wordMap [i]

/-- **The corner values on a cell of level `1`.** If `g` follows the rule, its values at the
corners of the cell `Fᵢ` are the rule matrix `Aᵢ` applied to its values at the corners. -/
theorem comp_cellMap_comp_corner (hg : FollowsRule g) (i : Fin 3) :
    g ∘ cellMap i ∘ corner = ruleMatrix i *ᵥ (g ∘ corner) := by
  have h0 := hg [] 0
  have h1 := hg [] 1
  have h2 := hg [] 2
  simp only [IFS.wordMap_nil, id, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
  ext j
  rw [ruleMatrix_mulVec_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [-corner_zero, -corner_one, -corner_two, cellMap_apply,
      midpoint_comm (corner 1) (corner 0), midpoint_comm (corner 0) (corner 2),
      midpoint_comm (corner 2) (corner 1), h0, h1, h2] <;>
    ring

/-- The values of a function following the rule at the images of the corners under any word lie
between its least and its greatest corner value. -/
private theorem wordMap_corner_mem_Icc (hg : FollowsRule g) (w : List (Fin 3)) (j : Fin 3) :
    g (sierpinskiIFS.wordMap w (corner j)) ∈
      Set.Icc (univ.inf' univ_nonempty (g ∘ corner)) (univ.sup' univ_nonempty (g ∘ corner)) := by
  induction w generalizing g with
  | nil =>
    rw [IFS.wordMap_nil]
    exact ⟨inf'_le (g ∘ corner) (mem_univ j), le_sup' (g ∘ corner) (mem_univ j)⟩
  | cons i w ih =>
    have h := ih (hg.comp_cellMap i)
    rw [Function.comp_assoc, hg.comp_cellMap_comp_corner i] at h
    simp only [IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply] at h ⊢
    refine Set.Icc_subset_Icc (le_inf' _ _ fun l _ ↦ ?_) (sup'_le _ _ fun l _ ↦ ?_) h
    · exact (ruleMatrix_mulVec_mem_Icc i _ l).1
    · exact (ruleMatrix_mulVec_mem_Icc i _ l).2

/-- **The maximum principle on the vertices.** A function following the rule takes at every
vertex of `V_*` a value between its least and its greatest corner value. -/
theorem mapsTo_vertexSet (hg : FollowsRule g) :
    Set.MapsTo g vertexSet
      (Set.Icc (univ.inf' univ_nonempty (g ∘ corner)) (univ.sup' univ_nonempty (g ∘ corner))) := by
  intro x hx
  obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
  obtain ⟨w, j, rfl⟩ := mem_vertices.1 hm
  exact hg.wordMap_corner_mem_Icc _ j

/-- The values of a function following the rule at two vertices differ by at most its oscillation
on the corners. -/
theorem abs_sub_le (hg : FollowsRule g) {x y : Plane} (hx : x ∈ vertexSet)
    (hy : y ∈ vertexSet) :
    |g x - g y| ≤ univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner) := by
  simpa only [Real.dist_eq] using
    Real.dist_le_of_mem_Icc (hg.mapsTo_vertexSet hx) (hg.mapsTo_vertexSet hy)

/-- **Oscillation decay.** On the corners of the cell `F_w` of a word `w`, a function following
the rule oscillates by at most `(3/5)^|w|` times its oscillation on the corners. -/
theorem sup'_sub_inf'_comp_wordMap_comp_corner_le (hg : FollowsRule g) (w : List (Fin 3)) :
    univ.sup' univ_nonempty (g ∘ sierpinskiIFS.wordMap w ∘ corner) -
        univ.inf' univ_nonempty (g ∘ sierpinskiIFS.wordMap w ∘ corner) ≤
      (3 / 5) ^ w.length *
        (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) := by
  induction w generalizing g with
  | nil => simp [IFS.wordMap_nil]
  | cons i w ih =>
    have h := ih (hg.comp_cellMap i)
    have hc : (g ∘ cellMap i) ∘ sierpinskiIFS.wordMap w ∘ corner =
        g ∘ sierpinskiIFS.wordMap (i :: w) ∘ corner := by
      ext; simp [IFS.wordMap_cons]
    rw [hc, Function.comp_assoc, hg.comp_cellMap_comp_corner i] at h
    refine h.trans ?_
    rw [List.length_cons, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sup'_sub_inf'_ruleMatrix_mulVec_le i _) (by positivity)

/-- **Oscillation decay on a cell.** At two vertices of `V_*` in the cell `F_w` of a word `w`, the
values of a function following the rule differ by at most `(3/5)^|w|` times its oscillation on the
corners. -/
theorem abs_wordMap_sub_wordMap_le (hg : FollowsRule g) (w : List (Fin 3)) {x y : Plane}
    (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    |g (sierpinskiIFS.wordMap w x) - g (sierpinskiIFS.wordMap w y)| ≤
      (3 / 5) ^ w.length *
        (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) :=
  ((hg.comp_wordMap w).abs_sub_le hx hy).trans (hg.sup'_sub_inf'_comp_wordMap_comp_corner_le w)

/-- **Vertices close together take close values.** If two vertices of `V_*` are at distance less
than the altitude `(√3/2) (1/2)^m` of a cell of level `m`, the values of a function following the
rule at them differ by at most `2 (3/5)^m` times its oscillation on the corners. -/
theorem abs_sub_le_of_dist_lt (hg : FollowsRule g) {x y : Plane} (hx : x ∈ vertexSet)
    (hy : y ∈ vertexSet) {m : ℕ} (hxy : dist x y < Real.sqrt 3 / 2 * (1 / 2) ^ m) :
    |g x - g y| ≤ 2 * (3 / 5) ^ m *
      (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) := by
  have hT {z : Plane} (hz : z ∈ vertexSet) : z ∈ convexHull ℝ (Set.range corner) := by
    obtain ⟨n, hn⟩ := mem_vertexSet.1 hz
    obtain ⟨w, j, rfl⟩ := mem_vertices.1 hn
    exact mapsTo_wordMap_convexHull _ (subset_convexHull ℝ _ (Set.mem_range_self j))
  -- Both points lie in cells of level `m`, and these two cells share a corner.
  obtain ⟨u, hu, x', hx', rfl⟩ := exists_mem_wordMap_image_vertexSet hx m
  obtain ⟨v, hv, y', hy', rfl⟩ := exists_mem_wordMap_image_vertexSet hy m
  obtain ⟨a, b, hab⟩ := exists_common_corner_of_dist_lt (hu.trans hv.symm)
    (Set.mem_image_of_mem _ (hT hx')) (Set.mem_image_of_mem _ (hT hy')) (hu ▸ hxy)
  -- In each cell, compare the vertex with the shared corner.
  have hc (c : Fin 3) : corner c ∈ vertexSet :=
    vertices_subset_vertexSet 0 (mem_vertices_zero.2 ⟨c, rfl⟩)
  have h₁ := abs_le.1 (hu ▸ hg.abs_wordMap_sub_wordMap_le u hx' (hc a))
  have h₂ := abs_le.1 (hv ▸ hg.abs_wordMap_sub_wordMap_le v hy' (hc b))
  rw [hab] at h₁
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Uniform continuity on the vertices.** A function following the rule is uniformly continuous
on `V_*`. -/
theorem uniformContinuousOn_vertexSet (hg : FollowsRule g) : UniformContinuousOn g vertexSet := by
  set D := univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)
  have hD : 0 ≤ D := sub_nonneg.2 ((inf'_le _ (mem_univ 0)).trans (le_sup' _ (mem_univ 0)))
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (D + 1)) by positivity)
    (show (3 / 5 : ℝ) < 1 by norm_num)
  refine ⟨Real.sqrt 3 / 2 * (1 / 2) ^ m, by positivity, fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hg.abs_sub_le_of_dist_lt hx hy hxy).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hm
  nlinarith [pow_pos (show (0 : ℝ) < 3 / 5 by norm_num) m]

end FollowsRule

end TauCeti.SierpinskiGasket
