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
import TauCeti.Analysis.SierpinskiGasket.Holder
import TauCeti.Analysis.SierpinskiGasket.Neighbors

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
  (`FollowsRule.abs_wordMap_sub_wordMap_le`; in particular on the corners of the cell,
  `FollowsRule.sup'_sub_inf'_comp_wordMap_comp_corner_le`).

Combined with the separation of cells (`exists_common_corner_of_dist_lt`), two vertices at
distance less than the altitude `(√3/2) 2^(-m)` of a cell of level `m` take values differing by at
most `2 (3/5)^m` times the corner oscillation (`FollowsRule.abs_sub_le_of_dist_lt`). Hence a
function following the rule is uniformly continuous on `V_*`
(`FollowsRule.uniformContinuousOn_vertexSet`). Since `V_*` is dense in the gasket, this is the
estimate needed to extend such a function continuously from `V_*` to the gasket.

These estimates are proved for the functions that follow the rule only up to errors `C 5^(-m)` in
the cells of level `m` (`ApproxFollowsRule`), with bounds that exceed those above by multiples of
`C`; the statements for `FollowsRule` are the case `C = 0`. Functions whose scaled
level Laplacians are bounded follow the rule up to such errors
(`approxFollowsRule_of_abs_laplacian_le`, in `TauCeti.Analysis.SierpinskiGasket.PoissonEquation`).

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

/-! ### Functions following the rule up to an error -/

/-- A function `g` *follows the `(2/5, 2/5, 1/5)` rule up to errors `C 5^(-m)`* when, for every word
`w` of length `m` and every corner `i`, its value at the image `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` of the
midpoint of the side opposite `pᵢ` differs from the value prescribed by the rule by at most
`C 5^(-m)`. For `C = 0` this is `FollowsRule` (`approxFollowsRule_zero_iff`).

The error `5^(-m)` is that of a function whose scaled level Laplacians are bounded, since these
carry the factor `5^m`. It is of smaller order than the oscillation `(3/5)^m` of a function
following the rule, so the estimates below have the same order as without an error. -/
def ApproxFollowsRule (C : ℝ) (g : Plane → ℝ) : Prop :=
  ∀ (w : List (Fin 3)) (i : Fin 3),
    |g (sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) -
      (2 / 5 * (g (sierpinskiIFS.wordMap w (corner (i + 1))) +
        g (sierpinskiIFS.wordMap w (corner (i + 2)))) +
        1 / 5 * g (sierpinskiIFS.wordMap w (corner i)))| ≤ C * (1 / 5) ^ w.length

/-- The defining property of `ApproxFollowsRule`. -/
theorem approxFollowsRule_iff {C : ℝ} {g : Plane → ℝ} :
    ApproxFollowsRule C g ↔ ∀ (w : List (Fin 3)) (i : Fin 3),
      |g (sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) -
        (2 / 5 * (g (sierpinskiIFS.wordMap w (corner (i + 1))) +
          g (sierpinskiIFS.wordMap w (corner (i + 2)))) +
          1 / 5 * g (sierpinskiIFS.wordMap w (corner i)))| ≤ C * (1 / 5) ^ w.length :=
  Iff.rfl

/-- Following the rule up to errors `0` is following the rule. -/
@[simp]
theorem approxFollowsRule_zero_iff {g : Plane → ℝ} : ApproxFollowsRule 0 g ↔ FollowsRule g := by
  simp only [approxFollowsRule_iff, followsRule_iff, zero_mul, abs_nonpos_iff, sub_eq_zero]

namespace ApproxFollowsRule

variable {C C' : ℝ} {f g : Plane → ℝ}

/-- The constant bounding the errors is nonnegative. -/
theorem nonneg (h : ApproxFollowsRule C g) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (h [] 0)

/-- The constant bounding the errors can be increased. In particular, a function following the rule
follows it up to errors `C 5^(-m)` for every `C ≥ 0`. -/
theorem mono (h : ApproxFollowsRule C g) (hC : C ≤ C') : ApproxFollowsRule C' g :=
  fun w i ↦ (h w i).trans (by gcongr)

/-- Whether a function follows the rule up to errors `C 5^(-m)` depends only on its values on
`V_*`. -/
theorem congr (hg : ApproxFollowsRule C g) (h : Set.EqOn f g vertexSet) :
    ApproxFollowsRule C f := by
  intro w i
  rw [h (wordMap_midpoint_mem_vertexSet w _ _), h (wordMap_corner_mem_vertexSet w _),
    h (wordMap_corner_mem_vertexSet w _), h (wordMap_corner_mem_vertexSet w _)]
  exact hg w i

/-- The constants bounding the errors add up for the sum of two functions. -/
theorem add (hf : ApproxFollowsRule C f) (hg : ApproxFollowsRule C' g) :
    ApproxFollowsRule (C + C') (f + g) := by
  intro w i
  simp only [Pi.add_apply, add_mul]
  exact (congrArg _ (by ring)).trans_le ((abs_add_le _ _).trans (add_le_add (hf w i) (hg w i)))

/-- A scalar multiple `c • g` follows the rule up to `|c|` times the errors of `g`. -/
theorem const_smul (hg : ApproxFollowsRule C g) (c : ℝ) :
    ApproxFollowsRule (|c| * C) (c • g) := by
  intro w i
  rw [mul_assoc]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (hg w i) (abs_nonneg c))
  rw [← abs_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- The negation of a function follows the rule up to the same errors. -/
theorem neg (hg : ApproxFollowsRule C g) : ApproxFollowsRule C (-g) := by
  simpa using hg.const_smul (-1)

/-- The constants bounding the errors add up for the difference of two functions. -/
theorem sub (hf : ApproxFollowsRule C f) (hg : ApproxFollowsRule C' g) :
    ApproxFollowsRule (C + C') (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- On the cell of a word `u` the constant bounding the errors improves by the factor
`(1/5)^|u|`. -/
theorem comp_wordMap (h : ApproxFollowsRule C g) (u : List (Fin 3)) :
    ApproxFollowsRule (C * (1 / 5) ^ u.length) (g ∘ sierpinskiIFS.wordMap u) := by
  intro w i
  simpa only [Function.comp_apply, IFS.wordMap_append, List.length_append, pow_add, mul_assoc]
    using h (u ++ w) i

/-- On a cell of level `1` the constant bounding the errors improves by the factor `1/5`. -/
theorem comp_cellMap (h : ApproxFollowsRule C g) (i : Fin 3) :
    ApproxFollowsRule (C / 5) (g ∘ cellMap i) := by
  simpa [IFS.wordMap_cons, IFS.wordMap_nil, div_eq_mul_inv] using h.comp_wordMap [i]

/-- **The corner values on a cell of level `1`.** If `g` follows the rule up to errors `C 5^(-m)`,
its values at the corners of the cell `Fᵢ` differ by at most `C` from the rule matrix `Aᵢ` applied
to its values at the corners. -/
theorem abs_cellMap_corner_sub_le (h : ApproxFollowsRule C g) (i j : Fin 3) :
    |g (cellMap i (corner j)) - (ruleMatrix i *ᵥ (g ∘ corner)) j| ≤ C := by
  have h0 := h [] 0
  have h1 := h [] 1
  have h2 := h [] 2
  have hC := h.nonneg
  simp only [IFS.wordMap_nil, id, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, List.length_nil, pow_zero, mul_one, abs_le] at h0 h1 h2
  rw [ruleMatrix_mulVec_apply, Fin.sum_univ_three, abs_le]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Function.comp_apply, cellMap_apply, midpoint_self, midpoint_comm (corner 1) (corner 0),
      midpoint_comm (corner 0) (corner 2), midpoint_comm (corner 2) (corner 1), sub_self,
      Left.neg_nonpos_iff, and_self] <;>
    first
    | exact hC
    | constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The values at the images of the corners under any word exceed the range of the corner values by
at most `5/4 C`, the sum of the errors `C 5^(-m)`. -/
private theorem wordMap_corner_mem_Icc (h : ApproxFollowsRule C g) (w : List (Fin 3))
    (j : Fin 3) :
    g (sierpinskiIFS.wordMap w (corner j)) ∈
      Set.Icc (univ.inf' univ_nonempty (g ∘ corner) - 5 / 4 * C)
        (univ.sup' univ_nonempty (g ∘ corner) + 5 / 4 * C) := by
  have hC := h.nonneg
  induction w generalizing C g with
  | nil =>
    have h₁ : univ.inf' univ_nonempty (g ∘ corner) ≤ g (corner j) := inf'_le _ (mem_univ j)
    have h₂ : g (corner j) ≤ univ.sup' univ_nonempty (g ∘ corner) :=
      le_sup' (g ∘ corner) (mem_univ j)
    rw [IFS.wordMap_nil, id]
    constructor <;> linarith
  | cons i w ih =>
    have hcell (l : Fin 3) := abs_le.1 (h.abs_cellMap_corner_sub_le i l)
    have hrule (l : Fin 3) := ruleMatrix_mulVec_mem_Icc i (g ∘ corner) l
    have h₁ := ih (h.comp_cellMap i) (by positivity)
    have h₂ : univ.inf' univ_nonempty (g ∘ corner) - C ≤
        univ.inf' univ_nonempty ((g ∘ cellMap i) ∘ corner) :=
      le_inf' _ _ fun l _ ↦ by
        rw [Function.comp_apply, Function.comp_apply]
        linarith [(hcell l).1, (hrule l).1]
    have h₃ : univ.sup' univ_nonempty ((g ∘ cellMap i) ∘ corner) ≤
        univ.sup' univ_nonempty (g ∘ corner) + C :=
      sup'_le _ _ fun l _ ↦ by
        rw [Function.comp_apply, Function.comp_apply]
        linarith [(hcell l).2, (hrule l).2]
    rw [Function.comp_apply] at h₁
    rw [IFS.wordMap_cons, sierpinskiIFS_apply, Function.comp_apply]
    constructor <;> linarith [h₁.1, h₁.2]

/-- **The maximum principle on the vertices, with an error.** A function following the rule up to
errors `C 5^(-m)` takes at every vertex of `V_*` a value between its least corner value minus
`5/4 C` and its greatest corner value plus `5/4 C`. -/
theorem mapsTo_vertexSet (h : ApproxFollowsRule C g) :
    Set.MapsTo g vertexSet (Set.Icc (univ.inf' univ_nonempty (g ∘ corner) - 5 / 4 * C)
      (univ.sup' univ_nonempty (g ∘ corner) + 5 / 4 * C)) := by
  intro x hx
  obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
  obtain ⟨w, j, rfl⟩ := mem_vertices.1 hm
  exact h.wordMap_corner_mem_Icc _ j

/-- On the corners of a cell of level `1`, a function following the rule up to errors `C 5^(-m)`
oscillates by at most `3/5` of its oscillation on the corners plus `2 C`. -/
private theorem sup'_sub_inf'_comp_cellMap_le (h : ApproxFollowsRule C g) (i : Fin 3) :
    univ.sup' univ_nonempty ((g ∘ cellMap i) ∘ corner) -
        univ.inf' univ_nonempty ((g ∘ cellMap i) ∘ corner) ≤
      3 / 5 * (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) +
        2 * C := by
  have hcell (l : Fin 3) := abs_le.1 (h.abs_cellMap_corner_sub_le i l)
  have hs : univ.sup' univ_nonempty ((g ∘ cellMap i) ∘ corner) ≤
      univ.sup' univ_nonempty (ruleMatrix i *ᵥ (g ∘ corner)) + C :=
    sup'_le _ _ fun l _ ↦ by
      have := le_sup' (ruleMatrix i *ᵥ (g ∘ corner)) (mem_univ l)
      rw [Function.comp_apply, Function.comp_apply]
      linarith [(hcell l).2]
  have hi : univ.inf' univ_nonempty (ruleMatrix i *ᵥ (g ∘ corner)) - C ≤
      univ.inf' univ_nonempty ((g ∘ cellMap i) ∘ corner) :=
    le_inf' _ _ fun l _ ↦ by
      have := inf'_le (ruleMatrix i *ᵥ (g ∘ corner)) (mem_univ l)
      rw [Function.comp_apply, Function.comp_apply]
      linarith [(hcell l).1]
  linarith [sup'_sub_inf'_ruleMatrix_mulVec_le i (g ∘ corner)]

/-- **Oscillation decay on a cell, with an error.** At two vertices of `V_*` in the cell `F_w` of a
word `w`, the values of a function following the rule up to errors `C 5^(-m)` differ by at most
`(3/5)^|w|` times the sum of its oscillation on the corners and `5 C`. -/
theorem abs_wordMap_sub_wordMap_le (h : ApproxFollowsRule C g) (w : List (Fin 3)) {x y : Plane}
    (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    |g (sierpinskiIFS.wordMap w x) - g (sierpinskiIFS.wordMap w y)| ≤
      (3 / 5) ^ w.length * (univ.sup' univ_nonempty (g ∘ corner) -
        univ.inf' univ_nonempty (g ∘ corner) + 5 * C) := by
  have hC := h.nonneg
  induction w generalizing C g with
  | nil =>
    have h₁ := h.mapsTo_vertexSet hx
    have h₂ := h.mapsTo_vertexSet hy
    simp only [IFS.wordMap_nil, id, List.length_nil, pow_zero, one_mul, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  | cons i w ih =>
    have h₁ := ih (h.comp_cellMap i) (by positivity)
    rw [Function.comp_apply, Function.comp_apply] at h₁
    rw [IFS.wordMap_cons, sierpinskiIFS_apply, Function.comp_apply, Function.comp_apply,
      List.length_cons, pow_succ, mul_assoc]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [h.sup'_sub_inf'_comp_cellMap_le i]

/-- **Vertices close together take close values.** If two vertices of `V_*` are at distance less
than the altitude `(√3/2) (1/2)^m` of a cell of level `m`, the values at them of a function
following the rule up to errors `C 5^(-n)` differ by at most `2 (3/5)^m` times the sum of its
oscillation on the corners and `5 C`. -/
theorem abs_sub_le_of_dist_lt (h : ApproxFollowsRule C g) {x y : Plane} (hx : x ∈ vertexSet)
    (hy : y ∈ vertexSet) {m : ℕ} (hxy : dist x y < Real.sqrt 3 / 2 * (1 / 2) ^ m) :
    |g x - g y| ≤ 2 * (3 / 5) ^ m * (univ.sup' univ_nonempty (g ∘ corner) -
      univ.inf' univ_nonempty (g ∘ corner) + 5 * C) := by
  have hT : vertexSet ⊆ convexHull ℝ (Set.range corner) := fun z hz ↦
    let ⟨_, hn⟩ := mem_vertexSet.1 hz
    mem_convexHull_of_mem_vertices hn
  rw [mul_assoc]
  refine le_two_mul_of_dist_lt (d := fun x y ↦ |g x - g y|) hT subset_rfl
    (fun z hz ↦ exists_mem_wordMap_image_vertexSet hz m)
    (fun _ _ _ _ _ _ ↦ abs_sub_le _ _ _) ?_ hx hy hxy
  rintro w rfl _ - ⟨x', hx', rfl⟩ _ - ⟨y', hy', rfl⟩
  exact h.abs_wordMap_sub_wordMap_le w hx' hy'

/-- **Uniform continuity on the vertices.** A function following the rule up to errors
`C 5^(-m)` is uniformly continuous on `V_*`. -/
theorem uniformContinuousOn_vertexSet (h : ApproxFollowsRule C g) :
    UniformContinuousOn g vertexSet := by
  set D := univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner) + 5 * C
  have hD : 0 ≤ D := add_nonneg
    (sub_nonneg.2 ((inf'_le _ (mem_univ 0)).trans (le_sup' _ (mem_univ 0))))
    (mul_nonneg (by norm_num) h.nonneg)
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (D + 1)) by positivity)
    (show (3 / 5 : ℝ) < 1 by norm_num)
  refine ⟨Real.sqrt 3 / 2 * (1 / 2) ^ m, by positivity, fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq]
  refine (h.abs_sub_le_of_dist_lt hx hy hxy).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hm
  nlinarith [pow_pos (show (0 : ℝ) < 3 / 5 by norm_num) m]

end ApproxFollowsRule

/-! ### Functions following the rule exactly -/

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
    g ∘ cellMap i ∘ corner = ruleMatrix i *ᵥ (g ∘ corner) :=
  funext fun j ↦ sub_eq_zero.1 <| abs_nonpos_iff.1 <|
    (approxFollowsRule_zero_iff.2 hg).abs_cellMap_corner_sub_le i j

/-- **The maximum principle on the vertices.** A function following the rule takes at every
vertex of `V_*` a value between its least and its greatest corner value. -/
theorem mapsTo_vertexSet (hg : FollowsRule g) :
    Set.MapsTo g vertexSet
      (Set.Icc (univ.inf' univ_nonempty (g ∘ corner)) (univ.sup' univ_nonempty (g ∘ corner))) := by
  simpa using (approxFollowsRule_zero_iff.2 hg).mapsTo_vertexSet

/-- The values of a function following the rule at two vertices differ by at most its oscillation
on the corners. -/
theorem abs_sub_le (hg : FollowsRule g) {x y : Plane} (hx : x ∈ vertexSet)
    (hy : y ∈ vertexSet) :
    |g x - g y| ≤ univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner) := by
  simpa only [Real.dist_eq] using
    Real.dist_le_of_mem_Icc (hg.mapsTo_vertexSet hx) (hg.mapsTo_vertexSet hy)

/-- **Oscillation decay on a cell.** At two vertices of `V_*` in the cell `F_w` of a word `w`, the
values of a function following the rule differ by at most `(3/5)^|w|` times its oscillation on the
corners. -/
theorem abs_wordMap_sub_wordMap_le (hg : FollowsRule g) (w : List (Fin 3)) {x y : Plane}
    (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    |g (sierpinskiIFS.wordMap w x) - g (sierpinskiIFS.wordMap w y)| ≤
      (3 / 5) ^ w.length *
        (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) := by
  simpa using (approxFollowsRule_zero_iff.2 hg).abs_wordMap_sub_wordMap_le w hx hy

/-- **Oscillation decay.** On the corners of the cell `F_w` of a word `w`, a function following
the rule oscillates by at most `(3/5)^|w|` times its oscillation on the corners. -/
theorem sup'_sub_inf'_comp_wordMap_comp_corner_le (hg : FollowsRule g) (w : List (Fin 3)) :
    univ.sup' univ_nonempty (g ∘ sierpinskiIFS.wordMap w ∘ corner) -
        univ.inf' univ_nonempty (g ∘ sierpinskiIFS.wordMap w ∘ corner) ≤
      (3 / 5) ^ w.length *
        (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty (g ∘ sierpinskiIFS.wordMap w ∘ corner)
  obtain ⟨l, -, hl⟩ := exists_mem_eq_inf' univ_nonempty (g ∘ sierpinskiIFS.wordMap w ∘ corner)
  have hc (i : Fin 3) := vertices_subset_vertexSet 0 (corner_mem_vertices 0 i)
  rw [hj, hl]
  exact (le_abs_self _).trans (hg.abs_wordMap_sub_wordMap_le w (hc j) (hc l))

/-- **Vertices close together take close values.** If two vertices of `V_*` are at distance less
than the altitude `(√3/2) (1/2)^m` of a cell of level `m`, the values of a function following the
rule at them differ by at most `2 (3/5)^m` times its oscillation on the corners. -/
theorem abs_sub_le_of_dist_lt (hg : FollowsRule g) {x y : Plane} (hx : x ∈ vertexSet)
    (hy : y ∈ vertexSet) {m : ℕ} (hxy : dist x y < Real.sqrt 3 / 2 * (1 / 2) ^ m) :
    |g x - g y| ≤ 2 * (3 / 5) ^ m *
      (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) := by
  simpa using (approxFollowsRule_zero_iff.2 hg).abs_sub_le_of_dist_lt hx hy hxy

/-- **Uniform continuity on the vertices.** A function following the rule is uniformly continuous
on `V_*`. -/
theorem uniformContinuousOn_vertexSet (hg : FollowsRule g) : UniformContinuousOn g vertexSet :=
  (approxFollowsRule_zero_iff.2 hg).uniformContinuousOn_vertexSet

end FollowsRule

end TauCeti.SierpinskiGasket
