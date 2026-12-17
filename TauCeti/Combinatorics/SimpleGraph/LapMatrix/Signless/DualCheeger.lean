/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
import Mathlib.Basic.Real.Sign
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic

/-!
# The dual Cheeger inequality

For a finite simple graph `G` with degree matrix `D` and adjacency matrix `A`, the *signless
bottom* `σ(G)` is the infimum of the signless Rayleigh quotient `xᵀ (D + A) x / xᵀ D x` over the
real vectors with `xᵀ D x > 0`, and the *bipartiteness ratio* `β(G)` is the infimum, over the
vectors `y` with entries in `{-1, 0, 1}` and `∑ᵥ d(v) |y v| > 0`, of
`∑_{uv ∈ E} |y u + y v| / ∑ᵥ d(v) |y v|`. Writing `y` as a set `S = {y ≠ 0}` split into
`{y = 1}` and `{y = -1}`, the numerator counts twice each edge inside one part and once each edge
leaving `S`, so `β(G)` is small when `G` has a set of vertices that is nearly bipartite and has few
edges leaving it. Isolated vertices contribute to neither side of either quotient, and without
edges both quantities are `0`.

The *dual Cheeger inequality* of Trevisan bounds each quantity by the other:
`σ(G) / 2 ≤ β(G) ≤ √(2 σ(G))`. In particular `σ(G) = 0` exactly when `β(G) = 0`.

## Main definitions

* `SimpleGraph.signlessBottom`: the bottom `σ(G)` of the signless Rayleigh quotient.
* `SimpleGraph.bipartitenessRatio`: the bipartiteness ratio `β(G)`.

## Main results

* `SimpleGraph.signlessBottom_nonneg`, `SimpleGraph.bipartitenessRatio_nonneg`: both are
  nonnegative.
* `SimpleGraph.signlessBottom_le_div`, `SimpleGraph.signlessBottom_mul_le`,
  `SimpleGraph.le_signlessBottom`: `σ(G)` is the largest `c` with `c xᵀ D x ≤ xᵀ (D + A) x` for
  all real vectors `x`, for a graph with an edge.
* `SimpleGraph.bipartitenessRatio_mul_le`, `SimpleGraph.le_bipartitenessRatio`: `β(G)` is the
  largest `c` with `2 c ∑ᵥ d(v) |y v| ≤ ∑_{u ~ v} |y u + y v|` (the sum running over the ordered
  pairs of adjacent vertices) for all `y` with entries in `{-1, 0, 1}`, for a graph with an edge;
  the bound then holds for every real vector, so `β(G)` is also the infimum of its ratio over
  all real vectors (`SimpleGraph.bipartitenessRatio_le_div`).
* `SimpleGraph.signlessBottom_bot`, `SimpleGraph.bipartitenessRatio_bot`: both are `0` for the
  graph without edges.
* `SimpleGraph.signlessBottom_div_two_le_bipartitenessRatio`: the dual Cheeger inequality
  `σ(G) / 2 ≤ β(G) ≤ √(2 σ(G))`.

## Implementation notes

The lower bound holds since a vector with entries in `{-1, 0, 1}` is admissible for `σ(G)`. For
the upper bound, Trevisan rounds a vector `x` at a random threshold. We replace the random
threshold by a discrete co-area argument: peeling off the smallest nonzero value of `|z|` shows
`2 β(G) ∑ᵥ d(v) |z v| ≤ ∑_{u ~ v} |z u + z v|` for every real vector `z`. Applied to
`z v = x v |x v|`, together with `|z u + z v| ≤ |x u + x v| (|x u| + |x v|)` and the
Cauchy–Schwarz inequality, it gives `β(G)² xᵀ D x ≤ 2 xᵀ (D + A) x`.

## References

* L. Trevisan, *Lecture Notes on Graph Partitioning, Expanders and Spectral Methods*,
  §6.1 and Lemma 6.1, pp. 28–31.
* L. Trevisan, *Max cut and the smallest eigenvalue*, SIAM J. Comput. 41 (2012), 1769–1786;
  arXiv:0806.1978, Lemma 3 and §5.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The signless bottom -/

/-- The bottom `σ(G)` of the signless Rayleigh quotient: the infimum of
`xᵀ (D + A) x / xᵀ D x` over the real vectors with `xᵀ D x > 0`, where `D` is the degree matrix
and `D + A = G.signlessLapMatrix ℝ` the signless Laplacian; `0` for a graph without edges, where
no such vector exists. -/
noncomputable def signlessBottom : ℝ :=
  ⨅ x : {x : V → ℝ // 0 < x ⬝ᵥ (G.degMatrix ℝ *ᵥ x)},
    (x : V → ℝ) ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ (x : V → ℝ)) /
      (x : V → ℝ) ⬝ᵥ (G.degMatrix ℝ *ᵥ (x : V → ℝ))

/-- The defining formula of `SimpleGraph.signlessBottom`. -/
theorem signlessBottom_def : G.signlessBottom =
    ⨅ x : {x : V → ℝ // 0 < x ⬝ᵥ (G.degMatrix ℝ *ᵥ x)},
      (x : V → ℝ) ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ (x : V → ℝ)) /
        (x : V → ℝ) ⬝ᵥ (G.degMatrix ℝ *ᵥ (x : V → ℝ)) :=
  (rfl)

/-- The signless quadratic form is nonnegative. -/
private theorem dotProduct_signlessLapMatrix_mulVec_nonneg (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  simpa using (G.posSemidef_signlessLapMatrix ℝ).dotProduct_mulVec_nonneg x

/-- The degree quadratic form is nonnegative. -/
private theorem dotProduct_degMatrix_mulVec_nonneg (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) := by
  rw [dotProduct_mulVec_degMatrix]
  exact sum_nonneg fun i _ ↦ by
    rw [mul_assoc]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

/-- The signless bottom is nonnegative. -/
theorem signlessBottom_nonneg : 0 ≤ G.signlessBottom :=
  Real.iInf_nonneg fun x ↦ div_nonneg (G.dotProduct_signlessLapMatrix_mulVec_nonneg x)
    (G.dotProduct_degMatrix_mulVec_nonneg x)

/-- The signless bottom is at most the signless Rayleigh quotient of every vector `x` with
`xᵀ D x > 0`. -/
theorem signlessBottom_le_div (x : V → ℝ) (hx : 0 < x ⬝ᵥ (G.degMatrix ℝ *ᵥ x)) :
    G.signlessBottom ≤
      x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) / x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) := by
  rw [signlessBottom_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ div_nonneg
    (G.dotProduct_signlessLapMatrix_mulVec_nonneg _) (G.dotProduct_degMatrix_mulVec_nonneg _)⟩
    (⟨x, hx⟩ : {x : V → ℝ // 0 < x ⬝ᵥ (G.degMatrix ℝ *ᵥ x)})

/-- Every real vector `x` satisfies `σ(G) xᵀ D x ≤ xᵀ (D + A) x`. -/
theorem signlessBottom_mul_le (x : V → ℝ) :
    G.signlessBottom * x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  rcases (G.dotProduct_degMatrix_mulVec_nonneg x).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact G.dotProduct_signlessLapMatrix_mulVec_nonneg x
  · exact (le_div_iff₀ h).1 (G.signlessBottom_le_div x h)

variable {G} in
/-- In a graph with an edge, the all-ones vector `𝟙` has `𝟙ᵀ D 𝟙 > 0`. -/
private theorem one_dotProduct_degMatrix_mulVec_one_pos (hG : G ≠ ⊥) :
    0 < (fun _ ↦ (1 : ℝ)) ⬝ᵥ (G.degMatrix ℝ *ᵥ fun _ ↦ 1) := by
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 hG
  rw [dotProduct_mulVec_degMatrix]
  simp only [mul_one]
  exact sum_pos' (fun i _ ↦ Nat.cast_nonneg _)
    ⟨u, mem_univ u, Nat.cast_pos.2 (G.degree_pos_iff_exists_adj u |>.2 ⟨v, huv⟩)⟩

variable {G} in
/-- For a graph with an edge, every `c` with `c xᵀ D x ≤ xᵀ (D + A) x` for all real vectors `x` is
at most the signless bottom. -/
theorem le_signlessBottom (hG : G ≠ ⊥) {c : ℝ}
    (h : ∀ x : V → ℝ, c * x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)) :
    c ≤ G.signlessBottom :=
  have : Nonempty {x : V → ℝ // 0 < x ⬝ᵥ (G.degMatrix ℝ *ᵥ x)} :=
    ⟨⟨_, one_dotProduct_degMatrix_mulVec_one_pos hG⟩⟩
  le_ciInf fun x ↦ (le_div_iff₀ x.property).2 (h x)

/-- The signless bottom of the graph without edges is `0`. -/
@[simp]
theorem signlessBottom_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).signlessBottom = 0 := by
  have : IsEmpty {x : V → ℝ // 0 < x ⬝ᵥ ((⊥ : SimpleGraph V).degMatrix ℝ *ᵥ x)} :=
    ⟨fun x ↦ by simpa [dotProduct_mulVec_degMatrix] using x.property⟩
  exact Real.iInf_of_isEmpty _

/-! ### The bipartiteness ratio -/

omit [DecidableEq V] in
/-- The bipartiteness ratio `β(G)`: the infimum, over the vectors `y` with entries in
`{-1, 0, 1}` and `∑ v, deg v |y v| > 0`, of `∑_{uv ∈ E} |y u + y v| / ∑ v, deg v |y v|`; the sum
over edges is half the sum over ordered adjacent pairs. It is `0` for a graph without edges. -/
noncomputable def bipartitenessRatio : ℝ :=
  ⨅ y : {y : V → ℝ // (∀ v, y v = -1 ∨ y v = 0 ∨ y v = 1) ∧ 0 < ∑ v, (G.degree v : ℝ) * |y v|},
    (∑ u, ∑ v, if G.Adj u v then |(y : V → ℝ) u + (y : V → ℝ) v| else 0) /
      (2 * ∑ v, (G.degree v : ℝ) * |(y : V → ℝ) v|)

omit [DecidableEq V] in
/-- The defining formula of `SimpleGraph.bipartitenessRatio`. -/
theorem bipartitenessRatio_def : G.bipartitenessRatio =
    ⨅ y : {y : V → ℝ //
        (∀ v, y v = -1 ∨ y v = 0 ∨ y v = 1) ∧ 0 < ∑ v, (G.degree v : ℝ) * |y v|},
      (∑ u, ∑ v, if G.Adj u v then |(y : V → ℝ) u + (y : V → ℝ) v| else 0) /
        (2 * ∑ v, (G.degree v : ℝ) * |(y : V → ℝ) v|) :=
  (rfl)

omit [DecidableEq V] in
private theorem sum_sum_ite_adj_abs_add_nonneg (z : V → ℝ) :
    0 ≤ ∑ u, ∑ v, if G.Adj u v then |z u + z v| else 0 :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

omit [DecidableEq V] in
private theorem sum_degree_mul_abs_nonneg (z : V → ℝ) :
    0 ≤ ∑ v, (G.degree v : ℝ) * |z v| :=
  sum_nonneg fun _ _ ↦ by positivity

omit [DecidableEq V] in
/-- The bipartiteness ratio is nonnegative. -/
theorem bipartitenessRatio_nonneg : 0 ≤ G.bipartitenessRatio :=
  Real.iInf_nonneg fun _ ↦ div_nonneg (G.sum_sum_ite_adj_abs_add_nonneg _)
    (mul_nonneg zero_le_two (G.sum_degree_mul_abs_nonneg _))

omit [DecidableEq V] in
/-- The bound `2 β(G) ∑ v, deg v |y v| ≤ ∑_{u ~ v} |y u + y v|` for the sign vector
`y = sign ∘ z` of a real vector `z`, whose entries lie in `{-1, 0, 1}`;
`SimpleGraph.bipartitenessRatio_mul_le` extends it to all real vectors. -/
private theorem bipartitenessRatio_mul_le_sign (z : V → ℝ) :
    G.bipartitenessRatio * (2 * ∑ v, (G.degree v : ℝ) * |Real.sign (z v)|) ≤
      ∑ u, ∑ v, if G.Adj u v then |Real.sign (z u) + Real.sign (z v)| else 0 := by
  set y : V → ℝ := fun v ↦ Real.sign (z v)
  have hy (v : V) : y v = -1 ∨ y v = 0 ∨ y v = 1 := Real.sign_apply_eq _
  rcases (G.sum_degree_mul_abs_nonneg y).eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero]
    exact G.sum_sum_ite_adj_abs_add_nonneg y
  refine (le_div_iff₀ (mul_pos two_pos h)).1 ?_
  rw [bipartitenessRatio_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ div_nonneg
    (G.sum_sum_ite_adj_abs_add_nonneg _) (mul_nonneg zero_le_two (G.sum_degree_mul_abs_nonneg _))⟩
    (⟨y, hy, h⟩ : {y : V → ℝ //
      (∀ v, y v = -1 ∨ y v = 0 ∨ y v = 1) ∧ 0 < ∑ v, (G.degree v : ℝ) * |y v|})

omit [DecidableEq V] in
variable {G} in
/-- For a graph with an edge, every `c` with `2 c ∑ v, deg v |y v| ≤ ∑_{u ~ v} |y u + y v|` for
all vectors `y` with entries in `{-1, 0, 1}` is at most the bipartiteness ratio. -/
theorem le_bipartitenessRatio (hG : G ≠ ⊥) {c : ℝ}
    (h : ∀ y : V → ℝ, (∀ v, y v = -1 ∨ y v = 0 ∨ y v = 1) →
      c * (2 * ∑ v, (G.degree v : ℝ) * |y v|) ≤
        ∑ u, ∑ v, if G.Adj u v then |y u + y v| else 0) :
    c ≤ G.bipartitenessRatio := by
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 hG
  have : Nonempty {y : V → ℝ //
      (∀ v, y v = -1 ∨ y v = 0 ∨ y v = 1) ∧ 0 < ∑ v, (G.degree v : ℝ) * |y v|} :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inr (Or.inr rfl), sum_pos' (fun i _ ↦ by positivity)
      ⟨u, mem_univ u, by simpa using (G.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩⟩⟩⟩
  rw [bipartitenessRatio_def]
  exact le_ciInf fun y ↦ (le_div_iff₀ (mul_pos two_pos y.property.2)).2 (h y y.property.1)

omit [DecidableEq V] in
/-- The bipartiteness ratio of the graph without edges is `0`. -/
@[simp]
theorem bipartitenessRatio_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).bipartitenessRatio = 0 := by
  have : IsEmpty {y : V → ℝ // (∀ v, y v = -1 ∨ y v = 0 ∨ y v = 1) ∧
      0 < ∑ v, ((⊥ : SimpleGraph V).degree v : ℝ) * |y v|} :=
    ⟨fun y ↦ by simpa using y.property.2⟩
  exact Real.iInf_of_isEmpty _

/-- Peeling a level `m` off two reals `a` and `b` whose nonzero absolute values are at least
`m`: `|a + b| = |(a - m sign a) + (b - m sign b)| + m |sign a + sign b|`. -/
private theorem abs_add_eq_abs_add_sub_sign {a b m : ℝ} (ha : a ≠ 0 → m ≤ |a|)
    (hb : b ≠ 0 → m ≤ |b|) :
    |a + b| = |a - m * Real.sign a + (b - m * Real.sign b)| +
      m * |Real.sign a + Real.sign b| := by
  rcases lt_trichotomy a 0 with ha' | rfl | ha'
  · have hma := ha ha'.ne
    rw [abs_of_neg ha'] at hma
    rcases lt_trichotomy b 0 with hb' | rfl | hb'
    · have hmb := hb hb'.ne
      rw [abs_of_neg hb'] at hmb
      norm_num [Real.sign_of_neg ha', Real.sign_of_neg hb']
      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · norm_num [Real.sign_of_neg ha']
      rw [abs_of_neg ha', abs_of_nonpos (by linarith)]
      ring
    · norm_num [Real.sign_of_neg ha', Real.sign_of_pos hb']
  · rcases lt_trichotomy b 0 with hb' | rfl | hb'
    · have hmb := hb hb'.ne
      rw [abs_of_neg hb'] at hmb
      norm_num [Real.sign_of_neg hb']
      rw [abs_of_neg hb', abs_of_nonpos (by linarith)]
      ring
    · simp
    · have hmb := hb hb'.ne'
      rw [abs_of_pos hb'] at hmb
      norm_num [Real.sign_of_pos hb']
      rw [abs_of_pos hb', abs_of_nonneg (by linarith)]
      ring
  · have hma := ha ha'.ne'
    rw [abs_of_pos ha'] at hma
    rcases lt_trichotomy b 0 with hb' | rfl | hb'
    · norm_num [Real.sign_of_pos ha', Real.sign_of_neg hb']
    · norm_num [Real.sign_of_pos ha']
      rw [abs_of_pos ha', abs_of_nonneg (by linarith)]
      ring
    · have hmb := hb hb'.ne'
      rw [abs_of_pos hb'] at hmb
      norm_num [Real.sign_of_pos ha', Real.sign_of_pos hb']
      rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
      ring

omit [DecidableEq V] in
/-- **The co-area bound for the bipartiteness ratio.** Every real vector `z` satisfies
`2 β(G) ∑ v, deg v |z v| ≤ ∑_{u ~ v} |z u + z v|`, the sum running over the ordered pairs of
adjacent vertices. Thus `β(G)` is also the infimum of this ratio over all real vectors with
`∑ v, deg v |z v| > 0`. -/
theorem bipartitenessRatio_mul_le (z : V → ℝ) :
    G.bipartitenessRatio * (2 * ∑ v, (G.degree v : ℝ) * |z v|) ≤
      ∑ u, ∑ v, if G.Adj u v then |z u + z v| else 0 := by
  classical
  -- Induction on the number of nonzero entries of `z`.
  induction hk : #({v | z v ≠ 0} : Finset V) using Nat.strong_induction_on generalizing z with
  | _ k ih =>
  set S : Finset V := {v | z v ≠ 0}
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have hz : z = 0 := funext fun v ↦ by_contra fun hv ↦
      notMem_empty v (hSe ▸ mem_filter.2 ⟨mem_univ v, hv⟩)
    simp [hz]
  -- Peel the smallest nonzero value `m` of `|z|` off every nonzero entry of `z`.
  obtain ⟨i₀, hi₀S, hi₀⟩ := S.exists_mem_eq_inf' hSne fun v ↦ |z v|
  set m := S.inf' hSne fun v ↦ |z v|
  have hm (v : V) (hv : z v ≠ 0) : m ≤ |z v| := S.inf'_le _ (mem_filter.2 ⟨mem_univ v, hv⟩)
  have hm0 : 0 ≤ m := hi₀ ▸ abs_nonneg _
  set s : V → ℝ := fun v ↦ Real.sign (z v)
  set z' : V → ℝ := fun v ↦ z v - m * s v
  have hsub : ({v | z' v ≠ 0} : Finset V) ⊆ S.erase i₀ := fun v hv ↦ by
    have hv' := (mem_filter.1 hv).2
    refine mem_erase.2 ⟨?_, mem_filter.2 ⟨mem_univ v, fun h ↦ hv' ?_⟩⟩
    · rintro rfl
      refine hv' ?_
      simp only [z', s, hi₀]
      rcases lt_trichotomy (z v) 0 with h | h | h <;>
        simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h]
    · simp [z', s, h, Real.sign_zero]
  have hIH := ih _ (hk ▸ (card_le_card hsub).trans_lt (card_erase_lt_of_mem hi₀S)) z' rfl
  have hs := G.bipartitenessRatio_mul_le_sign z
  have he (u v : V) : |z u + z v| = |z' u + z' v| + m * |s u + s v| :=
    abs_add_eq_abs_add_sub_sign (hm u) (hm v)
  have hd (v : V) : |z v| = |z' v| + m * |s v| := by
    simpa [Real.sign_zero] using abs_add_eq_abs_add_sub_sign (b := 0) (hm v) (absurd rfl)
  have hD : ∑ v, (G.degree v : ℝ) * |z v| =
      ∑ v, (G.degree v : ℝ) * |z' v| + m * ∑ v, (G.degree v : ℝ) * |s v| := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by rw [hd v]; ring
  have hN : (∑ u, ∑ v, if G.Adj u v then |z u + z v| else 0) =
      (∑ u, ∑ v, if G.Adj u v then |z' u + z' v| else 0) +
        m * ∑ u, ∑ v, if G.Adj u v then |s u + s v| else 0 := by
    simp only [mul_sum, ← sum_add_distrib, mul_ite, mul_zero]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by split_ifs <;> simp [he]
  rw [hD, hN]
  linear_combination hIH + m * hs

omit [DecidableEq V] in
/-- The bipartiteness ratio is at most `∑_{u ~ v} |z u + z v| / (2 ∑ v, deg v |z v|)` for every
real vector `z` with `∑ v, deg v |z v| > 0`; for `z` with entries in `{-1, 0, 1}` this is the
ratio in the definition. -/
theorem bipartitenessRatio_le_div (z : V → ℝ) (hpos : 0 < ∑ v, (G.degree v : ℝ) * |z v|) :
    G.bipartitenessRatio ≤
      (∑ u, ∑ v, if G.Adj u v then |z u + z v| else 0) / (2 * ∑ v, (G.degree v : ℝ) * |z v|) :=
  (le_div_iff₀ (mul_pos two_pos hpos)).2 (G.bipartitenessRatio_mul_le z)

/-! ### The dual Cheeger inequality -/

/-- The sum of `(x u + x v)²` over the ordered pairs of adjacent vertices is `2 xᵀ (D + A) x`. -/
private theorem sum_sum_ite_adj_add_sq (x : V → ℝ) :
    (∑ u, ∑ v, if G.Adj u v then (x u + x v) ^ 2 else 0) =
      2 * x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  rw [sum_sum_ite_adj_eq_sum_edgeFinset, dotProduct_mulVec_signlessLapMatrix_self, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring

/-- The sum of `x u² + x v²` over the ordered pairs of adjacent vertices is `2 xᵀ D x`. -/
private theorem sum_sum_ite_adj_sq_add_sq (x : V → ℝ) :
    (∑ u, ∑ v, if G.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
      2 * x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) := by
  rw [sum_sum_ite_adj_eq_sum_edgeFinset, dotProduct_mulVec_degMatrix_self, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring

/-- The pointwise estimate behind the upper bound:
`(a |a| + b |b|)² ≤ (a + b)² (|a| + |b|)²`, with equality when `a` and `b` have opposite signs. -/
private theorem sq_mul_abs_add_mul_abs_le (a b : ℝ) :
    (a * |a| + b * |b|) ^ 2 ≤ (a + b) ^ 2 * (|a| + |b|) ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg a)
      (sq_nonneg b))]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb, mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos ha hb) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- The upper bound of the dual Cheeger inequality in squared form: every real vector `x`
satisfies `β(G)² xᵀ D x ≤ 2 xᵀ (D + A) x`. -/
private theorem bipartitenessRatio_sq_mul_le (x : V → ℝ) :
    G.bipartitenessRatio ^ 2 * x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) ≤
      2 * x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  set D := x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) with hDdef
  set Q := x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)
  have hQ : 0 ≤ Q := G.dotProduct_signlessLapMatrix_mulVec_nonneg x
  have hD0 : 0 ≤ D := G.dotProduct_degMatrix_mulVec_nonneg x
  rcases hD0.eq_or_lt with hD | hD
  · rw [← hD, mul_zero]
    positivity
  -- The co-area bound at `z v = x v |x v|`, whose weighted `ℓ¹` norm is `xᵀ D x`.
  have hco := G.bipartitenessRatio_mul_le fun v ↦ x v * |x v|
  have hden : ∑ v, (G.degree v : ℝ) * |(x v * |x v|)| = D := by
    rw [hDdef, dotProduct_mulVec_degMatrix]
    exact sum_congr rfl fun v _ ↦ by rw [abs_mul, abs_abs, abs_mul_abs_self, mul_assoc]
  rw [hden] at hco
  -- The Cauchy–Schwarz inequality over the ordered pairs of adjacent vertices.
  have hCS : (∑ u, ∑ v, if G.Adj u v then |(x u * |x u| + x v * |x v|)| else 0) ^ 2 ≤
      (2 * Q) * (2 * (2 * D)) := by
    calc _ ≤ (∑ u, ∑ v, if G.Adj u v then (x u + x v) ^ 2 else 0) *
          ∑ u, ∑ v, if G.Adj u v then (|x u| + |x v|) ^ 2 else 0 := by
          simp only [← Fintype.sum_prod_type']
          refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ by split_ifs <;> positivity)
            (fun _ _ ↦ by split_ifs <;> positivity) fun p _ ↦ ?_
          split_ifs
          · rw [sq_abs]
            exact sq_mul_abs_add_mul_abs_le _ _
          · simp
      _ ≤ (2 * Q) * ∑ u, ∑ v, if G.Adj u v then 2 * (x u ^ 2 + x v ^ 2) else 0 := by
          rw [sum_sum_ite_adj_add_sq]
          gcongr with u _ v _
          split_ifs
          · nlinarith [sq_abs (x u), sq_abs (x v), sq_nonneg (|x u| - |x v|)]
          · rfl
      _ = (2 * Q) * (2 * (2 * D)) := by
          simp only [← mul_ite_zero, ← mul_sum, sum_sum_ite_adj_sq_add_sq, ← hDdef]
  have hsq := pow_le_pow_left₀ (mul_nonneg G.bipartitenessRatio_nonneg (by positivity)) hco 2
  refine le_of_mul_le_mul_right ?_ hD
  nlinarith [hsq.trans hCS]

/-- **The dual Cheeger inequality** (Trevisan). The signless bottom `σ(G)` and the bipartiteness
ratio `β(G)` of a finite simple graph satisfy `σ(G) / 2 ≤ β(G) ≤ √(2 σ(G))`. Without edges all
three quantities are `0`. -/
theorem signlessBottom_div_two_le_bipartitenessRatio :
    G.signlessBottom / 2 ≤ G.bipartitenessRatio ∧
      G.bipartitenessRatio ≤ Real.sqrt (2 * G.signlessBottom) := by
  rcases eq_or_ne G ⊥ with rfl | hG
  · simp
  constructor
  · -- A vector with entries in `{-1, 0, 1}` is admissible for `σ(G)`, with
    -- `(y u + y v)² ≤ 2 |y u + y v|` along every edge.
    refine le_bipartitenessRatio hG fun y hy ↦ ?_
    have hDy : y ⬝ᵥ (G.degMatrix ℝ *ᵥ y) = ∑ v, (G.degree v : ℝ) * |y v| := by
      rw [dotProduct_mulVec_degMatrix]
      exact sum_congr rfl fun v _ ↦ by rcases hy v with h | h | h <;> simp [h]
    have hQy : 2 * y ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ y) ≤
        2 * ∑ u, ∑ v, if G.Adj u v then |y u + y v| else 0 := by
      rw [← sum_sum_ite_adj_add_sq, mul_sum]
      gcongr with u _
      rw [mul_sum]
      gcongr with v _
      split_ifs
      · rcases hy u with h | h | h <;> rcases hy v with h' | h' | h' <;> norm_num [h, h']
      · simp
    have := G.signlessBottom_mul_le y
    rw [hDy] at this
    linarith
  · -- Squared form: `β(G)² / 2 ≤ σ(G)`.
    rw [← Real.sqrt_sq G.bipartitenessRatio_nonneg]
    refine Real.sqrt_le_sqrt ?_
    have : G.bipartitenessRatio ^ 2 / 2 ≤ G.signlessBottom :=
      le_signlessBottom hG fun x ↦ by linarith [G.bipartitenessRatio_sq_mul_le x]
    linarith

end SimpleGraph
