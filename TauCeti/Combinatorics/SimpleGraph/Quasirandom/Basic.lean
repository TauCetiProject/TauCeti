/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Topology.UnitInterval
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Quasirandom properties of a finite graph

A finite graph `G` on `n` vertices is quasirandom with density `p ∈ [0, 1]` if it looks like a
typical binomial random graph `G(n, p)`. Chung, Graham and Wilson showed that several such
properties are equivalent. This file defines four of them for a single graph, each as an explicit
inequality with a real tolerance `ε` (no sequence of graphs and no `o(1)` term):

* `SimpleGraph.IsDisc G p ε` (DISC): for all finsets `X`, `Y` of vertices, the number `e(X, Y)` of
  ordered pairs `(x, y) ∈ X × Y` with `x ~ y` is within `ε n²` of `p |X| |Y|`. Here `e(X, Y)` is the
  cardinality of Mathlib's `G.interedges X Y`; `X` and `Y` may overlap, and `e(V, V)` is twice the
  number of edges.
* `SimpleGraph.IsDiscSelf G p ε` (DISC′): the same inequality for `X = Y`.
* `SimpleGraph.IsCodeg G p ε` (CODEG): the codegrees `codeg(u, v) = |N(u) ∩ N(v)|` satisfy
  `∑ u, ∑ v, |codeg(u, v) - p² n| ≤ ε n³`, the sum over all ordered pairs, `u = v` included.
* `SimpleGraph.IsEig G p ε` (EIG): the largest adjacency eigenvalue is within `ε n` of `p n` and
  every other entry of the sorted adjacency spectrum has absolute value at most `ε n`. No
  regularity is assumed.

The remaining property of the equivalence, C4, bounds the `4`-cycle homomorphism density
`TauCeti.DenseGraphLimits.homDensityFin (cycleGraph 4) G` and needs no definition.

Each property is monotone in the tolerance and forces a nonnegative tolerance on a nonempty vertex
type. DISC implies DISC′ with the same tolerance, DISC′ implies DISC with twice the tolerance
(`SimpleGraph.IsDiscSelf.isDisc`, by polarization), and DISC fixes the edge density
`t(K₂, G) = homDensityFin ⊤ G` within the tolerance of `p`
(`SimpleGraph.IsDisc.abs_homDensityFin_top_sub_le`). `SimpleGraph.isEig_iff_largestEigenvalue`
restates EIG through `SimpleGraph.largestEigenvalue` and `SimpleGraph.nontrivialSpectralRadius`.

The complete graph on `n` vertices at `p = 1` has least tolerance `1 / n` for DISC, DISC′ and EIG,
and `(2n - 1) / n²` for CODEG (`SimpleGraph.isDisc_top_one_iff` and its companions): the diagonal
pairs `(x, x)`, which are never edges, count in `p |X| |Y|`, and for small `n` this is not
negligible.

## References

* F. R. K. Chung, R. L. Graham and R. M. Wilson, *Quasi-random graphs*, Combinatorica **9**
  (1989), 345–362.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 3.1.1.
-/

public section

open Finset TauCeti.DenseGraphLimits
open scoped unitInterval

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The definitions -/

/-- **DISC** with density `p` and tolerance `ε`: for all finsets `X` and `Y` of vertices,
`|e(X, Y) - p |X| |Y|| ≤ ε n²`, where `e(X, Y) = #(G.interedges X Y)` counts the ordered pairs
`(x, y) ∈ X × Y` with `x ~ y` and `n` is the number of vertices. -/
def IsDisc (p : I) (ε : ℝ) : Prop :=
  ∀ X Y : Finset V,
    |(#(G.interedges X Y) : ℝ) - p * #X * #Y| ≤ ε * (Fintype.card V : ℝ) ^ 2

/-- **DISC′** with density `p` and tolerance `ε`: for every finset `X` of vertices,
`|e(X, X) - p |X|²| ≤ ε n²`, where `e(X, X) = #(G.interedges X X)` counts ordered adjacent pairs
in `X`, so twice the number of edges inside `X`. -/
def IsDiscSelf (p : I) (ε : ℝ) : Prop :=
  ∀ X : Finset V, |(#(G.interedges X X) : ℝ) - p * #X ^ 2| ≤ ε * (Fintype.card V : ℝ) ^ 2

/-- **CODEG** with density `p` and tolerance `ε`: the codegrees
`codeg(u, v) = #(G.neighborFinset u ∩ G.neighborFinset v)` satisfy
`∑ u, ∑ v, |codeg(u, v) - p² n| ≤ ε n³`, the sum running over all ordered pairs of vertices,
`u = v` included (where the codegree is the degree). -/
def IsCodeg [DecidableEq V] (p : I) (ε : ℝ) : Prop :=
  ∑ u, ∑ v, |(#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) - (p : ℝ) ^ 2 * Fintype.card V|
    ≤ ε * (Fintype.card V : ℝ) ^ 3

/-- **EIG** with density `p` and tolerance `ε`: in the sorted adjacency spectrum
`SimpleGraph.adjEigenvalues`, the first (largest) entry is within `ε n` of `p n`, and every other
entry has absolute value at most `ε n`. No regularity of `G` is assumed. -/
def IsEig [DecidableEq V] (p : I) (ε : ℝ) : Prop :=
  ∀ i : Fin (Fintype.card V),
    |G.adjEigenvalues i - (if (i : ℕ) = 0 then (p : ℝ) * Fintype.card V else 0)| ≤
      ε * Fintype.card V

variable {G} {p : I} {ε ε' : ℝ}

/-- The defining inequality of `SimpleGraph.IsDisc`. -/
theorem isDisc_iff : G.IsDisc p ε ↔ ∀ X Y : Finset V,
    |(#(G.interedges X Y) : ℝ) - p * #X * #Y| ≤ ε * (Fintype.card V : ℝ) ^ 2 := Iff.rfl

/-- The defining inequality of `SimpleGraph.IsDiscSelf`. -/
theorem isDiscSelf_iff : G.IsDiscSelf p ε ↔ ∀ X : Finset V,
    |(#(G.interedges X X) : ℝ) - p * #X ^ 2| ≤ ε * (Fintype.card V : ℝ) ^ 2 := Iff.rfl

/-- The defining inequality of `SimpleGraph.IsCodeg`. -/
theorem isCodeg_iff [DecidableEq V] : G.IsCodeg p ε ↔
    ∑ u, ∑ v, |(#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) - (p : ℝ) ^ 2 * Fintype.card V|
      ≤ ε * (Fintype.card V : ℝ) ^ 3 := Iff.rfl

/-- The defining inequality of `SimpleGraph.IsEig`. -/
theorem isEig_iff [DecidableEq V] : G.IsEig p ε ↔ ∀ i : Fin (Fintype.card V),
    |G.adjEigenvalues i - (if (i : ℕ) = 0 then (p : ℝ) * Fintype.card V else 0)| ≤
      ε * Fintype.card V := Iff.rfl

/-- On a nonempty vertex type, EIG says that the largest adjacency eigenvalue is within `ε n` of
`p n` and that the nontrivial spectral radius is at most `ε n`. -/
theorem isEig_iff_largestEigenvalue [DecidableEq V] [Nonempty V] :
    G.IsEig p ε ↔ |G.largestEigenvalue - p * Fintype.card V| ≤ ε * Fintype.card V ∧
      G.nontrivialSpectralRadius ≤ ε * Fintype.card V := by
  constructor
  · intro h
    have hl := h ⟨0, Fintype.card_pos⟩
    rw [ite_eq_left rfl, ← largestEigenvalue_def] at hl
    refine ⟨hl, (G.nontrivialSpectralRadius_le_iff ((abs_nonneg _).trans hl)).2 fun i hi ↦ ?_⟩
    simpa [hi] using h i
  · rintro ⟨hl, hr⟩ i
    by_cases hi : (i : ℕ) = 0
    · obtain rfl : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi
      rwa [ite_eq_left rfl, ← largestEigenvalue_def]
    · simpa [hi] using (G.abs_adjEigenvalues_le_nontrivialSpectralRadius hi).trans hr

/-! ### Monotonicity and nonnegativity of the tolerance -/

/-- DISC is monotone in the tolerance. -/
theorem IsDisc.mono (h : G.IsDisc p ε) (hε : ε ≤ ε') : G.IsDisc p ε' := fun X Y ↦
  (h X Y).trans (mul_le_mul_of_nonneg_right hε (by positivity))

/-- DISC′ is monotone in the tolerance. -/
theorem IsDiscSelf.mono (h : G.IsDiscSelf p ε) (hε : ε ≤ ε') : G.IsDiscSelf p ε' := fun X ↦
  (h X).trans (mul_le_mul_of_nonneg_right hε (by positivity))

/-- CODEG is monotone in the tolerance. -/
theorem IsCodeg.mono [DecidableEq V] (h : G.IsCodeg p ε) (hε : ε ≤ ε') : G.IsCodeg p ε' :=
  h.trans (mul_le_mul_of_nonneg_right hε (by positivity))

/-- EIG is monotone in the tolerance. -/
theorem IsEig.mono [DecidableEq V] (h : G.IsEig p ε) (hε : ε ≤ ε') : G.IsEig p ε' := fun i ↦
  (h i).trans (mul_le_mul_of_nonneg_right hε (by positivity))

/-- On a nonempty vertex type, the tolerance of DISC is nonnegative. -/
theorem IsDisc.nonneg [Nonempty V] (h : G.IsDisc p ε) : 0 ≤ ε := by
  simpa [Fintype.card_pos] using h ∅ ∅

/-- On a nonempty vertex type, the tolerance of DISC′ is nonnegative. -/
theorem IsDiscSelf.nonneg [Nonempty V] (h : G.IsDiscSelf p ε) : 0 ≤ ε := by
  simpa [Fintype.card_pos] using h ∅

/-- On a nonempty vertex type, the tolerance of CODEG is nonnegative. -/
theorem IsCodeg.nonneg [DecidableEq V] [Nonempty V] (h : G.IsCodeg p ε) : 0 ≤ ε :=
  nonneg_of_mul_nonneg_left
    ((sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _).trans h) (by positivity)

/-- On a nonempty vertex type, the tolerance of EIG is nonnegative. -/
theorem IsEig.nonneg [DecidableEq V] [Nonempty V] (h : G.IsEig p ε) : 0 ≤ ε :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h ⟨0, Fintype.card_pos⟩)) (by positivity)

/-! ### DISC, DISC′ and the edge density -/

/-- DISC implies DISC′ with the same tolerance. -/
theorem IsDisc.isDiscSelf (h : G.IsDisc p ε) : G.IsDiscSelf p ε := fun X ↦ by
  simpa only [mul_assoc, sq] using h X X

/-- The DISC deviation of `(X, Y)` as a sum over all ordered pairs of vertices of the adjacency
indicator less `p`, cut down to `X × Y`. -/
private theorem card_interedges_sub_eq_sum_ite [DecidableEq V] (X Y : Finset V) :
    (#(G.interedges X Y) : ℝ) - p * #X * #Y =
      ∑ u, ∑ v, if u ∈ X ∧ v ∈ Y then (if G.Adj u v then 1 else 0) - (p : ℝ) else 0 := by
  simp_rw [card_interedges_sub_mul_card_mul_card, ite_and, ← ite_sum_zero, Fintype.sum_ite_mem]

/-- **DISC′ implies DISC**: if `G` satisfies DISC′ with density `p` and tolerance `ε`, then it
satisfies DISC with density `p` and tolerance `2ε`. -/
theorem IsDiscSelf.isDisc (h : G.IsDiscSelf p ε) : G.IsDisc p (2 * ε) := by
  classical
  intro X Y
  -- `S X Y` is the DISC deviation of `(X, Y)`, written over all ordered pairs of vertices
  obtain ⟨S, hS⟩ : ∃ S : Finset V → Finset V → ℝ, ∀ X Y, S X Y =
      ∑ u, ∑ v, if u ∈ X ∧ v ∈ Y then (if G.Adj u v then 1 else 0) - (p : ℝ) else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hSsymm (X Y : Finset V) : S X Y = S Y X := by
    rw [hS, hS, sum_comm]
    simp_rw [G.adj_comm, and_comm]
  -- polarization: twice the deviation of `(X, Y)` is a signed sum of the DISC′ deviations of
  -- `X ∪ Y`, `X ∩ Y`, `X \ Y` and `Y \ X`, checked pair by pair
  have key : 2 * S X Y = S (X ∪ Y) (X ∪ Y) + S (X ∩ Y) (X ∩ Y) - S (X \ Y) (X \ Y) -
      S (Y \ X) (Y \ X) := by
    rw [two_mul]
    nth_rewrite 2 [hSsymm]
    simp only [hS, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    by_cases hux : u ∈ X <;> by_cases huy : u ∈ Y <;> by_cases hvx : v ∈ X <;>
      by_cases hvy : v ∈ Y <;> simp [hux, huy, hvx, hvy]
  have hD (Z : Finset V) : |S Z Z| ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
    simpa only [sq (#Z : ℝ), ← mul_assoc, card_interedges_sub_eq_sum_ite, ← hS] using h Z
  rw [card_interedges_sub_eq_sum_ite, ← hS]
  have h₁ := abs_le.1 (hD (X ∪ Y))
  have h₂ := abs_le.1 (hD (X ∩ Y))
  have h₃ := abs_le.1 (hD (X \ Y))
  have h₄ := abs_le.1 (hD (Y \ X))
  rw [abs_le]
  constructor <;> linarith

/-- DISC fixes the edge density: if `G` satisfies DISC with density `p` and tolerance `ε` on a
nonempty vertex type, then the edge density `t(K₂, G) = homDensityFin ⊤ G` satisfies
`|t(K₂, G) - p| ≤ ε`. -/
theorem IsDisc.abs_homDensityFin_top_sub_le [Nonempty V] (h : G.IsDisc p ε) :
    |homDensityFin (⊤ : SimpleGraph (Fin 2)) G - p| ≤ ε := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
  have huniv := h univ univ
  rw [card_interedges_univ_univ, card_univ, abs_sub_le_iff] at huniv
  push_cast at huniv
  rw [homDensityFin_top_fin_two, abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm, div_le_iff₀ hn,
    le_div_iff₀ hn]
  constructor <;> linarith

/-! ### The complete graph at density one -/

section Top

/-- For a positive `n`, the inequality `n ≤ ε n²` says `1 / n ≤ ε`. -/
private theorem le_mul_sq_iff_inv_le [Nonempty V] :
    (Fintype.card V : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ↔ (Fintype.card V : ℝ)⁻¹ ≤ ε := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀ hn, sq, ← mul_assoc, le_mul_iff_one_le_left hn, mul_comm]

variable [DecidableEq V]

omit [Fintype V] in
/-- In the complete graph at density `1`, the DISC deviation of `(X, Y)` is `|X ∩ Y|`. -/
private theorem abs_card_interedges_top_sub (X Y : Finset V) :
    |(#((⊤ : SimpleGraph V).interedges X Y) : ℝ) - ((1 : I) : ℝ) * #X * #Y| = #(X ∩ Y) := by
  have h : (#((⊤ : SimpleGraph V).interedges X Y) : ℝ) + #(X ∩ Y) = #X * #Y := by
    exact_mod_cast card_interedges_top_add_card_inter X Y
  rw [Set.Icc.coe_one, one_mul, ← h, sub_add_cancel_left, abs_neg, Nat.abs_cast]

/-- The complete graph on `n ≥ 1` vertices satisfies DISC with density `1` exactly for the
tolerances `ε ≥ 1 / n`, the deviation at `X = Y = V`. -/
theorem isDisc_top_one_iff [Nonempty V] :
    (⊤ : SimpleGraph V).IsDisc 1 ε ↔ (Fintype.card V : ℝ)⁻¹ ≤ ε := by
  rw [← le_mul_sq_iff_inv_le]
  refine ⟨fun h ↦ ?_, fun h X Y ↦ ?_⟩
  · have h := h univ univ
    rwa [abs_card_interedges_top_sub, inter_self, card_univ] at h
  · rw [abs_card_interedges_top_sub]
    exact (Nat.cast_le.2 (card_le_univ _)).trans h

/-- The complete graph on `n ≥ 1` vertices satisfies DISC′ with density `1` exactly for the
tolerances `ε ≥ 1 / n`, the deviation at `X = V`. -/
theorem isDiscSelf_top_one_iff [Nonempty V] :
    (⊤ : SimpleGraph V).IsDiscSelf 1 ε ↔ (Fintype.card V : ℝ)⁻¹ ≤ ε := by
  have hX (X : Finset V) :
      |(#((⊤ : SimpleGraph V).interedges X X) : ℝ) - ((1 : I) : ℝ) * #X ^ 2| = #X := by
    simpa [sq, mul_assoc] using abs_card_interedges_top_sub X X
  rw [← le_mul_sq_iff_inv_le]
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · have h := h univ
    rwa [hX, card_univ] at h
  · rw [hX]
    exact (Nat.cast_le.2 (card_le_univ _)).trans h

/-- In the complete graph at density `1`, the codegree deviations sum to `n (2n - 1)`: the
codegree of `u` and `v` is `n - |{u, v}|`. -/
private theorem sum_sum_abs_card_inter_neighborFinset_top :
    ∑ u, ∑ v, |(#((⊤ : SimpleGraph V).neighborFinset u ∩ (⊤ : SimpleGraph V).neighborFinset v) :
      ℝ) - ((1 : I) : ℝ) ^ 2 * Fintype.card V| =
        Fintype.card V * (2 * Fintype.card V - 1) := by
  have hpair (u v : V) : (#({u, v} : Finset V) : ℝ) = 2 - if v = u then 1 else 0 := by
    by_cases huv : v = u
    · subst huv
      norm_num
    · rw [card_pair (Ne.symm huv), ite_eq_right huv]
      norm_num
  have h (u v : V) :
      |(#((⊤ : SimpleGraph V).neighborFinset u ∩ (⊤ : SimpleGraph V).neighborFinset v) : ℝ) -
        ((1 : I) : ℝ) ^ 2 * Fintype.card V| = 2 - if v = u then 1 else 0 := by
    -- the common neighbours of `u` and `v` in `⊤` are the vertices outside `{u, v}`
    have hcard : (#((⊤ : SimpleGraph V).neighborFinset u ∩ (⊤ : SimpleGraph V).neighborFinset v) :
        ℝ) + #({u, v} : Finset V) = Fintype.card V := by
      rw [neighborFinset_top, neighborFinset_top, ← compl_union, ← insert_eq]
      exact_mod_cast card_compl_add_card _
    rw [← hpair, ← hcard]
    simp
  simp_rw [h]
  simp [sum_sub_distrib]
  ring

/-- The complete graph on `n ≥ 1` vertices satisfies CODEG with density `1` exactly for the
tolerances `ε ≥ (2n - 1) / n²`: each diagonal pair deviates by `1`, each other pair by `2`. -/
theorem isCodeg_top_one_iff [Nonempty V] :
    (⊤ : SimpleGraph V).IsCodeg 1 ε ↔
      (2 * Fintype.card V - 1) / (Fintype.card V : ℝ) ^ 2 ≤ ε := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [isCodeg_iff, sum_sum_abs_card_inter_neighborFinset_top, div_le_iff₀ (by positivity),
    show ε * (Fintype.card V : ℝ) ^ 3 = Fintype.card V * (ε * Fintype.card V ^ 2) by ring,
    mul_le_mul_iff_right₀ hn]

/-- The complete graph on `n ≥ 1` vertices satisfies EIG with density `1` exactly for the
tolerances `ε ≥ 1 / n`: its sorted adjacency spectrum is `n - 1, -1, …, -1`. -/
theorem isEig_top_one_iff [Nonempty V] :
    (⊤ : SimpleGraph V).IsEig 1 ε ↔ (Fintype.card V : ℝ)⁻¹ ≤ ε := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hi (i : Fin (Fintype.card V)) :
      |(⊤ : SimpleGraph V).adjEigenvalues i -
        (if (i : ℕ) = 0 then ((1 : I) : ℝ) * Fintype.card V else 0)| = 1 := by
    by_cases h : (i : ℕ) = 0
    · obtain rfl : i = ⟨0, Fintype.card_pos⟩ := Fin.ext h
      rw [← largestEigenvalue_def, largestEigenvalue_top]
      simp
    · simp [adjEigenvalues_top_of_ne_zero h, h]
  rw [inv_le_iff_one_le_mul₀ hn, isEig_iff]
  simp_rw [hi]
  exact ⟨fun h ↦ h ⟨0, Fintype.card_pos⟩, fun h _ ↦ h⟩

end Top

end SimpleGraph
