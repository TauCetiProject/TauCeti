/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
public import TauCeti.Probability.Distributions.Gaussian.Stein.DependencyGraph
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Finset.Powerset
import TauCeti.Data.Finset.Sym

/-!
# Normal approximation of the triangle count of `G(n, p)`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices, let
`q = p³` and `s² = Var T = C(n, 3) q (1 - q + 3 (n - 3) p² (1 - p))` with `s > 0`. Then the law
of `(T - C(n, 3) q) / s` is within

  `(3n - 8)² s⁻³ C(n, 3) q (1 - q) ((1 - q)² + q²)`
  `  + 4 (3n - 8)^(3/2) (√π s²)⁻¹ √(C(n, 3) q (1 - q) ((1 - q)³ + q³))`

of the standard normal law in the `1`-Wasserstein distance. For fixed `0 < p < 1` the bound is of
order `1 / n`.

The count is the sum over the three-element sets `α` of vertices of the indicator `Y_α` that `α` is
a triangle. Each `Y_α` reads the three edge indicators of `α`, and the edge indicators of `G(V, p)`
are independent, so the variable model `TauCeti.Probability.isDependencyGraph_of_measurable` gives
the centred indicators `Y_α - q` a dependency graph: `α` is joined to the `β` sharing an edge with
it. These are `α` itself and the `3 (n - 3)` sets sharing two vertices with it, so every
neighbourhood has `3n - 8` elements. The centred indicators take the value `1 - q` with probability
`q` and `-q` otherwise, which gives their third and fourth absolute moments, and the bound follows
from `TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph`.

## Main results

* `TauCeti.Probability.wassersteinEDist_triangleCount_le`: the normal approximation.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, §3.2.1,
  pp. 15–16, which applies its Theorem 3.5 with the constant `√26` in place of `4`.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval Finset SimpleGraph

namespace TauCeti.Probability

variable {V : Type*} [Fintype V] (p : I)

/-- The three-element sets of vertices, the index type of the triangle indicators. -/
private abbrev Triple (V : Type*) [Fintype V] : Type _ :=
  ↥((univ : Finset V).powersetCard 3)

/-- The pairs of distinct vertices of a finset `s`: the edges a triangle on `s` consists of. -/
private abbrev pairs [DecidableEq V] (s : Finset V) : Finset (Sym2 V) :=
  {e ∈ s.sym2 | ¬e.IsDiag}

/-- The centred indicator that a three-element set of vertices is a triangle. -/
private noncomputable def centredTriangle (α : Triple V) (G : SimpleGraph V) : ℝ :=
  {H : SimpleGraph V | H.IsClique (α.val : Set V)}.indicator 1 G - (p : ℝ) ^ 3

/-- The expectation of a function of a centred triangle indicator: it takes the value `1 - q`
with probability `q = p³` and the value `-q` otherwise. -/
private theorem integral_comp_centredTriangle (α : Triple V) (g : ℝ → ℝ) :
    ∫ G, g (centredTriangle p α G) ∂G(V, p) =
      (p : ℝ) ^ 3 * g (1 - (p : ℝ) ^ 3) + (1 - (p : ℝ) ^ 3) * g (-(p : ℝ) ^ 3) := by
  set A := {H : SimpleGraph V | H.IsClique (α.val : Set V)}
  have hA : G(V, p).real A = (p : ℝ) ^ 3 := by
    rw [binomialRandom_real_setOf_isClique, (mem_powersetCard.1 α.property).2]
    rfl
  have hg : ∀ G, g (centredTriangle p α G) =
      g (-(p : ℝ) ^ 3) + (g (1 - (p : ℝ) ^ 3) - g (-(p : ℝ) ^ 3)) * A.indicator 1 G := fun G ↦ by
    by_cases hG : G ∈ A <;> simp [centredTriangle, A, hG]
  rw [integral_congr_ae (.of_forall hg), integral_add (integrable_const _) .of_finite,
    integral_const, integral_const_mul, integral_indicator_one .of_discrete, hA]
  simp only [probReal_univ, one_smul]
  ring

/-- The triangle indicators are centred. -/
private theorem integral_centredTriangle (α : Triple V) :
    ∫ G, centredTriangle p α G ∂G(V, p) = 0 := by
  have h := integral_comp_centredTriangle p α id
  simp only [id_eq] at h
  rw [h]
  ring

omit [Fintype V] in
/-- Two finsets share a pair of distinct elements only if they share at least two elements. -/
private theorem two_le_card_inter_of_not_disjoint [DecidableEq V] {s t : Finset V}
    (h : ¬ Disjoint (pairs s) (pairs t)) : 2 ≤ #(s ∩ t) := by
  have hst : pairs s ∩ pairs t = pairs (s ∩ t) := by
    rw [pairs, pairs, pairs, sym2_inter, filter_inter_distrib]
  rw [not_disjoint_iff_nonempty_inter, hst] at h
  have h2 := h.card_pos
  rw [card_sym2_filter_not_isDiag] at h2
  by_contra hlt
  exact h2.ne' (Nat.choose_eq_zero_of_lt (not_le.1 hlt))

/-- The centred triangle indicators have the dependency graph joining two triangles that share an
edge. This is the variable model on the independent edge indicators of `G(V, p)`. -/
private theorem isDependencyGraph_centredTriangle [DecidableEq V] :
    IsDependencyGraph G(V, p) (centredTriangle p)
      (fun α : Triple V ↦
        insert α (univ.filter fun β ↦ ¬ Disjoint (pairs α.val) (pairs β.val))) := by
  classical
  refine isDependencyGraph_of_measurable (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet)
    measurable_mem_edgeSet_apply (iIndepFun_mem_edgeSet_binomialRandom p)
    (fun α : Triple V ↦ pairs α.val) _ fun α ↦ ?_
  -- the σ-algebra of the edge indicators of `α` is pulled back along their restriction to `α`
  have hσ := blockSigma_coe_eq_comap_finset_restrict
    (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) (pairs α.val)
  rw [blockSigma_def] at hσ
  simp only [Finset.mem_coe] at hσ
  rw [hσ]
  have heq : centredTriangle p α = (fun z : pairs α.val → Prop ↦
      (if ∀ e, z e then (1 : ℝ) else 0) - (p : ℝ) ^ 3) ∘
        fun G ↦ (pairs α.val).restrict fun e ↦ e ∈ G.edgeSet := by
    funext G
    simp only [centredTriangle, Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      isClique_iff_filter_sym2_subset_edgeSet, Pi.one_apply, Finset.restrict]
    congr 2
    exact propext ⟨fun h e ↦ h e.property, fun h e he ↦ h ⟨e, he⟩⟩
  rw [heq]
  exact (measurable_of_finite _).comp (comap_measurable _)

/-- Every three-element set shares an edge with at most `3n - 8` three-element sets, itself
included: the other ones share two of its vertices and contain one of the `n - 3` others. -/
private theorem card_neighbourhood_le [DecidableEq V] (α : Triple V) :
    #(insert α (univ.filter fun β : Triple V ↦ ¬ Disjoint (pairs α.val) (pairs β.val))) ≤
      3 * Fintype.card V - 8 := by
  have hα := (mem_powersetCard.1 α.property).2
  have hn : 3 ≤ Fintype.card V := hα ▸ card_le_univ α.val
  set S := (univ : Finset V).powersetCard 3
  have hmaps : ∀ β ∈ insert α
      (univ.filter fun β : Triple V ↦ ¬ Disjoint (pairs α.val) (pairs β.val)),
      β.val ∈ S.filter fun u ↦ 2 ≤ #(u ∩ α.val) := fun β hβ ↦ by
    refine mem_filter.2 ⟨β.property, ?_⟩
    rcases mem_insert.1 hβ with rfl | hβ
    · rw [inter_self, hα]
      norm_num
    · rw [inter_comm]
      exact two_le_card_inter_of_not_disjoint (mem_filter.1 hβ).2
  refine (card_le_card_of_injOn Subtype.val hmaps Subtype.val_injective.injOn).trans ?_
  -- a three-element set meets `α` in at least two points exactly when it meets it in two or three
  have hsplit : (S.filter fun u ↦ 2 ≤ #(u ∩ α.val)) ⊆
      (S.filter fun u ↦ #(u ∩ α.val) = 2) ∪ (S.filter fun u ↦ #(u ∩ α.val) = 3) := fun u hu ↦ by
    obtain ⟨hu, h2⟩ := mem_filter.1 hu
    have h3 : #(u ∩ α.val) ≤ 3 :=
      (card_le_card inter_subset_left).trans (mem_powersetCard.1 hu).2.le
    rw [mem_union, mem_filter, mem_filter]
    exact (by omega : #(u ∩ α.val) = 2 ∨ #(u ∩ α.val) = 3).imp (⟨hu, ·⟩) (⟨hu, ·⟩)
  refine (card_le_card hsplit).trans ((card_union_le _ _).trans ?_)
  rw [card_filter_powersetCard_card_inter _ _ (by norm_num),
    card_filter_powersetCard_card_inter _ _ le_rfl, univ_inter, hα, ← compl_eq_univ_sdiff,
    card_compl, hα]
  simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right]
  norm_num
  omega

/-- The sum of the centred triangle indicators is the centred triangle count. -/
private theorem sum_centredTriangle (G : SimpleGraph V) :
    ∑ α : Triple V, centredTriangle p α G =
      G.triangleCount - (Fintype.card V).choose 3 * (p : ℝ) ^ 3 := by
  simp only [centredTriangle]
  rw [sum_sub_distrib, sum_coe_sort (f := fun α : Finset V ↦
    {H : SimpleGraph V | H.IsClique (α : Set V)}.indicator (1 : SimpleGraph V → ℝ) G),
    ← triangleCount_eq_sum_indicator, sum_const, card_univ, Fintype.card_coe, card_powersetCard,
    card_univ, nsmul_eq_mul]

/-- **Normal approximation of the triangle count of `G(n, p)`.** Let `T` be the number of
triangles of `G(V, p)` on `n` vertices, let `q = p³`, and let `s > 0` with
`s² = C(n, 3) q (1 - q + 3 (n - 3) p² (1 - p))`, the variance of `T`
(`SimpleGraph.variance_triangleCount`). Then the law of `(T - C(n, 3) q) / s` is within
`(3n - 8)² s⁻³ C(n, 3) q (1 - q) ((1 - q)² + q²)` +
`4 (3n - 8)^(3/2) (√π s²)⁻¹ √(C(n, 3) q (1 - q) ((1 - q)³ + q³))`
of the standard normal law in the `1`-Wasserstein distance.

For `n ≥ 3` and `0 < p < 1` one can take `s = √(Var T)`, which is positive by
`SimpleGraph.variance_triangleCount_pos`. -/
theorem wassersteinEDist_triangleCount_le {s : ℝ} (hs : 0 < s)
    (hvar : s ^ 2 = (Fintype.card V).choose 3 * (p : ℝ) ^ 3 *
      (1 - (p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p))) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.triangleCount : ℝ) - (Fintype.card V).choose 3 * (p : ℝ) ^ 3) / s)
        (gaussianReal 0 1) ≤
      ENNReal.ofReal ((3 * (Fintype.card V : ℝ) - 8) ^ 2 / s ^ 3 *
          ((Fintype.card V).choose 3 * (p : ℝ) ^ 3 * (1 - (p : ℝ) ^ 3) *
            ((1 - (p : ℝ) ^ 3) ^ 2 + ((p : ℝ) ^ 3) ^ 2)) +
        4 * (3 * (Fintype.card V : ℝ) - 8) ^ (3 / 2 : ℝ) / (√π * s ^ 2) *
          √((Fintype.card V).choose 3 * (p : ℝ) ^ 3 * (1 - (p : ℝ) ^ 3) *
            ((1 - (p : ℝ) ^ 3) ^ 3 + ((p : ℝ) ^ 3) ^ 3))) := by
  classical
  -- with fewer than three vertices the variance vanishes, so `s > 0` forces `n ≥ 3`
  have hn : 3 ≤ Fintype.card V := by
    by_contra h
    rw [Nat.choose_eq_zero_of_lt (not_le.1 h), Nat.cast_zero, zero_mul, zero_mul] at hvar
    exact hs.ne' (pow_eq_zero_iff two_ne_zero |>.1 hvar)
  have hsum : (fun G ↦ ∑ α : Triple V, centredTriangle p α G) =
      fun G ↦ (G.triangleCount : ℝ) - (Fintype.card V).choose 3 * (p : ℝ) ^ 3 :=
    funext (sum_centredTriangle p)
  have hvar' : Var[fun G ↦ ∑ α : Triple V, centredTriangle p α G; G(V, p)] = s ^ 2 := by
    rw [hsum, variance_sub_const .of_discrete, variance_triangleCount, hvar]
  have key := wassersteinEDist_le_of_isDependencyGraph (isDependencyGraph_centredTriangle p)
    (fun _ ↦ .of_discrete) (integral_centredTriangle p) hs hvar' card_neighbourhood_le
  have hD : ((3 * Fintype.card V - 8 : ℕ) : ℝ) = 3 * Fintype.card V - 8 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcard : (Fintype.card (Triple V) : ℝ) = (Fintype.card V).choose 3 := by
    rw [Fintype.card_coe, card_powersetCard, card_univ]
  have h3 (α : Triple V) := integral_comp_centredTriangle p α fun x ↦ |x| ^ 3
  have h4 (α : Triple V) := integral_comp_centredTriangle p α fun x ↦ x ^ 4
  simp only [sum_centredTriangle, hD, h3, h4, sum_const, card_univ, nsmul_eq_mul, hcard] at key
  refine key.trans_eq ?_
  congr 1
  have hq₀ : 0 ≤ (p : ℝ) ^ 3 := pow_nonneg (unitInterval.nonneg p) 3
  have hq₁ : (p : ℝ) ^ 3 ≤ 1 := pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p)
  rw [abs_of_nonneg (sub_nonneg.2 hq₁), abs_neg, abs_of_nonneg hq₀]
  ring_nf

end TauCeti.Probability
