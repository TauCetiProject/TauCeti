/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
public import TauCeti.Probability.Distributions.Gaussian.Stein.DependencyGraph
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Finset.Powerset
import TauCeti.Data.Finset.Sym
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique

/-!
# Normal approximation of the triangle count of `G(n, p)`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices, let
`q = p³` and `s² = Var T = C(n, 3) q (1 - q + 3 (n - 3) p² (1 - p))` with `s > 0`. Then the law
of `(T - C(n, 3) q) / s` is within

  `(3n - 8)² s⁻³ C(n, 3) q (1 - q) ((1 - q)² + q²)`
  `  + 4 (3n - 8)^(3/2) (√π s²)⁻¹ √(C(n, 3) q (1 - q) ((1 - q)³ + q³))`

of the standard normal law in the `1`-Wasserstein distance.

For `n ≥ 3` and `0 < p < 1` this is at most `31 / (n √(p⁹ (1 - p)))`, so for fixed `p` the distance
is of order `1 / n`, and it tends to `0` whenever `n² p⁹ (1 - p) → ∞`. In particular the triangle
count is asymptotically normal when `n ^ α p` tends to a positive constant for some
`0 < α < 2 / 9`.

The count is the sum over the three-element sets `α` of vertices of the indicator `Y_α` that `α` is
a triangle. Each `Y_α` reads the three edge indicators of `α`, and the edge indicators of `G(V, p)`
are independent, so the variable model `TauCeti.Probability.isDependencyGraph_of_measurable` gives
the centred indicators `Y_α - q` a dependency graph: `α` is joined to the `β` sharing an edge with
it. These are `α` itself and the `3 (n - 3)` sets sharing two vertices with it, so every
neighbourhood has `3n - 8` elements. The centred indicators take the value `1 - q` with probability
`q` and `-q` otherwise, which gives their third and fourth absolute moments, and the bound follows
from `TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph`.

## Main results

* `TauCeti.Probability.wassersteinEDist_triangleCount_le`: the normal approximation;
* `TauCeti.Probability.wassersteinEDist_triangleCount_le_div`: the bound
  `31 / (n √(p⁹ (1 - p)))`;
* `TauCeti.Probability.tendsto_wassersteinEDist_triangleCount`: the central limit theorem when
  `n² p⁹ (1 - p) → ∞`, and `TauCeti.Probability.tendsto_wassersteinEDist_triangleCount_of_rpow`:
  its case `n ^ α p → c > 0` with `0 < α < 2 / 9`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, §3.2.1,
  pp. 15–16, which applies its Theorem 3.5 with the constant `√26` in place of `4`.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval Finset SimpleGraph Filter
open scoped Topology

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
  -- the indicator of `A` has the Bernoulli law with parameter `P(A) = q`
  have hlaw := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := G(V, p))
    (MeasurableSet.of_discrete (s := A)).nullMeasurableSet
  have h := hlaw.integral_comp (f := fun x ↦ g (x - (p : ℝ) ^ 3))
    (integrable_bernoulliMeasure _ _ _ _).aestronglyMeasurable
  simp only [Function.comp_def, integral_bernoulliMeasure, hA, smul_eq_mul, zero_sub] at h
  exact h

/-- The triangle indicators are centred. -/
private theorem integral_centredTriangle (α : Triple V) :
    ∫ G, centredTriangle p α G ∂G(V, p) = 0 := by
  have h := integral_comp_centredTriangle p α id
  simp only [id_eq] at h
  rw [h]
  ring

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
      exact not_le.1 (mt disjoint_filter_sym2_not_isDiag_iff.2 (mem_filter.1 hβ).2)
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

/-- The largest neighbourhood of the triangle indicators is small compared with their number:
`n² (3 n - 8) ≤ 19 C(n, 3)` for `n ≥ 3`. -/
private theorem sq_mul_le_choose_three {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 2 * (3 * n - 8) ≤ 19 * (n.choose 3 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : (6 : ℝ) * ((m + 3).choose 3 : ℝ) = (m + 3) * (m + 2) * (m + 1) := by
    exact_mod_cast Nat.six_mul_choose_three m
  have hm : (0 : ℝ) ≤ (m : ℝ) * (m - 3) + 20 := by nlinarith [sq_nonneg ((m : ℝ) - 3 / 2)]
  push_cast
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 3) hm]

section Rate

variable {n c D x s : ℝ}

/-- The failure probability of a triangle is at most the expected number of its missing edges. -/
private theorem one_sub_cube_le (hx₀ : 0 ≤ x) : 1 - x ^ 3 ≤ 3 * (1 - x) := by
  nlinarith [mul_nonneg (sq_nonneg (1 - x)) (by linarith : 0 ≤ x + 2)]

/-- The third-moment term of the bound for the triangle count, in terms of the number `n` of
vertices and the edge probability `x`. Here `c` is the number of triangle indicators, `D` the size
of a neighbourhood and `s²` the variance. -/
private theorem third_moment_term_le (hn : 0 < n) (hc : 0 < c) (hD : 0 < D) (hx₀ : 0 < x)
    (hx₁ : x < 1) (hs : 0 < s) (hcD : n ^ 2 * D ≤ 19 * c)
    (hlow : c * D * x ^ 5 * (1 - x) ≤ s ^ 2) :
    D ^ 2 / s ^ 3 * (c * x ^ 3 * (1 - x ^ 3) * ((1 - x ^ 3) ^ 2 + (x ^ 3) ^ 2)) ≤
      3 * √19 / (n * √(x ^ 9 * (1 - x))) := by
  have := sub_pos.2 hx₁
  have hq₀ : 0 < x ^ 3 := by positivity
  have hq₁ : x ^ 3 ≤ 1 := pow_le_one₀ hx₀.le hx₁.le
  have hq := one_sub_cube_le hx₀.le
  have hmom : (1 - x ^ 3) * ((1 - x ^ 3) ^ 2 + (x ^ 3) ^ 2) ≤ 3 * (1 - x) :=
    (mul_le_of_le_one_right (sub_nonneg.2 hq₁) (by nlinarith)).trans hq
  -- the comparison of squares, by `s⁶ ≥ (c D x⁵ (1 - x))³`
  have key : D ^ 2 * (c * x ^ 3 * (1 - x)) * (n * √(x ^ 9 * (1 - x))) ≤ √19 * s ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ = c ^ 2 * D ^ 3 * x ^ 15 * (1 - x) ^ 3 * (n ^ 2 * D) := by
          rw [mul_pow, mul_pow n, Real.sq_sqrt (by positivity)]
          ring
      _ ≤ c ^ 2 * D ^ 3 * x ^ 15 * (1 - x) ^ 3 * (19 * c) := by gcongr
      _ = 19 * (c * D * x ^ 5 * (1 - x)) ^ 3 := by ring
      _ ≤ 19 * (s ^ 2) ^ 3 := by gcongr
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          ring
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = D ^ 2 * (c * x ^ 3 * ((1 - x ^ 3) * ((1 - x ^ 3) ^ 2 + (x ^ 3) ^ 2))) *
        (n * √(x ^ 9 * (1 - x))) := by ring
    _ ≤ D ^ 2 * (c * x ^ 3 * (3 * (1 - x))) * (n * √(x ^ 9 * (1 - x))) := by gcongr
    _ = 3 * (D ^ 2 * (c * x ^ 3 * (1 - x)) * (n * √(x ^ 9 * (1 - x)))) := by ring
    _ ≤ 3 * (√19 * s ^ 3) := by gcongr
    _ = _ := by ring

/-- The fourth-moment term of the bound for the triangle count, with the notation of
`third_moment_term_le`. -/
private theorem fourth_moment_term_le (hn : 0 < n) (hc : 0 < c) (hD : 0 < D) (hx₀ : 0 < x)
    (hx₁ : x < 1) (hs : 0 < s) (hcD : n ^ 2 * D ≤ 19 * c)
    (hlow : c * D * x ^ 5 * (1 - x) ≤ s ^ 2) :
    4 * D ^ (3 / 2 : ℝ) / (√π * s ^ 2) *
        √(c * x ^ 3 * (1 - x ^ 3) * ((1 - x ^ 3) ^ 3 + (x ^ 3) ^ 3)) ≤
      4 * √19 / (n * √(x ^ 9 * (1 - x))) := by
  have := sub_pos.2 hx₁
  have hq₀ : 0 < x ^ 3 := by positivity
  have hq₁ : x ^ 3 ≤ 1 := pow_le_one₀ hx₀.le hx₁.le
  have hq := one_sub_cube_le hx₀.le
  have hmom : (1 - x ^ 3) * ((1 - x ^ 3) ^ 3 + (x ^ 3) ^ 3) ≤ 3 * (1 - x) :=
    (mul_le_of_le_one_right (sub_nonneg.2 hq₁) (by nlinarith)).trans hq
  -- the comparison of squares, by `s⁴ ≥ (c D x⁵ (1 - x))²` and `π ≥ 3`
  have key : D * √D * √(c * x ^ 3 * (3 * (1 - x))) * (n * √(x ^ 9 * (1 - x))) ≤
      √19 * (√π * s ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ = 3 * c * D ^ 2 * x ^ 10 * (1 - x) ^ 2 * (n ^ 2 * D) * x ^ 2 := by
          simp only [mul_pow]
          rw [Real.sq_sqrt hD.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
      _ ≤ 3 * c * D ^ 2 * x ^ 10 * (1 - x) ^ 2 * (19 * c) * 1 := by
          gcongr
          exact pow_le_one₀ hx₀.le hx₁.le
      _ = 19 * (3 * (c * D * x ^ 5 * (1 - x)) ^ 2) := by ring
      _ ≤ 19 * (π * (s ^ 2) ^ 2) := by
          gcongr
          exact pi_gt_three.le
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt pi_pos.le]
  rw [rpow_three_div_two_eq_mul_sqrt, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc (c * x ^ 3)]
  calc _ ≤ 4 * (D * √D) * √(c * x ^ 3 * (3 * (1 - x))) * (n * √(x ^ 9 * (1 - x))) := by gcongr
    _ = 4 * (D * √D * √(c * x ^ 3 * (3 * (1 - x))) * (n * √(x ^ 9 * (1 - x)))) := by ring
    _ ≤ 4 * (√19 * (√π * s ^ 2)) := by gcongr
    _ = _ := by ring

end Rate

/-- **The rate of the normal approximation of the triangle count.** On `n ≥ 3` vertices and for
`0 < p < 1`, the standardized number of triangles of `G(V, p)` is within
`31 / (n √(p⁹ (1 - p)))` of the standard normal law in the `1`-Wasserstein distance. For fixed `p`
this is of order `1 / n`. -/
theorem wassersteinEDist_triangleCount_le_div (hn : 3 ≤ Fintype.card V) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.triangleCount : ℝ) - (Fintype.card V).choose 3 * (p : ℝ) ^ 3) /
          √Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)])
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (31 / (Fintype.card V * √((p : ℝ) ^ 9 * (1 - p)))) := by
  have hv := variance_triangleCount_pos p hn hp₀ hp₁
  have hlow := choose_three_mul_le_variance_triangleCount (V := V) p
  have hs := Real.sqrt_pos.2 hv
  have hs2 := Real.sq_sqrt hv.le
  refine (wassersteinEDist_triangleCount_le p hs (hs2.trans (variance_triangleCount p))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hcD := sq_mul_le_choose_three hn
  set s := √Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)]
  rw [← hs2] at hlow
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hc : (0 : ℝ) < (Fintype.card V).choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hD : (0 : ℝ) < 3 * Fintype.card V - 8 := by linarith
  have h₁ := third_moment_term_le (by linarith) hc hD hp₀ hp₁ hs hcD hlow
  have h₂ := fourth_moment_term_le (by linarith) hc hD hp₀ hp₁ hs hcD hlow
  have h19 : √19 ≤ 4.4 := Real.sqrt_le_iff.2 (by norm_num)
  have : 0 < Fintype.card V * √((p : ℝ) ^ 9 * (1 - p)) := by
    have := sub_pos.2 hp₁
    positivity
  calc _ ≤ 7 * √19 / (Fintype.card V * √((p : ℝ) ^ 9 * (1 - p))) := by
        refine (add_le_add h₁ h₂).trans_eq ?_
        ring
    _ ≤ _ := by
        gcongr
        linarith

/-- **The central limit theorem for the triangle count of `G(n, p)`.** If `n² p⁹ (1 - p) → ∞`, then
the standardized number of triangles of `G(n, p)` tends to the standard normal law in the
`1`-Wasserstein distance. -/
theorem tendsto_wassersteinEDist_triangleCount {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, Fintype (V i)] {p : ι → I}
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) ^ 2 * ((p i : ℝ) ^ 9 * (1 - p i))) l atTop) :
    Tendsto (fun i ↦ wassersteinEDist 1 (G(V i, p i).map fun G ↦
        ((G.triangleCount : ℝ) - (Fintype.card (V i)).choose 3 * (p i : ℝ) ^ 3) /
          √Var[fun G ↦ (G.triangleCount : ℝ); G(V i, p i)])
        (gaussianReal 0 1)) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal
      (31 / √((Fintype.card (V i) : ℝ) ^ 2 * ((p i : ℝ) ^ 9 * (1 - p i))))) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal ((tendsto_sqrt_atTop.comp h).const_div_atTop 31)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h.eventually_gt_atTop 4] with i hi
  have hp₀ : 0 ≤ (p i : ℝ) := unitInterval.nonneg (p i)
  have hp₁ : 0 ≤ 1 - (p i : ℝ) := one_sub_nonneg (p i)
  have hle : (p i : ℝ) ^ 9 * (1 - p i) ≤ 1 :=
    (mul_le_of_le_one_left hp₁ (pow_le_one₀ hp₀ (unitInterval.le_one (p i)))).trans
      (sub_le_self 1 hp₀)
  have hn : 3 ≤ Fintype.card (V i) := by
    by_contra! hlt
    have : (Fintype.card (V i) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
    nlinarith [sq_nonneg (Fintype.card (V i) : ℝ)]
  have hne₀ : (p i : ℝ) ≠ 0 := fun h0 ↦ by norm_num [h0] at hi
  have hne₁ : 1 - (p i : ℝ) ≠ 0 := fun h0 ↦ by norm_num [h0] at hi
  refine (wassersteinEDist_triangleCount_le_div (p i) hn (hp₀.lt_of_ne' hne₀)
    (sub_pos.1 (hp₁.lt_of_ne' hne₁))).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **Asymptotic normality of the triangle count for `p` of order `n ^ (-α)`.** If `n ^ α p` tends
to a positive constant for some `0 < α < 2 / 9`, then the standardized number of triangles of
`G(n, p)` tends to the standard normal law in the `1`-Wasserstein distance. -/
theorem tendsto_wassersteinEDist_triangleCount_of_rpow {p : ℕ → I} {α c : ℝ} (hα₀ : 0 < α)
    (hα : α < 2 / 9) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ wassersteinEDist 1 (G(Fin n, p n).map fun G ↦
        ((G.triangleCount : ℝ) - n.choose 3 * (p n : ℝ) ^ 3) /
          √Var[fun G ↦ (G.triangleCount : ℝ); G(Fin n, p n)])
        (gaussianReal 0 1)) atTop (𝓝 0) := by
  have hpow {b : ℝ} (hb : 0 < b) : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
      refine (h.div_atTop (hpow hα₀)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
    simpa using h0.const_sub 1
  have key := (hpow (b := 2 - 9 * α) (by linarith)).atTop_mul_pos (by positivity : 0 < c ^ 9 * 1)
    ((h.pow 9).mul hp)
  have := tendsto_wassersteinEDist_triangleCount (V := fun n ↦ Fin n) (p := p) (l := atTop) <| by
    refine key.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Fintype.card_fin, mul_pow, ← rpow_mul_natCast hn.le, rpow_sub hn, mul_comm α]
    norm_num
    field_simp
  simpa only [Fintype.card_fin] using this

end TauCeti.Probability
