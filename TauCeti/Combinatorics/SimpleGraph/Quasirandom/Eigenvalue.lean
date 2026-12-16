/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.CycleHom

/-!
# C4 and EIG

For a finite graph `G` on `n` vertices and a density `p ∈ [0, 1]`, this file proves the two
implications between the `4`-cycle condition C4 and the eigenvalue condition EIG
(`SimpleGraph.IsEig`) of Chung, Graham and Wilson, with explicit tolerances and with no regularity
assumption on `G`. Both rest on the trace formula `hom(C₄, G) = ∑ᵢ λᵢ⁴`
(`SimpleGraph.card_hom_cycleGraph_eq_sum_pow`) for the sorted adjacency eigenvalues
`λ₁ ≥ ⋯ ≥ λₙ`.

* EIG implies C4: the largest eigenvalue contributes at most `(p + δ)⁴ n⁴` to `∑ᵢ λᵢ⁴`, and the
  others at most `δ² n² ∑ᵢ λᵢ² = δ² n² · 2|E| ≤ δ² n⁴`.
* C4 implies EIG, under the standing edge-density hypothesis `p - δ ≤ t(K₂, G)`, where
  `t(K₂, G) = homDensityFin ⊤ G = 2|E| / n²`: the largest eigenvalue is at least the average
  degree `t(K₂, G) n` (`SimpleGraph.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue`), so
  `λ₁⁴ ≥ max(p - δ, 0)⁴ n⁴`, which is within `4δ n⁴` of `p⁴ n⁴`. Since `∑ᵢ λᵢ⁴ ≤ (p⁴ + δ) n⁴`,
  every other eigenvalue has `λᵢ⁴ ≤ 5δ n⁴`, and `λ₁` itself lies within `(5δ)^(1/4) n` of `p n`.
  The hypotheses force `δ ≥ 0` on a nonempty vertex type, so the junk value `0` of `Real.sqrt` at
  a negative number never enters.

## Main results

* `SimpleGraph.homDensityFin_cycleGraph_four_le_of_isEig`: EIG with tolerance `δ` implies
  `t(C₄, G) ≤ (p + δ)⁴ + δ²`.
* `SimpleGraph.isEig_of_cycleGraph_four`: if `p - δ ≤ t(K₂, G)` and `t(C₄, G) ≤ p⁴ + δ`, then
  `G` satisfies EIG with tolerance `(5δ)^(1/4)`, written `√(√(5δ))`.

## References

* F. R. K. Chung, R. L. Graham and R. M. Wilson, *Quasi-random graphs*, Combinatorica **9**
  (1989), 345–362.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, proof of Theorem 3.1.1 (EIG implies C4, C4 implies EIG),
  pp. 98–99, Remark 3.1.19 and Lemma 3.1.20, p. 99.
-/

public section

open Finset TauCeti.DenseGraphLimits
open scoped unitInterval

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **EIG implies C4.** If `G` satisfies EIG with density `p` and tolerance `δ`, then the
`4`-cycle homomorphism density satisfies `t(C₄, G) ≤ (p + δ)⁴ + δ²`. On the empty vertex type
`t(C₄, G) = 0`. -/
theorem homDensityFin_cycleGraph_four_le_of_isEig (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : I} {δ : ℝ} (h : G.IsEig p δ) :
    homDensityFin (cycleGraph 4) G ≤ ((p : ℝ) + δ) ^ 4 + δ ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [homDensityFin_def, Fintype.card_eq_zero, Fintype.card_fin]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    positivity
  set n : ℝ := (Fintype.card V : ℝ)
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hl₀ : G.adjEigenvalues i₀ = G.largestEigenvalue := (largestEigenvalue_def G).symm
  -- the largest eigenvalue lies in `[0, (p + δ) n]`
  have h₀ : G.adjEigenvalues i₀ ^ 4 ≤ (((p : ℝ) + δ) * n) ^ 4 := by
    have hi := isEig_iff.1 h i₀
    rw [ite_eq_left rfl] at hi
    refine pow_le_pow_left₀ (hl₀ ▸ G.largestEigenvalue_nonneg) ?_ 4
    linarith [le_of_abs_le hi]
  -- every other eigenvalue has `λᵢ⁴ ≤ δ² n² λᵢ²`
  have h₁ (i : Fin (Fintype.card V)) (hi : i ≠ i₀) :
      G.adjEigenvalues i ^ 4 ≤ (δ * n) ^ 2 * G.adjEigenvalues i ^ 2 := by
    have hi' := isEig_iff.1 h i
    rw [ite_eq_right (fun h0 ↦ hi (Fin.ext h0)), sub_zero] at hi'
    have : G.adjEigenvalues i ^ 2 ≤ (δ * n) ^ 2 := sq_le_sq' (abs_le.1 hi').1 (abs_le.1 hi').2
    nlinarith [sq_nonneg (G.adjEigenvalues i)]
  -- `∑ λᵢ² = 2 |E| ≤ n²`
  have h₂ : ∑ i, G.adjEigenvalues i ^ 2 ≤ n ^ 2 := by
    have := homDensityFin_le_one (⊤ : SimpleGraph (Fin 2)) G
    rw [homDensityFin_top_fin_two, div_le_one (by positivity)] at this
    rw [sum_adjEigenvalues_sq]
    exact this
  rw [homDensityFin_def, card_hom_cycleGraph_eq_sum_pow G (by norm_num), Fintype.card_fin,
    div_le_iff₀ (by positivity), ← add_sum_erase _ _ (mem_univ i₀)]
  have h₃ : ∑ i ∈ univ.erase i₀, G.adjEigenvalues i ^ 4 ≤ (δ * n) ^ 2 * n ^ 2 := by
    calc ∑ i ∈ univ.erase i₀, G.adjEigenvalues i ^ 4
        ≤ ∑ i ∈ univ.erase i₀, (δ * n) ^ 2 * G.adjEigenvalues i ^ 2 :=
          sum_le_sum fun i hi ↦ h₁ i (ne_of_mem_erase hi)
      _ ≤ ∑ i, (δ * n) ^ 2 * G.adjEigenvalues i ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ (δ * n) ^ 2 * n ^ 2 := by rw [← mul_sum]; gcongr
  nlinarith [h₀, h₃]

/-! ### C4 implies EIG

The arithmetic of the tolerance is done for the eigenvalues scaled by `1 / n`: the largest one,
`l`, satisfies `p - δ ≤ l` and `0 ≤ l` (it is at least the edge density), and the scaled fourth
powers sum to at most `p⁴ + δ`. -/

/-- If `0 ≤ p`, `p - δ ≤ l` and `l⁴ ≤ p⁴ + δ`, then `δ ≥ 0`. -/
private theorem nonneg_of_sub_le_of_pow_four_le {p δ l : ℝ} (hp₀ : 0 ≤ p) (hlp : p - δ ≤ l)
    (hl₄ : l ^ 4 ≤ p ^ 4 + δ) : 0 ≤ δ := by
  by_contra! hδ
  have := pow_lt_pow_left₀ (show p < l by linarith) hp₀ (by norm_num : 4 ≠ 0)
  linarith

/-- The fourth power of `√(√x)` is `x` for `x ≥ 0`. -/
private theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : √(√x) ^ 4 = x := by
  rw [show √(√x) ^ 4 = (√(√x) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hx]

/-- The scaled largest eigenvalue: if `0 ≤ p ≤ 1`, `0 ≤ l`, `p - δ ≤ l` and `l⁴ ≤ p⁴ + δ`, then
`|l - p| ≤ (5δ)^(1/4)`. -/
private theorem abs_sub_le_sqrt_sqrt {p δ l : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hl₀ : 0 ≤ l)
    (hlp : p - δ ≤ l) (hl₄ : l ^ 4 ≤ p ^ 4 + δ) : |l - p| ≤ √(√(5 * δ)) := by
  have hδ := nonneg_of_sub_le_of_pow_four_le hp₀ hlp hl₄
  set ε := √(√(5 * δ))
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hε₄ : ε ^ 4 = 5 * δ := sqrt_sqrt_pow_four (by positivity)
  rw [abs_sub_le_iff]
  constructor
  · -- `l⁴ ≤ p⁴ + δ ≤ p⁴ + ε⁴ ≤ (p + ε)⁴`
    rw [sub_le_iff_le_add', ← pow_le_pow_iff_left₀ hl₀ (by positivity) (by norm_num : 4 ≠ 0)]
    nlinarith [pow_nonneg hp₀ 3, pow_nonneg hε 3, mul_nonneg hp₀ hε]
  · -- either `p ≤ ε ≤ l + ε`, or `ε < p ≤ 1` and then `δ = ε⁴ / 5 ≤ ε`
    rcases le_or_gt p ε with hpε | hεp
    · linarith
    · have : ε ^ 4 ≤ ε := pow_le_of_le_one hε (by linarith) (by norm_num)
      linarith

/-- A scaled nontrivial eigenvalue: if `0 ≤ p ≤ 1`, `p - δ ≤ l` and `l⁴ + x⁴ ≤ p⁴ + δ`, then
`|x| ≤ (5δ)^(1/4)`. -/
private theorem abs_le_sqrt_sqrt {p δ l x : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hlp : p - δ ≤ l)
    (h : l ^ 4 + x ^ 4 ≤ p ^ 4 + δ) : |x| ≤ √(√(5 * δ)) := by
  have hδ := nonneg_of_sub_le_of_pow_four_le hp₀ hlp (by nlinarith [pow_two_nonneg (x ^ 2)])
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (Real.sqrt_nonneg _) (by norm_num : 4 ≠ 0),
    Even.pow_abs (by decide), sqrt_sqrt_pow_four (by positivity)]
  -- `p⁴ - l⁴ ≤ 4δ`
  have h4 : p ^ 4 - l ^ 4 ≤ 4 * δ := by
    rcases le_total p l with hle | hle
    · nlinarith [pow_le_pow_left₀ hp₀ hle 4]
    rcases lt_or_ge l 0 with hl | hl₀
    · -- `p < δ`, so `p⁴ - l⁴ ≤ p⁴ ≤ p ≤ δ`
      nlinarith [pow_le_of_le_one hp₀ hp₁ (by norm_num : 4 ≠ 0), pow_two_nonneg (l ^ 2)]
    · -- `p⁴ - l⁴ ≤ 4 (p - l) max(p, l)³ ≤ 4 (p - l)` and `p - l ≤ δ`
      have h' := abs_pow_sub_pow_le p l 4
      rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg hp₀, abs_of_nonneg hl₀,
        max_eq_left hle] at h'
      norm_num at h'
      nlinarith [le_abs_self (p ^ 4 - l ^ 4),
        mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) hp₀ hp₁) (sub_nonneg.2 hle)]
  linarith

/-- **C4 implies EIG.** If the edge density satisfies `p - δ ≤ t(K₂, G)` and the `4`-cycle
homomorphism density satisfies `t(C₄, G) ≤ p⁴ + δ`, then `G` satisfies EIG with tolerance
`(5δ)^(1/4)`, written `√(√(5δ))`: the largest adjacency eigenvalue is within `(5δ)^(1/4) n` of
`p n` and every other eigenvalue has absolute value at most `(5δ)^(1/4) n`. For `δ < 0` the
hypotheses force the vertex type to be empty. -/
theorem isEig_of_cycleGraph_four (G : SimpleGraph V) [DecidableRel G.Adj] {p : I} {δ : ℝ}
    (h₂ : (p : ℝ) - δ ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) G)
    (h₄ : homDensityFin (cycleGraph 4) G ≤ (p : ℝ) ^ 4 + δ) :
    G.IsEig p √(√(5 * δ)) := by
  rw [isEig_iff]
  rcases isEmpty_or_nonempty V with hV | hV
  · intro i
    exact (Fin.cast Fintype.card_eq_zero i).elim0
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  -- the eigenvalues scaled by `1 / n`
  set μ : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i / n with hμ
  -- by the trace formula, the scaled fourth powers sum to `t(C₄, G) ≤ p⁴ + δ`
  have hsum : ∑ i, μ i ^ 4 ≤ (p : ℝ) ^ 4 + δ := by
    refine le_of_eq_of_le ?_ h₄
    rw [homDensityFin_def, card_hom_cycleGraph_eq_sum_pow G (by norm_num), Fintype.card_fin,
      sum_div]
    simp only [hμ, div_pow, n]
  -- the largest scaled eigenvalue is at least the edge density `t(K₂, G) = 2|E| / n²`
  have hμ₀ : homDensityFin (⊤ : SimpleGraph (Fin 2)) G ≤ μ i₀ := by
    have h := G.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue
    rw [homDensityFin_top_fin_two, div_le_div_iff₀ (by positivity) hn, ← largestEigenvalue_def]
    nlinarith
  have hl₀ : 0 ≤ μ i₀ := (homDensityFin_nonneg _ G).trans hμ₀
  have hp₀ := unitInterval.nonneg p
  have hp₁ := unitInterval.le_one p
  have key (i : Fin (Fintype.card V)) :
      |μ i - (if (i : ℕ) = 0 then (p : ℝ) else 0)| ≤ √(√(5 * δ)) := by
    split_ifs with hi
    · obtain rfl : i = i₀ := Fin.ext hi
      exact abs_sub_le_sqrt_sqrt hp₀ hp₁ hl₀ (h₂.trans hμ₀)
        ((single_le_sum (fun j _ ↦ by positivity) (mem_univ i₀)).trans hsum)
    · have hi' : i ≠ i₀ := fun h ↦ hi (congrArg Fin.val h)
      rw [sub_zero]
      refine abs_le_sqrt_sqrt hp₀ hp₁ (h₂.trans hμ₀) ?_
      rw [← sum_pair (f := fun j ↦ μ j ^ 4) hi'.symm]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ by positivity).trans hsum
  -- scale back by `n`
  intro i
  calc |G.adjEigenvalues i - (if (i : ℕ) = 0 then (p : ℝ) * n else 0)|
      = |(μ i - (if (i : ℕ) = 0 then (p : ℝ) else 0)) * n| := by
        simp only [hμ, sub_mul, ite_mul, zero_mul, div_mul_cancel₀ _ hn.ne']
    _ = |μ i - (if (i : ℕ) = 0 then (p : ℝ) else 0)| * n := by rw [abs_mul, abs_of_pos hn]
    _ ≤ √(√(5 * δ)) * n := mul_le_mul_of_nonneg_right (key i) hn.le

end SimpleGraph
