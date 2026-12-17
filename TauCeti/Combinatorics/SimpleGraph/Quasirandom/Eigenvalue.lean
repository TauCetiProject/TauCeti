/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.CycleHom

/-!
# EIG implies C4

If a finite graph `G` on `n` vertices satisfies the eigenvalue condition EIG with density `p` and
tolerance `δ` (`SimpleGraph.IsEig`), then its `4`-cycle homomorphism density satisfies
`t(C₄, G) ≤ (p + δ)⁴ + δ²`. By the trace formula `hom(C₄, G) = ∑ᵢ λᵢ⁴`
(`SimpleGraph.card_hom_cycleGraph_eq_sum_pow`), the largest eigenvalue contributes at most
`(p + δ)⁴ n⁴`, and the others at most `δ² n² ∑ᵢ λᵢ² = δ² n² · 2|E| ≤ δ² n⁴`. No regularity of `G`
is assumed.

## Main results

* `SimpleGraph.homDensityFin_cycleGraph_four_le_of_isEig`: EIG with tolerance `δ` implies
  `t(C₄, G) ≤ (p + δ)⁴ + δ²`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, proof of Theorem 3.1.1 (EIG implies C4), pp. 98–99, and
  Remark 3.1.19, p. 99.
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

end SimpleGraph
