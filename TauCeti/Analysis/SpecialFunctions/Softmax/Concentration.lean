/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic

/-!
# Concentration of softmax means at a dominant score

When one score `z i` exceeds every other score by a gap `δ`, the softmax puts weight at most
`exp (-δ)` on each other index, so the softmax mean `∑ j, softmax z j • x j` of vectors `x j` lies
within `(card ι - 1) * D * exp (-δ)` of `x i`, where `D` bounds the distances `‖x j - x i‖`.

With scores `β * ⟪X k, ξ⟫` this is the one-step retrieval estimate of the modern Hopfield network
of Ramsauer et al., whose update sends a state `ξ` to the softmax mean of the stored patterns
`X j`. If the patterns have norm at most `M`, the pattern `X i` is separated from the others by
`Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫` and `β ≥ 0`, then the update lies within
`2 (card ι - 1) M exp (-β (Δ - 2 M ‖ξ - X i‖))` of `X i`. The same pointwise weight bound
controls the derivative of the update near `X i`.

## Main results

* `TauCeti.softmax_le_exp_sub`: `softmax z j ≤ exp (z j - z i)` for all indices `i` and `j`.
* `TauCeti.sum_softmax_smul_sub`: the softmax mean minus `x i` is the softmax-weighted sum of the
  differences `x j - x i` over `j ≠ i`.
* `TauCeti.norm_sum_softmax_smul_sub_le`: the distance from the softmax mean to `x i` is at most
  `(card ι - 1) * D * exp (-δ)` when `z i` exceeds every other score by `δ`.
* `TauCeti.softmax_inner_le_exp`: with scores `β * ⟪X k, ξ⟫`, the weight of a pattern `X j`
  separated by `Δ` from `X i` is at most `exp (-β (Δ - 2 M ‖ξ - X i‖))`.
* `TauCeti.norm_sum_softmax_inner_smul_sub_le`: the one-step retrieval bound
  `‖∑ j, softmax (β ⟪X ·, ξ⟫) j • X j - X i‖ ≤ 2 (card ι - 1) M exp (-β (Δ - 2 M ‖ξ - X i‖))`.

## References

* H. Ramsauer, B. Schäfl, J. Lehner, P. Seidl, M. Widrich, T. Adler, L. Gruber, M. Holzleitner,
  M. Pavlović, G. K. Sandve, V. Greiff, D. Kreil, M. Kopp, G. Klambauer, J. Brandstetter and
  S. Hochreiter, *Hopfield networks is all you need*, ICLR 2021, arXiv:2008.02217, Theorem 5,
  equation (8), and its proof as Theorem A9. The bound here has `‖ξ - X i‖` alone in the
  exponent, which implies the form with `max (‖ξ - X i‖, ‖x* - X i‖)` stated there.
-/

public section

noncomputable section

namespace TauCeti

open Finset Real RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-! ### Softmax weights away from a dominant score -/

/-- A softmax weight is at most the exponential of the gap between its score and any other
score: `softmax z j ≤ exp (z j - z i)`. -/
theorem softmax_le_exp_sub (z : ι → ℝ) (i j : ι) : softmax z j ≤ exp (z j - z i) := by
  rw [softmax_apply, exp_sub]
  exact div_le_div_of_nonneg_left (exp_nonneg _) (exp_pos _)
    (single_le_sum (fun k _ ↦ (exp_pos (z k)).le) (mem_univ i))

/-- The softmax mean of vectors `x j` minus `x i` is the softmax-weighted sum of the differences
`x j - x i` over the indices `j ≠ i`. -/
theorem sum_softmax_smul_sub {M : Type*} [AddCommGroup M] [Module ℝ M] [DecidableEq ι]
    (z : ι → ℝ) (x : ι → M) (i : ι) :
    ∑ j, softmax z j • x j - x i = ∑ j ∈ univ.erase i, softmax z j • (x j - x i) := by
  have : Nonempty ι := ⟨i⟩
  rw [sum_erase _ (by rw [sub_self, smul_zero])]
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, sum_softmax, one_smul]

/-- **Concentration of a softmax mean.** If the score `z i` exceeds every other score by `δ` and
every other vector `x j` lies within `D` of `x i`, then the softmax mean lies within
`(card ι - 1) * D * exp (-δ)` of `x i`. -/
theorem norm_sum_softmax_smul_sub_le {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    {z : ι → ℝ} {x : ι → M} {i : ι} {δ D : ℝ} (hz : ∀ j ≠ i, z j ≤ z i - δ)
    (hx : ∀ j ≠ i, ‖x j - x i‖ ≤ D) :
    ‖∑ j, softmax z j • x j - x i‖ ≤ (Fintype.card ι - 1) * D * exp (-δ) := by
  classical
  have hcard : ((univ.erase i).card : ℝ) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [sum_softmax_smul_sub, ← hcard, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  have hji := ne_of_mem_erase hj
  rw [norm_smul_of_nonneg (softmax_pos z j).le, mul_comm D]
  refine mul_le_mul ((softmax_le_exp_sub z i j).trans (exp_le_exp.mpr ?_)) (hx j hji)
    (norm_nonneg _) (exp_nonneg _)
  linarith [hz j hji]

/-! ### Inner-product scores -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The score gap behind the retrieval bound: if `a` and `b` have norm at most `M` and
`Δ ≤ ⟪a, a⟫ - ⟪a, b⟫`, then `β * ⟪b, ξ⟫ ≤ β * ⟪a, ξ⟫ - β * (Δ - 2 * M * ‖ξ - a‖)` for `β ≥ 0`. -/
private lemma mul_inner_le_mul_inner_sub {a b : E} {β M Δ : ℝ} (ξ : E) (hβ : 0 ≤ β)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hΔ : Δ ≤ ⟪a, a⟫ - ⟪a, b⟫) :
    β * ⟪b, ξ⟫ ≤ β * ⟪a, ξ⟫ - β * (Δ - 2 * M * ‖ξ - a‖) := by
  have hsplit : ⟪b, ξ⟫ - ⟪a, ξ⟫ = ⟪b - a, a⟫ + ⟪b - a, ξ - a⟫ := by
    rw [← inner_add_right, add_sub_cancel, inner_sub_left]
  have hgap : ⟪b - a, a⟫ ≤ -Δ := by
    rw [inner_sub_left, real_inner_comm a b]
    linarith
  have hba : ‖b - a‖ ≤ 2 * M := (norm_sub_le b a).trans (by linarith)
  have hcross : ⟪b - a, ξ - a⟫ ≤ 2 * M * ‖ξ - a‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hba (norm_nonneg _))
  have := mul_le_mul_of_nonneg_left (hsplit ▸ add_le_add hgap hcross) hβ
  linarith

/-- With scores `β * ⟪X k, ξ⟫` and `β ≥ 0`, if `X i` and `X j` have norm at most `M` and
`Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫`, then the weight of `X j` is at most
`exp (-(β * (Δ - 2 * M * ‖ξ - X i‖)))`. -/
theorem softmax_inner_le_exp {X : ι → E} {β M Δ : ℝ} {i j : ι} (ξ : E) (hβ : 0 ≤ β)
    (hi : ‖X i‖ ≤ M) (hj : ‖X j‖ ≤ M) (hΔ : Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫) :
    softmax (fun k ↦ β * ⟪X k, ξ⟫) j ≤ exp (-(β * (Δ - 2 * M * ‖ξ - X i‖))) := by
  refine (softmax_le_exp_sub _ i j).trans (exp_le_exp.mpr ?_)
  linarith [mul_inner_le_mul_inner_sub ξ hβ hi hj hΔ]

/-- **One-step retrieval of the modern Hopfield network.** Let the patterns `X k` have norm at
most `M`, let `X i` be separated from every other pattern by `Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫` and let
`β ≥ 0`. Then the softmax mean of the patterns with scores `β * ⟪X k, ξ⟫` lies within
`2 * (card ι - 1) * M * exp (-(β * (Δ - 2 * M * ‖ξ - X i‖)))` of `X i`. -/
theorem norm_sum_softmax_inner_smul_sub_le {X : ι → E} {β M Δ : ℝ} {i : ι} (ξ : E) (hβ : 0 ≤ β)
    (hM : ∀ k, ‖X k‖ ≤ M) (hΔ : ∀ j ≠ i, Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫) :
    ‖∑ j, softmax (fun k ↦ β * ⟪X k, ξ⟫) j • X j - X i‖ ≤
      2 * (Fintype.card ι - 1) * M * exp (-(β * (Δ - 2 * M * ‖ξ - X i‖))) := by
  have h := norm_sum_softmax_smul_sub_le (z := fun k ↦ β * ⟪X k, ξ⟫) (D := 2 * M)
    (fun j hj ↦ mul_inner_le_mul_inner_sub ξ hβ (hM i) (hM j) (hΔ j hj))
    (fun j _ ↦ (norm_sub_le (X j) (X i)).trans (by linarith [hM i, hM j]))
  linarith

end TauCeti
