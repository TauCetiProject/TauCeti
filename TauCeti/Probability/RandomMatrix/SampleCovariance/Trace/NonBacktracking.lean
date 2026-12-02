/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrix.SampleCovariance.Trace.Word
import TauCeti.Combinatorics.TraceWord.Bipartite.NonBacktracking

/-!
# Expected non-backtracking bipartite trace words

Let `Y` be a rectangular matrix and `H = fromBlocks 0 Y Yᴴ 0` its Hermitian dilation. The row
blocks `T(l)` of the non-backtracking walk matrices of `H` of even length `2 * l` are the matrices
of Bai and Yin's proof of the lower edge of the Marchenko–Pastur law. Expanding the trace of the
`r`-th power of `T(k + 1)` entrywise gives a sum over closed bipartite words `u, w` joined from `r`
blocks. Each block visits `k + 1` rows and `k + 1` columns alternately, consecutive rows are always
distinct and consecutive columns are distinct within each block. Such a word reads the entry
`Y (u t) (w t)` and the conjugate entry `star (Y (u (t + 1)) (w t))` at each step `t`.

This file bounds the expected sum over any family of these words when the entries of `Y` are
independent, centred and bounded. Only words reading each position at least twice contribute
(`ProbabilityTheory.iIndepFun.integral_finsetSum_prod_apply_mul_star_apply`). A position read
`d ≥ 2` times contributes at most `K ^ (d - 2) * min v (K ^ 2)` for entries bounded by `K` with
second absolute moments at most `v`
(`ProbabilityTheory.iIndepFun.norm_integral_prod_mul_star_le_of_norm_le`). The resulting
weighted sum over the admissible words is counted by the bipartite non-backtracking
Füredi–Komlós enumeration `TauCeti.sum_pow_card_bipartiteEdge_mul_pow_le_of_nonbacktracking`.

For a `p × n` matrix whose entries have second absolute moments at most `1 / n`, as for entries
of unit variance divided by `√n`, the factor `(v * d) ^ (k + 1)` of each block in the bound is
`√(p / n) ^ (k + 1)`. When moreover `r * γ` tends to zero with `k` fixed, the remaining factor of
each block is `(2 * k + 3) * a` up to a factor tending to one, so it is linear in `k`. This is the
growth in `k` and `p / n` that the non-backtracking estimate of the lower edge asks of the norms of
the matrices `T(k + 1)`.

## Main results

* `ProbabilityTheory.iIndepFun.norm_integral_sum_prod_mul_star_le_of_nonbacktracking`: the bound
  on the expected sum over a family of non-backtracking closed bipartite words.

## References

* Z. D. Bai and Y. Q. Yin, *Limit of the smallest eigenvalue of a large dimensional sample
  covariance matrix*, Ann. Probab. 21 (1993), 1275–1294.
* Z. Füredi and J. Komlós, *The eigenvalues of random symmetric matrices*, Combinatorica 1
  (1981), 233–241.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace ProbabilityTheory.iIndepFun

open TauCeti TauCeti.Probability

variable {Ω 𝕜 p n : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}
  {X : Ω → Matrix p n 𝕜} [Fintype p] [Fintype n]

/-- **Expected non-backtracking bipartite trace words.** Let the entries of a random `p × n`
matrix `X` be independent, almost everywhere strongly measurable and centred, bounded by `K` in
norm almost surely, and with second absolute moments at most `v`. Let `0 ≤ γ ≤ 1` with
`K ^ 2 ≤ v * γ ^ 4 * √(p * n)`. Consider closed bipartite words `u, w` joined from `r > 0` blocks
of `k + 1` rows and `k + 1` columns, in which consecutive rows are distinct and consecutive columns
within a block are distinct. For every finite family `S` of such words, the expected sum over `S`
of the products of the entries `X (u t) (w t)` and conjugate entries `star (X (u (t + 1)) (w t))`
has norm at most
`p * (v * d) ^ (r * (k + 1)) * ((l + 1) * a * (1 + (l + 1) * a * (2 * r * (k + 1) * γ)) ^ l) ^ r`,
where `d = √(p * n)`, `a = max 1 (max (p / d) (n / d))` and `l = 2 * (k + 1)`. -/
theorem norm_integral_sum_prod_mul_star_le_of_nonbacktracking
    (hindep : iIndepFun (fun ij : p × n ↦ fun ω ↦ X ω ij.1 ij.2) P)
    (hXm : ∀ i j, AEStronglyMeasurable (fun ω ↦ X ω i j) P)
    (hX₀ : ∀ i j, ∫ ω, X ω i j ∂P = 0) {K v γ : ℝ} (hXK : ∀ i j, ∀ᵐ ω ∂P, ‖X ω i j‖ ≤ K)
    (hXv : ∀ i j, ∫ ω, ‖X ω i j‖ ^ 2 ∂P ≤ v) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hK : K ^ 2 ≤ v * γ ^ 4 * √(Fintype.card p * Fintype.card n)) {r : ℕ} (hr : r ≠ 0) {k : ℕ}
    (S : Finset ((Fin (r * (k + 1)) → p) × (Fin (r * (k + 1)) → n)))
    (hS : ∀ uv ∈ S, ∀ t, uv.1 t ≠ uv.1 (finRotate _ t) ∧
      (t.modNat ≠ Fin.last k → uv.2 t ≠ uv.2 (finRotate _ t))) :
    let d : ℝ := √(Fintype.card p * Fintype.card n)
    let a : ℝ := max 1 (max (Fintype.card p / d) (Fintype.card n / d))
    let l := 2 * (k + 1)
    ‖∫ ω, ∑ uv ∈ S, ∏ t, X ω (uv.1 t) (uv.2 t) * star (X ω (uv.1 (finRotate _ t)) (uv.2 t)) ∂P‖ ≤
      Fintype.card p * (v * d) ^ (r * (k + 1)) * ((((l : ℝ) + 1) * a) *
        (1 + ((l : ℝ) + 1) * a * ((2 * (r * (k + 1)) : ℕ) * γ)) ^ l) ^ r := by
  intro d a l
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : Nonempty (Fin (r * (k + 1))) := ⟨⟨0, Nat.mul_pos (Nat.pos_of_ne_zero hr) k.succ_pos⟩⟩
  -- Without rows or without columns there are no words, and the bound vanishes.
  rcases isEmpty_or_nonempty p with hp | hp
  · simp [S.eq_empty_of_isEmpty]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [S.eq_empty_of_isEmpty, d, hr]
  have hv : 0 ≤ v := (integral_nonneg fun _ ↦ by positivity).trans
    (hXv (Classical.arbitrary p) (Classical.arbitrary n))
  have hK₀ : 0 ≤ K := (hXK (Classical.arbitrary p) (Classical.arbitrary n)).exists.elim
    fun _ h ↦ (norm_nonneg _).trans h
  -- Only the words reading each position at least twice contribute.
  rw [hindep.integral_finsetSum_prod_apply_mul_star_apply hX₀
    (fun i j ↦ .of_bound (hXm i j) K (hXK i j)) S]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun uv huv ↦
    hindep.norm_integral_prod_mul_star_le_of_norm_le (fun _ ↦ (hXm _ _).aemeasurable)
      (fun _ ↦ hXK _ _) (fun _ ↦ hXv _ _) (mem_filter.1 huv).2)).trans ?_
  -- These words are non-backtracking within blocks, and the enumeration counts them.
  refine (sum_le_sum_of_subset_of_nonneg (fun uv huv ↦ mem_bipartiteNonbacktrackingWords.2
      ⟨hS uv (mem_filter.1 huv).1, (mem_filter.1 huv).2⟩) fun _ _ _ ↦ by positivity).trans ?_
  exact sum_pow_card_bipartiteEdge_mul_pow_le_of_nonbacktracking hr k hγ₀ hγ₁ hv
    (by rwa [mul_right_comm])

end ProbabilityTheory.iIndepFun
