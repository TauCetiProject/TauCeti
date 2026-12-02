/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.LinearAlgebra.Matrix.NonBacktracking
public import TauCeti.Probability.RandomMatrix.SampleCovariance.Trace.Word
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Combinatorics.TraceWord.Bipartite.NonBacktracking
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.Probability.RandomMatrix.SpectralMoment.Extremes

/-!
# Expected non-backtracking bipartite trace words

Let `Y` be a rectangular matrix and `H = fromBlocks 0 Y Yᴴ 0` its Hermitian dilation. The row
blocks `T(l)` of the non-backtracking walk matrices of `H` of even length `2 * l` are the matrices
of Bai and Yin's proof of the lower edge of the Marchenko–Pastur law. Expanding the trace of the
`r`-th power of `T(k + 1)` entrywise gives a sum over closed bipartite words `u, w` joined from `r`
blocks (`Matrix.trace_pow_toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂`). Each block
visits `k + 1` rows and `k + 1` columns alternately, consecutive rows are always distinct and
consecutive columns are distinct within each block. Such a word reads the entry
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

For a sequence of such matrices whose entries are bounded by `o(1 / log (n + 1) ^ 2)`, with
`p / n → y > 0` and `p` of polynomial size, Markov's inequality for the trace of
`T(k + 1) ^ (2 * ⌈B * log (n + 1)⌉₊)` and the Borel–Cantelli lemma turn these expectations into an
almost-sure bound: for every `l`, eventually `‖T(l)‖ < r` for every
`r > (2 * l + 1) * max √y (√y)⁻¹ * √y ^ l`. The matrices of different sizes may be dependent.

## Main results

* `ProbabilityTheory.iIndepFun.norm_integral_sum_prod_mul_star_le_of_nonbacktracking`: the bound
  on the expected sum over a family of non-backtracking closed bipartite words.
* `ProbabilityTheory.iIndepFun.norm_integral_trace_pow_toBlocks₁₁_nonbacktrackingPow_le`: the
  resulting bound on the expected traces of the powers of `T(k + 1)`.
* `TauCeti.Probability.integrable_trace_pow_toBlocks₁₁_nonbacktrackingPow`: these traces are
  integrable for entries with enough moments.
* `TauCeti.Probability.ae_eventually_l2_opNorm_toBlocks₁₁_nonbacktrackingPow_lt`: the almost-sure
  bound on the norms of `T(l)` for a sequence of random matrices.

## Implementation notes

The almost-sure bound follows the upper-edge argument of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_zero_sampleCovariance`: the parameter `γ` of the
Füredi–Komlós bound is a constant multiple of the square root of the entry bound, and the trace
orders are `⌈B * log (n + 1)⌉₊`, so that Markov's inequality and the Borel–Cantelli lemma apply
in the form of
`TauCeti.Probability.ae_eventually_l2_opNorm_lt_of_integral_re_trace_pow_two_mul_le`.

## References

* Z. D. Bai and Y. Q. Yin, *Limit of the smallest eigenvalue of a large dimensional sample
  covariance matrix*, Ann. Probab. 21 (1993), 1275–1294.
* Z. Füredi and J. Komlós, *The eigenvalues of random symmetric matrices*, Combinatorica 1
  (1981), 233–241.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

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

/-- **Expected traces of powers of the Bai–Yin matrices.** Let the entries of a random `p × n`
matrix `X` be independent, almost everywhere strongly measurable and centred, bounded by `K` in
norm almost surely, and with second absolute moments at most `v`. Let `0 ≤ γ ≤ 1` with
`K ^ 2 ≤ v * γ ^ 4 * √(p * n)`. Let `T` be the row block of the non-backtracking walk matrix of
length `2 * (k + 1)` of the Hermitian dilation `fromBlocks 0 X Xᴴ 0`. The expected trace of
`T ^ r` has norm at most
`p * (v * d) ^ (r * (k + 1)) * ((l + 1) * a * (1 + (l + 1) * a * (2 * r * (k + 1) * γ)) ^ l) ^ r`,
where `d = √(p * n)`, `a = max 1 (max (p / d) (n / d))` and `l = 2 * (k + 1)`. -/
theorem norm_integral_trace_pow_toBlocks₁₁_nonbacktrackingPow_le [DecidableEq p] [DecidableEq n]
    (hindep : iIndepFun (fun ij : p × n ↦ fun ω ↦ X ω ij.1 ij.2) P)
    (hXm : ∀ i j, AEStronglyMeasurable (fun ω ↦ X ω i j) P)
    (hX₀ : ∀ i j, ∫ ω, X ω i j ∂P = 0) {K v γ : ℝ} (hXK : ∀ i j, ∀ᵐ ω ∂P, ‖X ω i j‖ ≤ K)
    (hXv : ∀ i j, ∫ ω, ‖X ω i j‖ ^ 2 ∂P ≤ v) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hK : K ^ 2 ≤ v * γ ^ 4 * √(Fintype.card p * Fintype.card n)) (r k : ℕ) :
    let d : ℝ := √(Fintype.card p * Fintype.card n)
    let a : ℝ := max 1 (max (Fintype.card p / d) (Fintype.card n / d))
    let l := 2 * (k + 1)
    ‖∫ ω, ((Matrix.nonbacktrackingPow (Matrix.fromBlocks 0 (X ω) (X ω)ᴴ 0)
        (2 * (k + 1))).toBlocks₁₁ ^ r).trace ∂P‖ ≤
      Fintype.card p * (v * d) ^ (r * (k + 1)) * ((((l : ℝ) + 1) * a) *
        (1 + ((l : ℝ) + 1) * a * ((2 * (r * (k + 1)) : ℕ) * γ)) ^ l) ^ r := by
  -- For `r = 0` both sides are the number of rows.
  rcases eq_or_ne r 0 with rfl | hr
  · have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
    simp
  simp_rw [Matrix.trace_pow_toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂ _ _ hr,
    Matrix.conjTranspose_apply]
  exact hindep.norm_integral_sum_prod_mul_star_le_of_nonbacktracking hXm hX₀ hXK hXv hγ₀ hγ₁ hK hr
    _ fun uv huv ↦ (Finset.mem_filter.1 huv).2

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}

section Integrable

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {X : Ω → Matrix p n 𝕜}

/-- If the entries of a random `p × n` matrix `X` lie in `L^(2 * r * (k + 1))`, then the trace
of the `r`-th power of the row block of the non-backtracking walk matrix of length `2 * (k + 1)`
of the Hermitian dilation `fromBlocks 0 X Xᴴ 0` is integrable. The measure is assumed finite when
`r = 0`. Neither independence nor centering is required. -/
theorem integrable_trace_pow_toBlocks₁₁_nonbacktrackingPow {r : ℕ} (hP : r = 0 → IsFiniteMeasure P)
    (k : ℕ) (hX : ∀ i j, MemLp (fun ω ↦ X ω i j) (2 * (r * (k + 1) : ℕ)) P) :
    Integrable (fun ω ↦ ((Matrix.nonbacktrackingPow (Matrix.fromBlocks 0 (X ω) (X ω)ᴴ 0)
      (2 * (k + 1))).toBlocks₁₁ ^ r).trace) P := by
  rcases eq_or_ne r 0 with rfl | hr
  · have := hP rfl
    simp
  simp_rw [Matrix.trace_pow_toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂ _ _ hr,
    Matrix.conjTranspose_apply]
  exact integrable_finsetSum _ fun uv _ ↦
    integrable_prod_apply_mul_star_apply (Nat.mul_ne_zero hr k.succ_ne_zero) hX uv.1 uv.2

end Integrable

section AlmostSure

open Filter
open scoped Topology Matrix.Norms.L2Operator

/-- If `log (n + 1) ^ 2 * K n` tends to zero, so does `⌈B * log (n + 1)⌉₊ * √(max (K n) 0)`. -/
private theorem tendsto_natCeil_mul_log_mul_sqrt {K : ℕ → ℝ}
    (hK : Tendsto (fun n : ℕ ↦ Real.log (n + 1) ^ 2 * K n) atTop (𝓝 0)) (B : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌈B * Real.log (n + 1)⌉₊ : ℝ) * √(max (K n) 0)) atTop (𝓝 0) := by
  have hlog (n : ℕ) : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  -- `log (n + 1) * √(max (K n) 0) = √(max (log (n + 1) ^ 2 * K n) 0)` tends to zero.
  have h₁ : Tendsto (fun n : ℕ ↦ Real.log (n + 1) * √(max (K n) 0)) atTop (𝓝 0) := by
    have h := (hK.max (tendsto_const_nhds (x := (0 : ℝ)))).sqrt
    rw [max_self, Real.sqrt_zero] at h
    refine h.congr fun n ↦ ?_
    have hmax : max (Real.log (n + 1) ^ 2 * K n) 0 = Real.log (n + 1) ^ 2 * max (K n) 0 := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
    rw [hmax, Real.sqrt_mul' _ (le_max_right _ _), Real.sqrt_sq (hlog n)]
  -- Since `log (n + 1) ≥ log 2 > 0` for `n ≥ 1`, also `√(max (K n) 0)` tends to zero.
  have h₂ : Tendsto (fun n : ℕ ↦ √(max (K n) 0)) atTop (𝓝 0) := by
    have hlog₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h := h₁.const_mul (Real.log 2)⁻¹
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log two_pos (by linarith)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (by rwa [inv_mul_eq_div, one_le_div hlog₂])
  -- `⌈B * log (n + 1)⌉₊ ≤ |B| * log (n + 1) + 1`.
  have h₃ := (h₁.const_mul |B|).add h₂
  rw [mul_zero, zero_add] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hceil : (⌈B * Real.log (n + 1)⌉₊ : ℝ) ≤ |B| * Real.log (n + 1) + 1 :=
    (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self B) (hlog n)))).trans
      (Nat.ceil_lt_add_one (by positivity [hlog n])).le
  calc (⌈B * Real.log (n + 1)⌉₊ : ℝ) * √(max (K n) 0)
      ≤ (|B| * Real.log (n + 1) + 1) * √(max (K n) 0) := by gcongr
    _ = _ := by ring

/-- For row and column counts `p n` and `q n` with `p n / q n → y > 0`, the base
`(v * d) ^ (k + 1) * ((l + 1) * a * (1 + (l + 1) * a * δ) ^ l)` of the bound on the expected trace
moments of the Bai–Yin matrix `T (k + 1)`, with `v = q⁻¹`, `d = √(p * q)`,
`a = max 1 (max (p / d) (q / d))` and `l = 2 * (k + 1)`, tends to
`√y ^ (k + 1) * ((l + 1) * max 1 (max √y (√y)⁻¹))` when `δ → 0`. -/
private theorem tendsto_trace_base {p q : ℕ → ℕ} {y : ℝ} (hy : 0 < y)
    (hpq : Tendsto (fun n ↦ (p n : ℝ) / q n) atTop (𝓝 y)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (k : ℕ) :
    let d (n : ℕ) : ℝ := √(p n * q n)
    let a (n : ℕ) : ℝ := max 1 (max (p n / d n) (q n / d n))
    let l := 2 * (k + 1)
    Tendsto (fun n ↦ ((q n : ℝ)⁻¹ * d n) ^ (k + 1) *
        (((l : ℝ) + 1) * a n * (1 + ((l : ℝ) + 1) * a n * δ n) ^ l)) atTop
      (𝓝 (√y ^ (k + 1) * (((l : ℝ) + 1) * max 1 (max √y (√y)⁻¹)))) := by
  intro d a l
  -- In terms of `s n = √(p n / q n)`, the base is a continuous function of `s n` and `δ n`.
  have hs : Tendsto (fun n ↦ √((p n : ℝ) / q n)) atTop (𝓝 √y) := hpq.sqrt
  have ha := tendsto_const_nhds (x := (1 : ℝ)).max (hs.max (hs.inv₀ (Real.sqrt_pos.2 hy).ne'))
  have hl := tendsto_const_nhds (x := (l : ℝ) + 1).mul ha
  have hlim := (hs.pow (k + 1)).mul
    (hl.mul (((tendsto_const_nhds (x := (1 : ℝ))).add (hl.mul hδ)).pow l))
  rw [mul_zero, add_zero, one_pow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpq.eventually (lt_mem_nhds hy)] with n hn
  have hq : (0 : ℝ) < q n := (Nat.cast_nonneg _).lt_of_ne fun h ↦ by simp [← h] at hn
  have hp : (0 : ℝ) < p n := (Nat.cast_nonneg _).lt_of_ne fun h ↦ by simp [← h] at hn
  set s := √((p n : ℝ) / q n)
  have hs₀ : 0 < s := Real.sqrt_pos.2 (div_pos hp hq)
  have hss : s * s = p n / q n := Real.mul_self_sqrt (div_pos hp hq).le
  have hd : d n = q n * s := Real.sqrt_mul_eq_mul_sqrt_div _ hq.le
  have h₁ : (q n : ℝ)⁻¹ * d n = s := by rw [hd, inv_mul_cancel_left₀ hq.ne']
  have h₂ : (p n : ℝ) / d n = s := by
    rw [hd, div_eq_iff (by positivity), mul_left_comm, hss, mul_div_cancel₀ _ hq.ne']
  have h₃ : (q n : ℝ) / d n = s⁻¹ := by rw [hd]; field_simp
  simp only [a, h₁, h₂, h₃]

/-- The parameter `γ = (1 + 2 / √y) * √K` of the Füredi–Komlós bound for `p × q` matrices with
entries bounded by `K ≥ 0` and second absolute moments at most `q⁻¹` satisfies its condition
`K ^ 2 ≤ q⁻¹ * γ ^ 4 * √(p * q)` as soon as `√(p / q) > √y / 2`. -/
private theorem sq_le_inv_mul_pow_four_mul_sqrt {p q y K : ℝ} (hy : 0 < y) (hq : 0 < q)
    (hK : 0 ≤ K) (hs : √y / 2 < √(p / q)) :
    K ^ 2 ≤ q⁻¹ * ((1 + 2 / √y) * √K) ^ 4 * √(p * q) := by
  have hc₁ : 1 ≤ 1 + 2 / √y := le_add_of_nonneg_right (by positivity)
  have hc : 1 ≤ (1 + 2 / √y) ^ 4 * √(p / q) := calc
    (1 : ℝ) = 2 / √y * (√y / 2) := by field_simp
    _ ≤ (1 + 2 / √y) * √(p / q) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) hs.le (by positivity) (by positivity)
    _ ≤ _ := by gcongr; exact le_self_pow₀ hc₁ (by norm_num)
  calc K ^ 2 = K ^ 2 * 1 := (mul_one _).symm
    _ ≤ K ^ 2 * ((1 + 2 / √y) ^ 4 * √(p / q)) := by gcongr
    _ = (1 + 2 / √y) ^ 4 * (√K ^ 2) ^ 2 * (q⁻¹ * (q * √(p / q))) := by
      rw [Real.sq_sqrt hK, inv_mul_cancel_left₀ hq.ne']
      ring
    _ = _ := by rw [← Real.sqrt_mul_eq_mul_sqrt_div _ hq.le]; ring

variable {m m' : ℕ → Type*} [∀ n, Fintype (m n)] [∀ n, DecidableEq (m n)] [∀ n, Fintype (m' n)]
  [∀ n, DecidableEq (m' n)] {X : (n : ℕ) → Ω → Matrix (m n) (m' n) 𝕜}

/-- At a scale `t` above `√y ^ (k + 1) * ((2 * (k + 1) + 1) * max 1 (max √y (√y)⁻¹))` and orders
`⌈B * log (n + 1)⌉₊`, the expected real traces of the even powers of the Bai–Yin matrices
`T (k + 1)` are eventually at most `C * (n + 1) ^ d * t ^ (2 * ⌈B * log (n + 1)⌉₊)`. -/
private theorem eventually_integral_re_trace_pow_toBlocks₁₁_le
    (hindep : ∀ n, iIndepFun (fun ij : m n × m' n ↦ fun ω ↦ X n ω ij.1 ij.2) P)
    (hXm : ∀ n i j, AEStronglyMeasurable (fun ω ↦ X n ω i j) P)
    (hX₀ : ∀ n i j, ∫ ω, X n ω i j ∂P = 0) {K : ℕ → ℝ}
    (hXK : ∀ n i j, ∀ᵐ ω ∂P, ‖X n ω i j‖ ≤ K n)
    (hXv : ∀ n i j, ∫ ω, ‖X n ω i j‖ ^ 2 ∂P ≤ (Fintype.card (m' n) : ℝ)⁻¹)
    (hK : Tendsto (fun n : ℕ ↦ Real.log (n + 1) ^ 2 * K n) atTop (𝓝 0)) {y : ℝ} (hy : 0 < y)
    (hmm' : Tendsto (fun n ↦ (Fintype.card (m n) : ℝ) / Fintype.card (m' n)) atTop (𝓝 y))
    {C d : ℝ} (hm : ∀ᶠ n : ℕ in atTop, (Fintype.card (m n) : ℝ) ≤ C * (n + 1 : ℝ) ^ d) (k : ℕ)
    {t : ℝ} (ht : √y ^ (k + 1) * ((((2 * (k + 1) : ℕ) : ℝ) + 1) * max 1 (max √y (√y)⁻¹)) < t)
    (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∫ ω, RCLike.re (((Matrix.nonbacktrackingPow
        (Matrix.fromBlocks 0 (X n ω) (X n ω)ᴴ 0) (2 * (k + 1))).toBlocks₁₁) ^
          (2 * ⌈B * Real.log (n + 1)⌉₊)).trace ∂P ≤
      C * (n + 1 : ℝ) ^ d * t ^ (2 * ⌈B * Real.log (n + 1)⌉₊) := by
  have : IsProbabilityMeasure P := (hindep 0).isProbabilityMeasure
  -- For `B ≤ 0` the orders vanish, and the trace of the identity is the number of rows.
  rcases le_or_gt B 0 with hB | hB
  · filter_upwards [hm] with n hmn
    have hκ : ⌈B * Real.log (n + 1)⌉₊ = 0 := Nat.ceil_eq_zero.2
      (mul_nonpos_of_nonpos_of_nonneg hB (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])))
    simpa [hκ] using hmn
  -- The parameter of the Füredi–Komlós bound is `γ n = c * √(max (K n) 0)` with
  -- `c = 1 + 2 / √y`, so that `c ^ 4 * √(p / q) ≥ 1` once `√(p / q) ≥ √y / 2`.
  set κ : ℕ → ℕ := fun n ↦ ⌈B * Real.log (n + 1)⌉₊
  set c := 1 + 2 / √y
  set γ : ℕ → ℝ := fun n ↦ c * √(max (K n) 0)
  have hκγ : Tendsto (fun n ↦ (κ n : ℝ) * γ n) atTop (𝓝 0) := by
    have := (tendsto_natCeil_mul_log_mul_sqrt hK B).const_mul c
    rw [mul_zero] at this
    exact this.congr fun n ↦ by ring
  have hδ : Tendsto (fun n ↦ ((2 * (2 * κ n * (k + 1)) : ℕ) : ℝ) * γ n) atTop (𝓝 0) := by
    have := hκγ.const_mul (4 * ((k : ℝ) + 1))
    rw [mul_zero] at this
    exact this.congr fun n ↦ by push_cast; ring
  have hy' : 0 < √y := Real.sqrt_pos.2 hy
  filter_upwards [(tendsto_trace_base hy hmm' hδ k).eventually (gt_mem_nhds ht), hm,
    hmm'.sqrt.eventually (lt_mem_nhds (half_lt_self hy')), hκγ.eventually (gt_mem_nhds one_pos),
    eventually_ge_atTop 1, hmm'.eventually (lt_mem_nhds hy)] with n hb hmn hs hκγn hn hpos
  have hκ₁ : κ n ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [κ, ne_eq, Nat.ceil_eq_zero, not_le]
    exact mul_pos hB (Real.log_pos (by linarith))
  have hγ₀ : 0 ≤ γ n := by positivity
  have hγ₁ : γ n ≤ 1 :=
    (le_mul_of_one_le_left hγ₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hκ₁)).trans hκγn.le
  have hq : (0 : ℝ) < Fintype.card (m' n) :=
    (Nat.cast_nonneg _).lt_of_ne fun h ↦ by simp [← h] at hpos
  -- The Füredi–Komlós condition `K ^ 2 ≤ v * γ ^ 4 * √(p * q)` with `v = q⁻¹`.
  have hK' := sq_le_inv_mul_pow_four_mul_sqrt hy hq (le_max_right (K n) 0) hs
  have hbound := (hindep n).norm_integral_trace_pow_toBlocks₁₁_nonbacktrackingPow_le (hXm n)
    (hX₀ n) (fun i j ↦ (hXK n i j).mono fun _ h ↦ h.trans (le_max_left _ _)) (hXv n) hγ₀ hγ₁ hK'
    (2 * κ n) k
  have hint := integrable_trace_pow_toBlocks₁₁_nonbacktrackingPow (P := P) (X := X n)
    (r := 2 * κ n) (fun _ ↦ inferInstance) k fun i j ↦ .of_bound (hXm n i j) _ (hXK n i j)
  rw [integral_re hint]
  refine (RCLike.re_le_norm _).trans (hbound.trans ?_)
  -- The bound is `p * (base n) ^ (2 * κ n)`, and `base n < t` eventually.
  have hpow (x F : ℝ) :
      x ^ (2 * κ n * (k + 1)) * F ^ (2 * κ n) = (x ^ (k + 1) * F) ^ (2 * κ n) := by
    ring
  rw [mul_assoc, hpow]
  exact mul_le_mul hmn (pow_le_pow_left₀ (by positivity) hb.le _) (by positivity)
    ((Nat.cast_nonneg _).trans hmn)

/-- **Norms of the Bai–Yin matrices.** Let `Xₙ` be random `pₙ × qₙ` matrices whose entries are,
for each `n`, independent, almost everywhere strongly measurable, centred, of second absolute
moment at most `1 / qₙ` and bounded by `Kₙ` almost surely, with `log (n + 1) ^ 2 * Kₙ → 0`. Let
`pₙ / qₙ → y > 0` and let `pₙ` grow at most polynomially in `n`. Let `Tₙ(l)` be the row block of the
non-backtracking walk matrix of length `2 * l` of the Hermitian dilation `fromBlocks 0 Xₙ Xₙᴴ 0`.
Then almost surely, for every `l`, the Euclidean operator norms `‖Tₙ(l)‖` are eventually below
every `r > (2 * l + 1) * max √y (√y)⁻¹ * √y ^ l`. No independence across `n` is assumed. -/
theorem ae_eventually_l2_opNorm_toBlocks₁₁_nonbacktrackingPow_lt
    (hindep : ∀ n, iIndepFun (fun ij : m n × m' n ↦ fun ω ↦ X n ω ij.1 ij.2) P)
    (hXm : ∀ n i j, AEStronglyMeasurable (fun ω ↦ X n ω i j) P)
    (hX₀ : ∀ n i j, ∫ ω, X n ω i j ∂P = 0) {K : ℕ → ℝ}
    (hXK : ∀ n i j, ∀ᵐ ω ∂P, ‖X n ω i j‖ ≤ K n)
    (hXv : ∀ n i j, ∫ ω, ‖X n ω i j‖ ^ 2 ∂P ≤ (Fintype.card (m' n) : ℝ)⁻¹)
    (hK : Tendsto (fun n : ℕ ↦ Real.log (n + 1) ^ 2 * K n) atTop (𝓝 0)) {y : ℝ} (hy : 0 < y)
    (hmm' : Tendsto (fun n ↦ (Fintype.card (m n) : ℝ) / Fintype.card (m' n)) atTop (𝓝 y))
    {C d : ℝ} (hm : ∀ᶠ n : ℕ in atTop, (Fintype.card (m n) : ℝ) ≤ C * (n + 1 : ℝ) ^ d) :
    ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ r > (2 * l + 1) * max √y (√y)⁻¹ * √y ^ l, ∀ᶠ n in atTop,
      ‖(Matrix.nonbacktrackingPow (Matrix.fromBlocks 0 (X n ω) (X n ω)ᴴ 0) (2 * l)).toBlocks₁₁‖ <
        r := by
  have : IsProbabilityMeasure P := (hindep 0).isProbabilityMeasure
  have hy' : 0 < √y := Real.sqrt_pos.2 hy
  have hM : max 1 (max √y (√y)⁻¹) = max √y (√y)⁻¹ := max_eq_right <| le_max_iff.2 <|
    (le_or_gt 1 √y).imp id fun h ↦ (one_le_inv₀ hy').2 h.le
  refine ae_all_iff.2 fun l ↦ ?_
  rcases l with _ | k
  · -- The row block of the walk matrix of length zero is the identity.
    refine .of_forall fun ω r hr ↦ .of_forall fun n ↦ ?_
    rw [mul_zero, Matrix.nonbacktrackingPow_zero, Matrix.toBlocks₁₁_one]
    refine Matrix.l2_opNorm_one_le.trans_lt (lt_of_le_of_lt ?_ hr)
    rw [← hM]
    simp
  · -- For `l = k + 1`, combine the trace bound with Markov's inequality and Borel–Cantelli.
    refine ae_eventually_l2_opNorm_lt_of_integral_re_trace_pow_two_mul_le
      (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) fun r hr ↦ ?_
    · rw [Matrix.toBlocks₁₁_eq_submatrix]
      exact (Matrix.isHermitian_nonbacktrackingPow
        (Matrix.isHermitian_zero.fromBlocks rfl Matrix.isHermitian_zero) _).submatrix _
    obtain ⟨t, hst, htr⟩ := exists_between hr
    have ht₀ : 0 < t := lt_of_le_of_lt (by positivity) hst
    have hlog : 0 < Real.log (r / t) := Real.log_pos ((one_lt_div ht₀).2 htr)
    refine ⟨t, (|d| + 1) / Real.log (r / t), C, d,
      fun n ↦ ⌈(|d| + 1) / Real.log (r / t) * Real.log (n + 1)⌉₊, ht₀, htr, ?_,
      .of_forall fun n ↦ Nat.le_ceil _, ?_,
      eventually_integral_re_trace_pow_toBlocks₁₁_le hindep hXm hX₀ hXK hXv hK hy hmm' hm k
        (by rw [hM]; push_cast at hst ⊢; linarith) _⟩
    · rw [mul_assoc, div_mul_cancel₀ _ hlog.ne']
      linarith [le_abs_self d, abs_nonneg d]
    · exact .of_forall fun n ↦ (integrable_trace_pow_toBlocks₁₁_nonbacktrackingPow (P := P)
        (X := X n) (fun _ ↦ inferInstance) k fun i j ↦ .of_bound (hXm n i j) _ (hXK n i j)).re

end AlmostSure

end TauCeti.Probability
