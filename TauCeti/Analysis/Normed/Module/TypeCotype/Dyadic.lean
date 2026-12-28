/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.TypeCotype.Length
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Type and cotype from dyadic sums of second-moment constants

Write `t(N)` and `d(N)` for the optimal type and cotype constants of length `N` with sequence
exponent two, `TauCeti.TypeCotype.typeAt E ν 2 s N` and
`TauCeti.TypeCotype.cotypeAt E ν 2 s N`. For real `1 < p` with conjugate exponent `p'` and
real `0 < q`, the uniform constants with sequence
exponents `p` and `q` are bounded by weighted dyadic `ℓᵖ'` and `ℓᵠ` norms of these sequences:
`τ(p;s) ≤ 2 ^ (1/p) (∑ₖ ((2ᵏ) ^ (1/p' - 1/2) t(2ᵏ)) ^ p') ^ (1/p')` and
`c(q;s) ≤ 3 ^ (1/q) (∑ₖ ((2ᵏ) ^ (1/q - 1/2) d(2ᵏ)) ^ q) ^ (1/q)`.
The type bound holds for every probability law and moment `1 ≤ s`
(`TauCeti.TypeCotype.tau_le_two_rpow_mul_tsum_dyadic_rpow_rpow`). The cotype bound holds for
real or complex coefficient laws invariant under negation with finite `s`-th moment
(`TauCeti.TypeCotype.cot_le_three_rpow_mul_tsum_dyadic_rpow_rpow`). At matched moments `p ≤ 2`
and `2 ≤ q`, the second-moment constants `t(N)` and `d(N)` taken at moment two may be used
instead.

For `t` and `d` at moment two, a power saving `N ^ (1/2 - δ)` at a single length bounds these
dyadic sums for all large exponents
(`Monotone.tsum_dyadic_rpow_rpow_le_two_mul_rpow_of_map_mul_le_mul`), so the estimates here turn
such a saving into explicit type and cotype constants.

The proofs order the vectors by decreasing length and split them into consecutive dyadic
blocks of lengths `1, 2, 4, …`. For type, the triangle inequality, the length-`2ᵏ` type test on
each block and Hölder's inequality reduce the bound to Cauchy condensation for the decreasing
lengths. For cotype, the largest length in each block is controlled by the `ℓ²` average of the
preceding block, and contraction bounds the random norm of that block by the random norm of
the whole sum.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 100–103.
-/

public section

open MeasureTheory MeasureTheory.Measure Finset
open scoped ENNReal

namespace TauCeti.TypeCotype

/-! ### Dyadic condensation of decreasing sequences -/

/-- Cauchy condensation, reindexed for a decreasing sequence starting at index zero: the
dyadic samples `a (2 ^ k - 1)`, weighted by the block lengths `2 ^ k`, carry at most twice
the total `p`-th power mass. -/
private theorem sum_range_two_pow_mul_rpow_le {a : ℕ → ℝ≥0∞} (ha : Antitone a) {p : ℝ}
    (hp : 0 ≤ p) (N : ℕ) :
    ∑ k ∈ range N, 2 ^ k * a (2 ^ k - 1) ^ p ≤ 2 * ∑ i ∈ range (2 ^ N), a i ^ p := by
  have hf : ∀ ⦃m n : ℕ⦄, 1 < m → m ≤ n → a (n - 1) ^ p ≤ a (m - 1) ^ p :=
    fun m n _ hmn ↦ ENNReal.rpow_le_rpow (ha (by omega)) hp
  have hshift : ∑ j ∈ Ico 2 (2 ^ N + 1), a (j - 1) ^ p = ∑ i ∈ Ico 1 (2 ^ N), a i ^ p := by
    simpa using (sum_Ico_add' (fun j ↦ a (j - 1) ^ p) 1 (2 ^ N) 1).symm
  calc
    _ ≤ ∑ k ∈ range (N + 1), 2 ^ k • a (2 ^ k - 1) ^ p := by
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact sum_le_sum_of_subset (range_subset_range.mpr N.le_succ)
    _ ≤ a 0 ^ p + 2 • ∑ i ∈ Ico 1 (2 ^ N), a i ^ p := by
      simpa [hshift] using sum_condensed_le (f := fun j ↦ a (j - 1) ^ p) hf N
    _ ≤ 2 * (a 0 ^ p + ∑ i ∈ Ico 1 (2 ^ N), a i ^ p) := by
      rw [nsmul_eq_mul, Nat.cast_ofNat, mul_add]
      gcongr
      exact le_mul_of_one_le_left' one_le_two
    _ = 2 * ∑ i ∈ range (2 ^ N), a i ^ p := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.two_pow_pos N)]

/-- Cauchy condensation, reindexed for a decreasing sequence starting at index zero: the
`p`-th power mass of the first `2 ^ N - 1` terms is at most the sum of the dyadic samples
`a (2 ^ k - 1)` weighted by the block lengths `2 ^ k`. -/
private theorem sum_range_rpow_le_sum_range_two_pow_mul {a : ℕ → ℝ≥0∞} (ha : Antitone a)
    {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ∑ i ∈ range (2 ^ N - 1), a i ^ p ≤ ∑ k ∈ range N, 2 ^ k * a (2 ^ k - 1) ^ p := by
  have hf : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → a (n - 1) ^ p ≤ a (m - 1) ^ p :=
    fun m n _ hmn ↦ ENNReal.rpow_le_rpow (ha (by omega)) hp
  simpa [sum_Ico_eq_sum_range] using le_sum_condensed' (f := fun j ↦ a (j - 1) ^ p) hf N

/-! ### Lengths of a tuple as a sequence -/

section Sequence

variable {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}

/-- The lengths of a finite tuple, extended by zero to all natural numbers. -/
private noncomputable def normSeq (y : Fin n → E) (i : ℕ) : ℝ≥0∞ :=
  if h : i < n then ‖y ⟨i, h⟩‖ₑ else 0

private theorem normSeq_val (y : Fin n → E) (i : Fin n) : normSeq y i = ‖y i‖ₑ := by
  simp [normSeq]

private theorem antitone_normSeq {y : Fin n → E} (hy : Antitone fun i ↦ ‖y i‖) :
    Antitone (normSeq y) := by
  intro i j hij
  unfold normSeq
  by_cases hj : j < n
  · simp only [hj, hij.trans_lt hj, ↓reduceDIte, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hy (Fin.mk_le_mk.mpr hij))
  · simp [hj]

/-- The `p`-th power mass of the lengths over any range containing the tuple's indices. -/
private theorem sum_range_normSeq_rpow {y : Fin n → E} {p : ℝ} (hp : 0 < p) {N : ℕ}
    (hN : n ≤ N) : ∑ i ∈ range N, normSeq y i ^ p = ∑ i, ‖y i‖ₑ ^ p := by
  have h : ∑ i, ‖y i‖ₑ ^ p = ∑ i ∈ range n, normSeq y i ^ p := by
    simp only [← Fin.sum_univ_eq_sum_range (fun i ↦ normSeq y i ^ p) n, normSeq_val]
  rw [h, ← sum_range_add_sum_Ico _ hN, sum_eq_zero (s := Ico n N) fun i hi ↦ ?_, add_zero]
  have hi : ¬i < n := by simp only [mem_Ico] at hi; omega
  simp [normSeq, hi, ENNReal.zero_rpow_of_pos hp]

end Sequence

/-! ### Dyadic blocks of a tuple -/

section Blocks

variable {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}

/-- The `k`-th dyadic block of `Fin n`: the indices `i` with `2 ^ k ≤ i + 1 < 2 ^ (k + 1)`. -/
private abbrev dyadicBlock (n k : ℕ) : Set (Fin n) := {i | Nat.log 2 (i + 1) = k}

private theorem two_pow_le_of_mem_dyadicBlock {k : ℕ} {i : Fin n} (hi : i ∈ dyadicBlock n k) :
    2 ^ k ≤ (i : ℕ) + 1 := by
  simpa [← hi.out] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)

private theorem lt_two_pow_succ_of_mem_dyadicBlock {k : ℕ} {i : Fin n}
    (hi : i ∈ dyadicBlock n k) : (i : ℕ) + 1 < 2 ^ (k + 1) := by
  simpa [← hi.out] using Nat.lt_pow_succ_log_self one_lt_two ((i : ℕ) + 1)

/-- The `k`-th dyadic block has at most `2 ^ k` indices. -/
private theorem card_filter_dyadicBlock_le (k : ℕ) :
    (univ.filter fun i : Fin n ↦ i ∈ dyadicBlock n k).card ≤ 2 ^ k := by
  have hcard : (Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
    rw [Nat.card_Ico, pow_succ]
    have := Nat.one_le_two_pow (n := k)
    omega
  refine hcard ▸ card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) Fin.val_injective.injOn
  have hi' : i ∈ dyadicBlock n k := (mem_filter.mp hi).2
  have h₁ := two_pow_le_of_mem_dyadicBlock hi'
  have h₂ := lt_two_pow_succ_of_mem_dyadicBlock hi'
  simp only [coe_Ico, Set.mem_Ico]
  omega

/-- Every index lies in a dyadic block numbered below `n`. -/
private theorem sum_indicator_dyadicBlock (y : Fin n → E) :
    ∑ k ∈ range n, (dyadicBlock n k).indicator y = y := by
  classical
  funext i
  have hlt : Nat.log 2 (i + 1) < n := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
    ((Nat.succ_le_of_lt i.isLt).trans_lt n.lt_two_pow_self)
  simp [Finset.sum_apply, Set.indicator_apply, hlt]

/-- On the `k`-th dyadic block of a tuple with decreasing lengths, every length is at most
the length at the first index `2 ^ k - 1` of the block. -/
private theorem enorm_indicator_dyadicBlock_le {y : Fin n → E} (hy : Antitone fun i ↦ ‖y i‖)
    (k : ℕ) (i : Fin n) : ‖(dyadicBlock n k).indicator y i‖ₑ ≤ normSeq y (2 ^ k - 1) := by
  by_cases hi : i ∈ dyadicBlock n k
  · rw [Set.indicator_of_mem hi, ← normSeq_val]
    exact antitone_normSeq hy (by have := two_pow_le_of_mem_dyadicBlock hi; omega)
  · simp [Set.indicator_of_notMem hi]

end Blocks

/-! ### Coordinate formulas for finite `ℓᵖ` norms -/

section Coordinates

variable {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι]

/-- The finite `ℓᵖ` norm in terms of the extended norms of the coordinates, for `0 < p`. -/
private theorem ofReal_norm_toLp_eq {p : ℝ} (hp : 0 < p) (x : ι → E) :
    ENNReal.ofReal ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i, ‖x i‖ₑ ^ p) ^ (1 / p) := by
  have hp' : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (hp'.symm ▸ hp), hp',
    ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- A tuple vanishing outside `T`, with all lengths at most `c`, has `ℓ²` norm at most
`√(#T) c`. -/
private theorem ofReal_norm_toLp_two_le {z : ι → E} {T : Finset ι} (hz : ∀ i ∉ T, z i = 0)
    {c : ℝ≥0∞} (hc : ∀ i, ‖z i‖ₑ ≤ c) :
    ENNReal.ofReal ‖WithLp.toLp 2 z‖ ≤ (T.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * c := by
  have h := ofReal_norm_toLp_eq (p := 2) two_pos z
  rw [ENNReal.ofReal_ofNat] at h
  rw [h]
  calc
    _ ≤ ((T.card : ℝ≥0∞) * c ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      gcongr
      rw [← sum_subset (subset_univ T) fun i _ hi ↦ by simp [hz i hi]]
      simpa using sum_le_card_nsmul T _ _ fun i _ ↦ ENNReal.rpow_le_rpow (hc i) two_pos.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num

end Coordinates

/-! ### Type -/

section TypeBound

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞} {p p' : ℝ} {n : ℕ}

/-- Hölder's inequality followed by condensation: the dyadic samples of a decreasing sequence,
weighted by `√(2ᵏ) tₖ`, sum to at most `2 ^ (1/p)` times the weighted dyadic `ℓᵖ'` norm of
`t` times the `ℓᵖ` norm of the sequence. -/
private theorem sum_range_mul_rpow_mul_le {p p' : ℝ} (hpq : p.HolderConjugate p')
    {a : ℕ → ℝ≥0∞} (ha : Antitone a) (t : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑ k ∈ range N, t k * (((2 : ℝ≥0∞) ^ k) ^ (1 / 2 : ℝ) * a (2 ^ k - 1)) ≤
      2 ^ (1 / p) * (∑' k : ℕ, (((2 : ℝ≥0∞) ^ k) ^ (1 / p' - 1 / 2) * t k) ^ p') ^ (1 / p') *
        (∑ i ∈ range (2 ^ N), a i ^ p) ^ (1 / p) := by
  set w : ℕ → ℝ≥0∞ := fun k ↦ ((2 : ℝ≥0∞) ^ k) ^ (1 / p' - 1 / 2) * t k
  have hp := hpq.pos
  have hp' := hpq.symm.pos
  -- Split the exponent `1/2` of a block length into the weight and the Hölder parts.
  have hsplit (k : ℕ) : ((2 : ℝ≥0∞) ^ k) ^ (1 / 2 : ℝ) =
      ((2 : ℝ≥0∞) ^ k) ^ (1 / p' - 1 / 2) * ((2 : ℝ≥0∞) ^ k) ^ (1 / p) := by
    rw [← ENNReal.rpow_add _ _ (by simp) (by simp)]
    congr 1
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div, one_div] at *
    linarith
  calc
    _ = ∑ k ∈ range N, w k * (((2 : ℝ≥0∞) ^ k) ^ (1 / p) * a (2 ^ k - 1)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hsplit]
      ring
    _ ≤ (∑ k ∈ range N, w k ^ p') ^ (1 / p') *
        (∑ k ∈ range N, (((2 : ℝ≥0∞) ^ k) ^ (1 / p) * a (2 ^ k - 1)) ^ p) ^ (1 / p) :=
      ENNReal.inner_le_Lp_mul_Lq _ _ _ hpq.symm
    _ ≤ (∑' k, w k ^ p') ^ (1 / p') * (2 * ∑ i ∈ range (2 ^ N), a i ^ p) ^ (1 / p) := by
      gcongr
      · exact sum_le_tsum _
      · calc
          _ = ∑ k ∈ range N, 2 ^ k * a (2 ^ k - 1) ^ p := by
            refine sum_congr rfl fun k _ ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hp.ne', ENNReal.rpow_one]
          _ ≤ _ := sum_range_two_pow_mul_rpow_le ha hp.le N
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      ring

/-- The type estimate for one tuple with decreasing lengths. -/
private theorem lawNorm_le_of_antitone (hs : 1 ≤ s) (hpq : p.HolderConjugate p')
    {y : Fin n → E} (hy : Antitone fun i ↦ ‖y i‖) :
    lawNorm ν s y ≤ 2 ^ (1 / p) * (∑' k : ℕ,
      (((2 : ℝ≥0∞) ^ k) ^ (1 / p' - 1 / 2) * typeAt E ν 2 s (2 ^ k)) ^ p') ^ (1 / p') *
        ENNReal.ofReal ‖WithLp.toLp (ENNReal.ofReal p) y‖ := by
  classical
  calc
    lawNorm ν s y = lawNorm ν s (∑ k ∈ range n, (dyadicBlock n k).indicator y) := by
      rw [sum_indicator_dyadicBlock]
    _ ≤ ∑ k ∈ range n, lawNorm ν s ((dyadicBlock n k).indicator y) :=
      le_sum_of_subadditive (lawNorm ν s) lawNorm_zero.le (lawNorm_add_le hs) _ _
    _ ≤ ∑ k ∈ range n, typeAt E ν 2 s (2 ^ k) *
        (((2 : ℝ≥0∞) ^ k) ^ (1 / 2 : ℝ) * normSeq y (2 ^ k - 1)) := by
      -- Each block passes the type test at its length `2ᵏ`.
      refine sum_le_sum fun k _ ↦ ?_
      have hT (i : Fin n) (hi : i ∉ univ.filter fun i : Fin n ↦ i ∈ dyadicBlock n k) :
          (dyadicBlock n k).indicator y i = 0 :=
        Set.indicator_of_notMem (by simpa using hi) y
      refine (lawNorm_le_typeAt_mul_of_card_le (p := 2) hT
        (card_filter_dyadicBlock_le k)).trans ?_
      gcongr
      refine (ofReal_norm_toLp_two_le hT (enorm_indicator_dyadicBlock_le hy k)).trans ?_
      gcongr
      exact_mod_cast card_filter_dyadicBlock_le k
    _ ≤ _ := sum_range_mul_rpow_mul_le hpq (antitone_normSeq hy) _ n
    _ = _ := by
      rw [sum_range_normSeq_rpow hpq.pos n.lt_two_pow_self.le,
        ← ofReal_norm_toLp_eq hpq.pos]

/-- **Type from a dyadic sum of second-moment constants.** For `1 < p` with conjugate
exponent `p'`, every probability law and every random moment `1 ≤ s`, the uniform type
constant with sequence exponent `p` is at most `2 ^ (1/p)` times the weighted dyadic `ℓᵖ'`
norm of the type constants `t(2ᵏ)` with sequence exponent two:
`τ(p;s) ≤ 2 ^ (1/p) (∑ₖ ((2ᵏ) ^ (1/p' - 1/2) t(2ᵏ)) ^ p') ^ (1/p')`. -/
theorem tau_le_two_rpow_mul_tsum_dyadic_rpow_rpow (hs : 1 ≤ s) (hpq : p.HolderConjugate p') :
    tau E ν (ENNReal.ofReal p) s ≤ 2 ^ (1 / p) * (∑' k : ℕ,
      (((2 : ℝ≥0∞) ^ k) ^ (1 / p' - 1 / 2) * typeAt E ν 2 s (2 ^ k)) ^ p') ^ (1 / p') := by
  refine tau_le_iff.mpr fun n x ↦ ?_
  have h := lawNorm_le_of_antitone (ν := ν) hs hpq
    (y := x ∘ Tuple.sortDesc fun i ↦ ‖x i‖) (Tuple.antitone_sortDesc fun i ↦ ‖x i‖)
  rwa [lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv] at h

/-- **Type from a dyadic sum at matched moments.** For `1 < p ≤ 2` with conjugate exponent
`p'` and every probability law, the type constant with sequence exponent and moment `p` is
controlled by the second-moment type constants `t(2ᵏ)` at moment two:
`τ(p;p) ≤ 2 ^ (1/p) (∑ₖ ((2ᵏ) ^ (1/p' - 1/2) t(2ᵏ)) ^ p') ^ (1/p')`. -/
theorem tau_ofReal_le_two_rpow_mul_tsum_dyadic_rpow_rpow (hpq : p.HolderConjugate p')
    (hp₂ : p ≤ 2) :
    tau E ν (ENNReal.ofReal p) (ENNReal.ofReal p) ≤ 2 ^ (1 / p) * (∑' k : ℕ,
      (((2 : ℝ≥0∞) ^ k) ^ (1 / p' - 1 / 2) * typeAt E ν 2 2 (2 ^ k)) ^ p') ^ (1 / p') := by
  refine (tau_le_two_rpow_mul_tsum_dyadic_rpow_rpow
    (by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le) hpq).trans ?_
  have hp' := hpq.symm.pos
  gcongr
  exact typeAt_mono_moment (by simpa using ENNReal.ofReal_le_ofReal hp₂)

end TypeBound

/-! ### Cotype -/

section Cotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant] {s : ℝ≥0∞} {q : ℝ} {n : ℕ}

/-- The first length of a tuple is controlled by the length-one cotype constant. -/
private theorem normSeq_zero_le (hν : MemLp id s ν) (hs : 1 ≤ s)
    (hd : cotypeAt E ν 2 s 1 ≠ ∞) (y : Fin n → E) :
    normSeq y 0 ≤ cotypeAt E ν 2 s 1 * lawNorm ν s y := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normSeq]
  have hT (i : Fin n) (hi : i ∉ univ.filter fun i : Fin n ↦ i ∈ dyadicBlock n 0) :
      (dyadicBlock n 0).indicator y i = 0 :=
    Set.indicator_of_notMem (by simpa using hi) y
  have h0 : (⟨0, hn⟩ : Fin n) ∈ dyadicBlock n 0 := by simp
  calc
    normSeq y 0 = ‖(dyadicBlock n 0).indicator y ⟨0, hn⟩‖ₑ := by
      rw [Set.indicator_of_mem h0, ← normSeq_val]
    _ ≤ ENNReal.ofReal ‖WithLp.toLp 2 ((dyadicBlock n 0).indicator y)‖ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (PiLp.norm_apply_le (WithLp.toLp 2 ((dyadicBlock n 0).indicator y)) ⟨0, hn⟩)
    _ ≤ cotypeAt E ν 2 s 1 * lawNorm ν s ((dyadicBlock n 0).indicator y) :=
      hν.ofReal_norm_toLp_le_cotypeAt_mul_of_card_le hd hT
        (by simpa using card_filter_dyadicBlock_le (n := n) 0)
    _ ≤ _ := by
      gcongr
      exact lawNorm_indicator_le hs _ y

/-- The first length `a (2 ^ (j + 1) - 1)` after the `j`-th dyadic block is at most the
`ℓ²` average of that block, which the length-`2ʲ` cotype constant controls. -/
private theorem two_pow_mul_normSeq_sq_le (hν : MemLp id s ν) (hs : 1 ≤ s)
    {y : Fin n → E} (hy : Antitone fun i ↦ ‖y i‖) (j : ℕ)
    (hd : cotypeAt E ν 2 s (2 ^ j) ≠ ∞) :
    2 ^ j * normSeq y (2 ^ (j + 1) - 1) ^ (2 : ℝ) ≤
      (cotypeAt E ν 2 s (2 ^ j) * lawNorm ν s y) ^ (2 : ℝ) := by
  classical
  set a := normSeq y
  by_cases hjn : n ≤ 2 ^ (j + 1) - 1
  · simp [a, normSeq, not_lt.mpr hjn]
  push Not at hjn
  have hT (i : Fin n) (hi : i ∉ univ.filter fun i : Fin n ↦ i ∈ dyadicBlock n j) :
      (dyadicBlock n j).indicator y i = 0 :=
    Set.indicator_of_notMem (by simpa using hi) y
  -- The block sum of squares, written over `ℕ`.
  set g : ℕ → ℝ≥0∞ := fun i ↦ if Nat.log 2 (i + 1) = j then a i ^ (2 : ℝ) else 0
  have hblock : ∑ i, ‖(dyadicBlock n j).indicator y i‖ₑ ^ (2 : ℝ) = ∑ i ∈ range n, g i := by
    rw [← Fin.sum_univ_eq_sum_range g n]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ dyadicBlock n j
    · simp [← normSeq_val, g, a, hi.out]
    · have hi' : Nat.log 2 ((i : ℕ) + 1) ≠ j := hi
      simp [g, hi', ENNReal.zero_rpow_of_pos two_pos]
  have hcard : (Ico (2 ^ j - 1) (2 ^ (j + 1) - 1)).card = 2 ^ j := by
    rw [Nat.card_Ico, pow_succ]
    have := Nat.one_le_two_pow (n := j)
    omega
  calc
    (2 : ℝ≥0∞) ^ j * a (2 ^ (j + 1) - 1) ^ (2 : ℝ) =
        ∑ _i ∈ Ico (2 ^ j - 1) (2 ^ (j + 1) - 1), a (2 ^ (j + 1) - 1) ^ (2 : ℝ) := by
      simp [hcard]
    _ ≤ ∑ i ∈ Ico (2 ^ j - 1) (2 ^ (j + 1) - 1), g i := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [mem_Ico] at hi
      have hlog : Nat.log 2 (i + 1) = j :=
        (Nat.log_eq_iff (.inr ⟨one_lt_two, Nat.succ_ne_zero _⟩)).mpr (by
          have := Nat.one_le_two_pow (n := j)
          constructor <;> omega)
      simp only [g, hlog, ↓reduceIte]
      exact ENNReal.rpow_le_rpow (antitone_normSeq hy (by omega)) two_pos.le
    _ ≤ ∑ i ∈ range n, g i :=
      sum_le_sum_of_subset (fun i hi ↦ by simp only [mem_Ico, mem_range] at hi ⊢; omega)
    _ = ENNReal.ofReal ‖WithLp.toLp 2 ((dyadicBlock n j).indicator y)‖ ^ (2 : ℝ) := by
      rw [← hblock, ← ENNReal.ofReal_ofNat 2, ofReal_norm_toLp_eq two_pos, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ _ := by
      gcongr
      refine (hν.ofReal_norm_toLp_le_cotypeAt_mul_of_card_le hd hT
        (card_filter_dyadicBlock_le j)).trans ?_
      gcongr
      exact lawNorm_indicator_le hs _ y

/-- The dyadic sample after the `j`-th block, weighted by the length `2 ^ (j + 1)` of the next
block, is controlled by the weighted length-`2ʲ` cotype constant. -/
private theorem two_pow_succ_mul_normSeq_rpow_le (hν : MemLp id s ν) (hs : 1 ≤ s) (hq : 0 < q)
    {y : Fin n → E} (hy : Antitone fun i ↦ ‖y i‖) (j : ℕ)
    (hd : cotypeAt E ν 2 s (2 ^ j) ≠ ∞) :
    2 ^ (j + 1) * normSeq y (2 ^ (j + 1) - 1) ^ q ≤ 2 *
      (((2 : ℝ≥0∞) ^ j) ^ (1 / q - 1 / 2) * cotypeAt E ν 2 s (2 ^ j)) ^ q *
        lawNorm ν s y ^ q := by
  have h := ENNReal.rpow_le_rpow (two_pow_mul_normSeq_sq_le hν hs hy j hd)
    (by positivity : (0 : ℝ) ≤ q / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_div_cancel₀ _ two_ne_zero] at h
  -- Split the block length `2 ^ (j + 1)` into the weight and the power `(2ʲ) ^ (q/2)`.
  have h2 : (2 : ℝ≥0∞) ^ (j + 1) =
      2 * (((2 : ℝ≥0∞) ^ j) ^ (1 / q - 1 / 2)) ^ q * ((2 : ℝ≥0∞) ^ j) ^ (q / 2) := by
    rw [← ENNReal.rpow_mul, mul_assoc, ← ENNReal.rpow_add _ _ (by simp) (by simp),
      show (1 / q - 1 / 2) * q + q / 2 = 1 by field_simp; ring, ENNReal.rpow_one, pow_succ,
      mul_comm]
  calc
    _ = 2 * (((2 : ℝ≥0∞) ^ j) ^ (1 / q - 1 / 2)) ^ q *
        (((2 : ℝ≥0∞) ^ j) ^ (q / 2) * normSeq y (2 ^ (j + 1) - 1) ^ q) := by
      rw [h2]
      ring
    _ ≤ 2 * (((2 : ℝ≥0∞) ^ j) ^ (1 / q - 1 / 2)) ^ q *
        (cotypeAt E ν 2 s (2 ^ j) * lawNorm ν s y) ^ q := by
      gcongr
    _ = _ := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      ring

/-- The cotype estimate for one tuple with decreasing lengths, when all the dyadic
second-moment constants are finite. -/
private theorem ofReal_norm_toLp_le_of_antitone (hν : MemLp id s ν) (hs : 1 ≤ s) (hq : 0 < q)
    (hd : ∀ k, cotypeAt E ν 2 s (2 ^ k) ≠ ∞) {y : Fin n → E} (hy : Antitone fun i ↦ ‖y i‖) :
    ENNReal.ofReal ‖WithLp.toLp (ENNReal.ofReal q) y‖ ≤ 3 ^ (1 / q) * (∑' k : ℕ,
      (((2 : ℝ≥0∞) ^ k) ^ (1 / q - 1 / 2) * cotypeAt E ν 2 s (2 ^ k)) ^ q) ^ (1 / q) *
        lawNorm ν s y := by
  set a := normSeq y
  set H := lawNorm ν s y
  set w : ℕ → ℝ≥0∞ := fun k ↦ ((2 : ℝ≥0∞) ^ k) ^ (1 / q - 1 / 2) * cotypeAt E ν 2 s (2 ^ k)
  set W := ∑' k, w k ^ q
  have hstep (j : ℕ) : 2 ^ (j + 1) * a (2 ^ (j + 1) - 1) ^ q ≤ 2 * w j ^ q * H ^ q :=
    two_pow_succ_mul_normSeq_rpow_le hν hs hq hy j (hd j)
  have hW (k : ℕ) : w k ^ q ≤ W := le_tsum (fun k ↦ w k ^ q) k
  have hsum : ∑ i, ‖y i‖ₑ ^ q ≤ 3 * W * H ^ q := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    calc
      ∑ i, ‖y i‖ₑ ^ q = ∑ i ∈ range (m + 1), a i ^ q := (sum_range_normSeq_rpow hq le_rfl).symm
      _ ≤ ∑ i ∈ range (2 ^ (m + 1) - 1), a i ^ q :=
        sum_le_sum_of_subset (range_subset_range.mpr (by
          have := (m + 1).lt_two_pow_self
          omega))
      _ ≤ ∑ k ∈ range (m + 1), 2 ^ k * a (2 ^ k - 1) ^ q :=
        sum_range_rpow_le_sum_range_two_pow_mul (antitone_normSeq hy) hq.le _
      _ = ∑ j ∈ range m, 2 ^ (j + 1) * a (2 ^ (j + 1) - 1) ^ q + a 0 ^ q := by
        rw [sum_range_succ']
        simp
      _ ≤ ∑ j ∈ range m, 2 * w j ^ q * H ^ q + w 0 ^ q * H ^ q := by
        refine add_le_add (sum_le_sum fun j _ ↦ hstep j) ?_
        have h0 := ENNReal.rpow_le_rpow (normSeq_zero_le hν hs (by simpa using hd 0) y) hq.le
        simpa [w, ENNReal.mul_rpow_of_nonneg _ _ hq.le] using h0
      _ = (2 * ∑ j ∈ range m, w j ^ q + w 0 ^ q) * H ^ q := by
        simp only [add_mul, mul_sum, sum_mul]
      _ ≤ (2 * W + W) * H ^ q := by
        gcongr
        · exact sum_le_tsum _
        · exact hW 0
      _ = 3 * W * H ^ q := by ring
  calc
    _ = (∑ i, ‖y i‖ₑ ^ q) ^ (1 / q) := ofReal_norm_toLp_eq hq y
    _ ≤ (3 * W * H ^ q) ^ (1 / q) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- **Cotype from a dyadic sum of second-moment constants.** For `0 < q`, a real or complex
coefficient law invariant under negation with finite `s`-th moment, and `1 ≤ s`, the uniform
cotype constant with sequence exponent `q` is at most `3 ^ (1/q)` times the weighted dyadic
`ℓᵠ` norm of the cotype constants `d(2ᵏ)` with sequence exponent two:
`c(q;s) ≤ 3 ^ (1/q) (∑ₖ ((2ᵏ) ^ (1/q - 1/2) d(2ᵏ)) ^ q) ^ (1/q)`. -/
theorem cot_le_three_rpow_mul_tsum_dyadic_rpow_rpow (hν : MemLp id s ν) (hs : 1 ≤ s)
    (hq : 0 < q) :
    cot E ν (ENNReal.ofReal q) s ≤ 3 ^ (1 / q) * (∑' k : ℕ,
      (((2 : ℝ≥0∞) ^ k) ^ (1 / q - 1 / 2) * cotypeAt E ν 2 s (2 ^ k)) ^ q) ^ (1 / q) := by
  set W := ∑' k : ℕ, (((2 : ℝ≥0∞) ^ k) ^ (1 / q - 1 / 2) * cotypeAt E ν 2 s (2 ^ k)) ^ q
  by_cases hC : 3 ^ (1 / q) * W ^ (1 / q) = ∞
  · rw [hC]
    exact le_top
  have hWt : W ≠ ∞ := by
    rintro hW
    rw [hW, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (by positivity)] at hC
    exact hC rfl
  have hd (k : ℕ) : cotypeAt E ν 2 s (2 ^ k) ≠ ∞ := by
    intro hk
    refine hWt (eq_top_mono (le_tsum _ k) ?_)
    rw [hk, ENNReal.mul_top (by simp), ENNReal.top_rpow_of_pos hq]
  refine (hν.cot_le_iff hC).mpr fun n x ↦ ?_
  have h := ofReal_norm_toLp_le_of_antitone hν hs hq hd
    (y := x ∘ Tuple.sortDesc fun i ↦ ‖x i‖) (Tuple.antitone_sortDesc fun i ↦ ‖x i‖)
  rwa [lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv] at h

/-- **Cotype from a dyadic sum at matched moments.** For `2 ≤ q < ∞` and a real or complex
coefficient law invariant under negation with finite `q`-th moment, the cotype constant with
sequence exponent and moment `q` is controlled by the second-moment cotype constants `d(2ᵏ)` at
moment two: `c(q;q) ≤ 3 ^ (1/q) (∑ₖ ((2ᵏ) ^ (1/q - 1/2) d(2ᵏ)) ^ q) ^ (1/q)`. -/
theorem cot_ofReal_le_three_rpow_mul_tsum_dyadic_rpow_rpow
    (hν : MemLp id (ENNReal.ofReal q) ν) (hq : 2 ≤ q) :
    cot E ν (ENNReal.ofReal q) (ENNReal.ofReal q) ≤ 3 ^ (1 / q) * (∑' k : ℕ,
      (((2 : ℝ≥0∞) ^ k) ^ (1 / q - 1 / 2) * cotypeAt E ν 2 2 (2 ^ k)) ^ q) ^ (1 / q) := by
  have hq₀ : 0 < q := by linarith
  refine (cot_le_three_rpow_mul_tsum_dyadic_rpow_rpow hν
    (by simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q)) hq₀).trans ?_
  gcongr
  exact cotypeAt_anti_moment (by simpa using ENNReal.ofReal_le_ofReal hq)

end Cotype

end TauCeti.TypeCotype
