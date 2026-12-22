/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Length
public import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.ENorm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Size

/-!
# Type and cotype from the second-moment constants at dyadic lengths

Write `t(N) = typeAt E ν 2 2 N` and `d(N) = cotypeAt E ν 2 2 N` for the optimal type and cotype
constants with sequence exponent and moment two at length `N`. Weighting their values at the
dyadic lengths `N = 2 ^ k` by `N ^ (1 / b - 1 / 2)` and taking the `ℓᵇ` norm over `k ≥ 0`
gives an upper bound for the optimal constants at every other exponent:

* `TauCeti.TypeCotype.tau_le_two_rpow_mul_tsum_typeAt_two`: for conjugate exponents `p` and
  `b` and every moment `s ≤ 2`, `τ(p; s) ≤ 2 ^ (1 / p) ‖(2 ^ (k (1 / b - 1 / 2)) t(2 ^ k))ₖ‖_b`,
  for every probability coefficient law;
* `TauCeti.TypeCotype.cot_le_three_rpow_mul_tsum_cotypeAt_two`: for `0 < q < ∞` and every moment
  `s ≥ 2`, `c(q; s) ≤ 3 ^ (1 / q) ‖(2 ^ (k (1 / q - 1 / 2)) d(2 ^ k))ₖ‖_q`, for a sign-symmetric
  probability coefficient law over `ℝ` or `ℂ` with finite second moment.

Together with the lower bounds `TauCeti.TypeCotype.iSup_card_rpow_mul_typeAt_two_le` and
`TauCeti.TypeCotype.iSup_card_rpow_mul_cotypeAt_two_le`, these reduce nontrivial type and
finite cotype to the growth of the second-moment constants along the dyadic lengths.

## Implementation notes

The proof sorts the vectors by decreasing norm and cuts the sorted tuple into the dyadic blocks
`2 ^ k - 1 ≤ i < 2 ^ (k + 1) - 1`. Every vector of the `k`-th block is no longer than each of
the `2 ^ (k - 1)` vectors with indices in `[2 ^ (k - 1), 2 ^ k)` (only the index `0` when
`k = 0`), so its length is bounded by their average. For type, the triangle inequality over the
blocks and Hölder's inequality in `k` give the bound; these comparison sets partition the
indices, which accounts for the factor two. For cotype, the second-moment cotype estimate on
the comparison set, together with the fact that deleting vectors does not increase the random
norm, bounds every vector of the block.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3.c, pp. 100–102.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Finset
open scoped ENNReal

namespace TauCeti.TypeCotype

/-! ### Dyadic blocks of indices -/

/-- An index whose bit length is the dyadic block number of `i` precedes `i`. -/
private theorem le_of_size_eq_log {i j : ℕ} (h : Nat.size j = Nat.log 2 (i + 1)) : j ≤ i := by
  have h₁ : j < 2 ^ Nat.size j := Nat.size_le.mp le_rfl
  have h₂ : 2 ^ Nat.log 2 (i + 1) ≤ i + 1 := Nat.pow_log_le_self 2 i.succ_ne_zero
  rw [h] at h₁
  omega

/-- The `k`-th dyadic block `2 ^ k ≤ i + 1 < 2 ^ (k + 1)` of indices of `Fin n`. -/
private def dyadicBlock (n k : ℕ) : Finset (Fin n) := {i | Nat.log 2 (i + 1) = k}

/-- The indices of `Fin n` of bit length `k`, that is `[2 ^ (k - 1), 2 ^ k)` for `k ≥ 1`
and `{0}` for `k = 0`. -/
private def bitLengthSet (n k : ℕ) : Finset (Fin n) := {j | Nat.size j = k}

private theorem mem_dyadicBlock {n k : ℕ} {i : Fin n} :
    i ∈ dyadicBlock n k ↔ Nat.log 2 (i + 1) = k := by
  simp [dyadicBlock]

private theorem mem_bitLengthSet {n k : ℕ} {j : Fin n} :
    j ∈ bitLengthSet n k ↔ Nat.size j = k := by
  simp [bitLengthSet]

/-- Counting a property of `Fin n` through the values in `ℕ`. -/
private theorem card_filter_fin (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #{j : Fin n | P j} = #((Iio n).filter P) := by
  rw [← card_map Fin.valEmbedding, ← Fin.map_valEmbedding_univ, filter_map]
  rfl

/-- If the block of length `2 ^ k` meets `Fin n`, then exactly `2 ^ (k - 1)` indices of `Fin n`
have bit length `k`. -/
private theorem card_bitLengthSet {n k : ℕ} (hk : 2 ^ k ≤ n) :
    #(bitLengthSet n k) = 2 ^ (k - 1) := by
  rw [bitLengthSet, card_filter_fin n (Nat.size · = k)]
  rcases k with _ | k
  · have : (Iio n).filter (fun j ↦ Nat.size j = 0) = {0} := by
      ext j
      simp only [mem_filter, mem_Iio, mem_singleton, Nat.size_eq_zero]
      exact ⟨And.right, fun h ↦ ⟨by rw [h]; simp at hk; omega, h⟩⟩
    simp [this]
  · have : (Iio n).filter (fun j ↦ Nat.size j = k + 1) = Ico (2 ^ k) (2 ^ (k + 1)) := by
      ext j
      simp only [mem_filter, mem_Iio, mem_Ico]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨Nat.lt_size.mp (h ▸ Nat.lt_succ_self k), Nat.size_le.mp h.le⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₂.trans_le hk, le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)⟩
    rw [this, Nat.card_Ico, pow_succ]
    simp only [add_tsub_cancel_right]
    omega

/-- The `k`-th dyadic block of `Fin n` has at most `2 ^ k` indices. -/
private theorem card_dyadicBlock_le (n k : ℕ) : #(dyadicBlock n k) ≤ 2 ^ k := by
  rw [dyadicBlock, card_filter_fin n (fun i ↦ Nat.log 2 (i + 1) = k)]
  calc
    _ ≤ #(Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)) := by
      refine card_le_card fun i hi ↦ ?_
      obtain ⟨-, hi⟩ := mem_filter.mp hi
      have h₁ := Nat.pow_log_le_self 2 i.succ_ne_zero
      have h₂ := Nat.lt_pow_succ_log_self one_lt_two (i + 1)
      rw [hi] at h₁ h₂
      rw [mem_Ico]
      omega
    _ = 2 ^ k := by
      rw [Nat.card_Ico, pow_succ]
      have := Nat.one_le_two_pow (n := k)
      omega

/-- An antitone function at an index of the `k`-th dyadic block, multiplied by `2 ^ (k - 1)`,
is bounded by its sum over the indices of bit length `k`. -/
private theorem pow_mul_le_sum_bitLengthSet {n k : ℕ} {f : Fin n → ℝ≥0∞} (hf : Antitone f)
    {i : Fin n} (hi : i ∈ dyadicBlock n k) :
    (2 ^ (k - 1) : ℝ≥0∞) * f i ≤ ∑ j ∈ bitLengthSet n k, f j := by
  rw [mem_dyadicBlock] at hi
  have hk : 2 ^ k ≤ n := hi ▸ (Nat.pow_log_le_self 2 (i : ℕ).succ_ne_zero).trans i.isLt
  have h := card_nsmul_le_sum (bitLengthSet n k) f (f i) fun j hj ↦
    hf (Fin.le_iff_val_le_val.mpr (le_of_size_eq_log ((mem_bitLengthSet.mp hj).trans hi.symm)))
  rwa [card_bitLengthSet hk, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h

/-- Summing over the dyadic blocks recovers the sum over all indices. -/
private theorem sum_range_sum_dyadicBlock {n : ℕ} (f : Fin n → ℝ≥0∞) :
    ∑ k ∈ range n, ∑ i ∈ dyadicBlock n k, f i = ∑ i, f i :=
  sum_fiberwise_of_maps_to (g := fun i : Fin n ↦ Nat.log 2 (i + 1)) (fun i _ ↦ mem_range.mpr
    ((Nat.log_lt_self 2 (i : ℕ).succ_ne_zero).trans_le i.isLt)) f

/-- Summing over the sets of indices of each bit length recovers the sum over all indices. -/
private theorem sum_range_sum_bitLengthSet {n : ℕ} (f : Fin n → ℝ≥0∞) :
    ∑ k ∈ range n, ∑ j ∈ bitLengthSet n k, f j = ∑ j, f j :=
  sum_fiberwise_of_maps_to (g := fun j : Fin n ↦ Nat.size j) (fun j _ ↦ mem_range.mpr
    ((Nat.size_le.mpr (Nat.lt_two_pow_self)).trans_lt j.isLt)) f

/-! ### Type -/

section TypeBound

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p s : ℝ≥0∞} {b : ℝ}

/-- The `ℓ²` norm of the `k`-th dyadic block of a tuple sorted by decreasing norm is bounded by
the `ℓᴾ` mass of the indices of bit length `k`. -/
private theorem ofReal_norm_toLp_two_dyadicBlock_le {n : ℕ} {P : ℝ} (hP : 0 < P)
    (x : Fin n → E) (hx : Antitone fun i ↦ ‖x i‖) (k : ℕ) :
    ENNReal.ofReal ‖WithLp.toLp 2 ((dyadicBlock n k : Set (Fin n)).indicator x)‖ ≤
      (2 ^ k : ℝ≥0∞) ^ (1 / 2 - 1 / P) * (2 * ∑ j ∈ bitLengthSet n k, ‖x j‖ₑ ^ P) ^ (1 / P) := by
  set T := 2 * ∑ j ∈ bitLengthSet n k, ‖x j‖ₑ ^ P
  have hc₀ : (2 ^ k : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc : (2 ^ k : ℝ≥0∞) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  -- Each vector of the block has `P`-th power at most `T / 2 ^ k`.
  have hentry (i : Fin n) (hi : i ∈ dyadicBlock n k) :
      ‖x i‖ₑ ^ (2 : ℝ) ≤ (T / 2 ^ k) ^ (2 / P) := by
    have hanti : Antitone fun i ↦ ‖x i‖ₑ ^ P := fun i j hij ↦
      ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr (hx hij)) hP.le
    have h := pow_mul_le_sum_bitLengthSet hanti hi
    have hpow : (2 ^ k : ℝ≥0∞) ≤ 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ one_le_two (by omega)
    have hP' : ‖x i‖ₑ ^ P ≤ T / 2 ^ k := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc₀) (Or.inl hc), mul_comm]
      calc
        (2 ^ k : ℝ≥0∞) * ‖x i‖ₑ ^ P ≤ 2 * 2 ^ (k - 1) * ‖x i‖ₑ ^ P := mul_le_mul' hpow le_rfl
        _ ≤ T := by rw [mul_assoc]; exact mul_le_mul' le_rfl h
    calc
      ‖x i‖ₑ ^ (2 : ℝ) = (‖x i‖ₑ ^ P) ^ (2 / P) := by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hP.ne']
      _ ≤ (T / 2 ^ k) ^ (2 / P) := ENNReal.rpow_le_rpow hP' (by positivity)
  rw [PiLp.ofReal_norm_toLp_indicator_eq_sum (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  calc
    _ ≤ (#(dyadicBlock n k) • (T / 2 ^ k) ^ (2 / P)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (sum_le_card_nsmul _ _ _ hentry) (by norm_num)
    _ ≤ ((2 ^ k : ℝ≥0∞) * (T / 2 ^ k) ^ (2 / P)) ^ (1 / 2 : ℝ) := by
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast card_dyadicBlock_le n k
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        ENNReal.div_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_sub _ _ hc₀ hc]
      have : 2 / P * (1 / 2) = 1 / P := by field_simp
      rw [this]
      simp only [div_eq_mul_inv]
      ring

/-- The dyadic type estimate for a tuple sorted by decreasing norm, at moment two. -/
private theorem lawNorm_two_le_of_antitone (hpb : p.toReal.HolderConjugate b) {n : ℕ}
    (x : Fin n → E) (hx : Antitone fun i ↦ ‖x i‖) :
    lawNorm ν 2 x ≤ 2 ^ (1 / p.toReal) *
      (∑' k : ℕ, ((2 ^ k : ℝ≥0∞) ^ (1 / b - 1 / 2) * typeAt E ν 2 2 (2 ^ k)) ^ b) ^ (1 / b) *
        ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  set P := p.toReal
  have hP : 0 < P := hpb.pos
  have hexp : 1 / b - 1 / 2 = 1 / 2 - 1 / P := by
    have := hpb.inv_add_inv_eq_one
    simp only [one_div]
    linarith
  set w : ℕ → ℝ≥0∞ := fun k ↦ (2 ^ k : ℝ≥0∞) ^ (1 / b - 1 / 2) * typeAt E ν 2 2 (2 ^ k)
  set S : ℕ → ℝ≥0∞ := fun k ↦ ∑ j ∈ bitLengthSet n k, ‖x j‖ₑ ^ P
  -- The tuple is the sum of its dyadic blocks.
  have hsplit : x = ∑ k ∈ range n, (dyadicBlock n k : Set (Fin n)).indicator x := by
    funext i
    simp only [Finset.sum_apply, Set.indicator_apply, mem_coe, mem_dyadicBlock]
    have hi : Nat.log 2 (i + 1) ∈ range n :=
      mem_range.mpr ((Nat.log_lt_self 2 (i : ℕ).succ_ne_zero).trans_le i.isLt)
    simp [sum_ite_eq, hi]
  -- The `P`-th powers of the comparison masses add up to twice the `ℓᴾ` mass of the tuple.
  have hmass : ∑ k ∈ range n, ((2 * S k) ^ (1 / P)) ^ P = 2 * ∑ j, ‖x j‖ₑ ^ P := by
    simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one, ← mul_sum, S,
      sum_range_sum_bitLengthSet]
  calc
    lawNorm ν 2 x ≤ ∑ k ∈ range n, lawNorm ν 2 ((dyadicBlock n k : Set (Fin n)).indicator x) := by
      conv_lhs => rw [hsplit]
      exact le_sum_of_subadditive _ lawNorm_zero.le (lawNorm_add_le one_le_two) _ _
    _ ≤ ∑ k ∈ range n, w k * (2 * S k) ^ (1 / P) := by
      refine sum_le_sum fun k _ ↦ ?_
      refine (lawNorm_le_typeAt_mul_of_support_subset (p := 2) (card_dyadicBlock_le n k)
        Set.support_indicator_subset).trans ?_
      calc
        _ ≤ typeAt E ν 2 2 (2 ^ k) *
            ((2 ^ k : ℝ≥0∞) ^ (1 / 2 - 1 / P) * (2 * S k) ^ (1 / P)) :=
          mul_le_mul' le_rfl (ofReal_norm_toLp_two_dyadicBlock_le hP x hx k)
        _ = w k * (2 * S k) ^ (1 / P) := by
          simp only [w, hexp]
          ring
    _ ≤ (∑ k ∈ range n, w k ^ b) ^ (1 / b) *
        (∑ k ∈ range n, ((2 * S k) ^ (1 / P)) ^ P) ^ (1 / P) :=
      ENNReal.inner_le_Lp_mul_Lq _ _ _ hpb.symm
    _ ≤ (∑' k, w k ^ b) ^ (1 / b) * (2 ^ (1 / P) * ENNReal.ofReal ‖WithLp.toLp p x‖) := by
      rw [hmass, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hP.le),
        PiLp.ofReal_norm_toLp_eq_sum hP]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum _)
        (one_div_nonneg.mpr hpb.symm.pos.le)) le_rfl
    _ = _ := by ring

/-- **Type from dyadic second-moment constants.** For conjugate exponents `p` and `b` and every
moment `s ≤ 2`, the optimal type constant is at most `2 ^ (1 / p)` times the `ℓᵇ` norm of the
weighted second-moment constants `2 ^ (k (1 / b - 1 / 2)) typeAt E ν 2 2 (2 ^ k)`, `k ≥ 0`. -/
theorem tau_le_two_rpow_mul_tsum_typeAt_two (hpb : p.toReal.HolderConjugate b) (hs : s ≤ 2) :
    tau E ν p s ≤ 2 ^ (1 / p.toReal) *
      (∑' k : ℕ, ((2 ^ k : ℝ≥0∞) ^ (1 / b - 1 / 2) * typeAt E ν 2 2 (2 ^ k)) ^ b) ^ (1 / b) := by
  refine tau_le_iff.mpr fun n x ↦ ?_
  let σ := Tuple.sortDesc fun i ↦ ‖x i‖
  have h := lawNorm_two_le_of_antitone (ν := ν) hpb (x ∘ σ)
    (Tuple.antitone_sortDesc fun i ↦ ‖x i‖)
  rw [lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv] at h
  exact (lawNorm_mono_exponent hs x).trans h

end TypeBound

/-! ### Cotype -/

section Cotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant] {q s : ℝ≥0∞}

/-- In a tuple sorted by decreasing norm, every vector of the `k`-th dyadic block is controlled by
the second-moment cotype constant at length `2 ^ (k - 1)` and the random norm of the tuple. -/
private theorem pow_mul_enorm_rpow_le (hν : MemLp id 2 ν) {Q : ℝ} (hQ : 0 < Q) {n k : ℕ}
    (x : Fin n → E) (hx : Antitone fun i ↦ ‖x i‖) {i : Fin n} (hi : i ∈ dyadicBlock n k)
    (hd : cotypeAt E ν 2 2 (2 ^ (k - 1)) ≠ ∞) :
    (2 ^ (k - 1) : ℝ≥0∞) * ‖x i‖ₑ ^ Q ≤
      ((2 ^ (k - 1) : ℝ≥0∞) ^ (1 / Q - 1 / 2) * cotypeAt E ν 2 2 (2 ^ (k - 1))) ^ Q *
        lawNorm ν 2 x ^ Q := by
  set m : ℝ≥0∞ := 2 ^ (k - 1)
  set d := cotypeAt E ν 2 2 (2 ^ (k - 1))
  have hm₀ : m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm : m ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hk : 2 ^ k ≤ n :=
    mem_dyadicBlock.mp hi ▸ (Nat.pow_log_le_self 2 (i : ℕ).succ_ne_zero).trans i.isLt
  -- Compare with the `2 ^ (k - 1)` preceding vectors of bit length `k`, then apply cotype there.
  have hsq : m * ‖x i‖ₑ ^ (2 : ℝ) ≤ (d * lawNorm ν 2 x) ^ (2 : ℝ) := by
    have hanti : Antitone fun i ↦ ‖x i‖ₑ ^ (2 : ℝ) := fun i j hij ↦
      ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr (hx hij)) (by norm_num)
    refine (pow_mul_le_sum_bitLengthSet hanti hi).trans ?_
    have hnorm :=
      PiLp.ofReal_norm_toLp_indicator_eq_sum (r := 2) (by norm_num) (bitLengthSet n k) x
    simp only [ENNReal.toReal_ofNat] at hnorm
    have hcot := hν.ofReal_norm_toLp_le_cotypeAt_mul_of_support_subset hd
      (card_bitLengthSet hk).le (Set.support_indicator_subset (f := x))
    rw [hnorm] at hcot
    have hdel := lawNorm_indicator_le (ν := ν) one_le_two (bitLengthSet n k : Set (Fin n)) x
    calc
      ∑ j ∈ bitLengthSet n k, ‖x j‖ₑ ^ (2 : ℝ) =
          ((∑ j ∈ bitLengthSet n k, ‖x j‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        norm_num
      _ ≤ (d * lawNorm ν 2 x) ^ (2 : ℝ) := by
        gcongr
        exact hcot.trans (mul_le_mul' le_rfl hdel)
  -- Raise to the power `Q / 2` and rebalance the powers of `m`.
  have hQ2 : m ^ (Q / 2) * ‖x i‖ₑ ^ Q ≤ (d * lawNorm ν 2 x) ^ Q := by
    have := ENNReal.rpow_le_rpow hsq (by positivity : 0 ≤ Q / 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ two_ne_zero] at this
  calc
    m * ‖x i‖ₑ ^ Q = m ^ (1 - Q / 2) * (m ^ (Q / 2) * ‖x i‖ₑ ^ Q) := by
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ hm₀ hm, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ m ^ (1 - Q / 2) * (d * lawNorm ν 2 x) ^ Q := by gcongr
    _ = (m ^ (1 / Q - 1 / 2) * d) ^ Q * lawNorm ν 2 x ^ Q := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hQ.le, ENNReal.mul_rpow_of_nonneg _ _ hQ.le,
        ← ENNReal.rpow_mul]
      have : (1 / Q - 1 / 2) * Q = 1 - Q / 2 := by field_simp
      rw [this, mul_assoc]

/-- In a tuple sorted by decreasing norm, the `ℓ^Q` mass of the `k`-th dyadic block, multiplied
by `2 ^ (k - 1)`, is controlled by the second-moment cotype constant at length `2 ^ (k - 1)`. -/
private theorem pow_mul_sum_dyadicBlock_le (hν : MemLp id 2 ν) {Q : ℝ} (hQ : 0 < Q) {n : ℕ}
    (x : Fin n → E) (hx : Antitone fun i ↦ ‖x i‖) (k : ℕ)
    (hd : cotypeAt E ν 2 2 (2 ^ (k - 1)) ≠ ∞) :
    (2 ^ (k - 1) : ℝ≥0∞) * ∑ i ∈ dyadicBlock n k, ‖x i‖ₑ ^ Q ≤
      2 ^ k * (((2 ^ (k - 1) : ℝ≥0∞) ^ (1 / Q - 1 / 2) * cotypeAt E ν 2 2 (2 ^ (k - 1))) ^ Q *
        lawNorm ν 2 x ^ Q) := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ dyadicBlock n k,
          ((2 ^ (k - 1) : ℝ≥0∞) ^ (1 / Q - 1 / 2) * cotypeAt E ν 2 2 (2 ^ (k - 1))) ^ Q *
            lawNorm ν 2 x ^ Q :=
      sum_le_sum fun _ hi ↦ pow_mul_enorm_rpow_le hν hQ x hx hi hd
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast card_dyadicBlock_le n k

/-- The dyadic cotype estimate for a tuple sorted by decreasing norm, at moment two. -/
private theorem ofReal_norm_toLp_le_of_antitone (hν : MemLp id 2 ν) (hq₀ : q ≠ 0) (hq : q ≠ ∞)
    (hT : ∑' k : ℕ, ((2 ^ k : ℝ≥0∞) ^ (1 / q.toReal - 1 / 2) *
      cotypeAt E ν 2 2 (2 ^ k)) ^ q.toReal ≠ ∞)
    {n : ℕ} (x : Fin n → E) (hx : Antitone fun i ↦ ‖x i‖) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ 3 ^ (1 / q.toReal) *
      (∑' k : ℕ, ((2 ^ k : ℝ≥0∞) ^ (1 / q.toReal - 1 / 2) *
        cotypeAt E ν 2 2 (2 ^ k)) ^ q.toReal) ^ (1 / q.toReal) * lawNorm ν 2 x := by
  set Q := q.toReal
  have hQ : 0 < Q := ENNReal.toReal_pos hq₀ hq
  set w : ℕ → ℝ≥0∞ := fun k ↦ (2 ^ k : ℝ≥0∞) ^ (1 / Q - 1 / 2) * cotypeAt E ν 2 2 (2 ^ k)
  set T := ∑' k, w k ^ Q
  set H := lawNorm ν 2 x
  have hw (k : ℕ) : w k ^ Q ≤ T := le_tsum (fun k ↦ w k ^ Q) k
  have hd (k : ℕ) : cotypeAt E ν 2 2 (2 ^ k) ≠ ∞ := by
    intro h
    have := (hw k).trans_lt hT.lt_top
    simp [w, h, hQ, ENNReal.top_rpow_of_pos, ENNReal.mul_top] at this
  have hblock (k : ℕ) :
      (2 ^ (k - 1) : ℝ≥0∞) * ∑ i ∈ dyadicBlock n k, ‖x i‖ₑ ^ Q ≤
        2 ^ k * (w (k - 1) ^ Q * H ^ Q) :=
    pow_mul_sum_dyadicBlock_le hν hQ x hx k (hd _)
  have hsum : ∑ i, ‖x i‖ₑ ^ Q ≤ 3 * T * H ^ Q := by
    rw [← sum_range_sum_dyadicBlock]
    rcases n with _ | n
    · simp
    rw [sum_range_succ']
    have h0 := hblock 0
    simp only [zero_tsub, pow_zero, one_mul] at h0
    have hsucc (k : ℕ) : ∑ i ∈ dyadicBlock (n + 1) (k + 1), ‖x i‖ₑ ^ Q ≤
        2 * (w k ^ Q * H ^ Q) := by
      have h := hblock (k + 1)
      rw [add_tsub_cancel_right, pow_succ, mul_assoc] at h
      exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp h
    calc
      _ ≤ ∑ k ∈ range n, 2 * (w k ^ Q * H ^ Q) + w 0 ^ Q * H ^ Q :=
        add_le_add (sum_le_sum fun k _ ↦ hsucc k) h0
      _ = (2 * ∑ k ∈ range n, w k ^ Q + w 0 ^ Q) * H ^ Q := by
        rw [mul_sum, add_mul, sum_mul]
        simp_rw [mul_assoc]
      _ ≤ (2 * T + T) * H ^ Q := by
        gcongr
        · exact sum_le_tsum _
        · exact hw 0
      _ = 3 * T * H ^ Q := by ring
  rw [PiLp.ofReal_norm_toLp_eq_sum hQ]
  calc
    _ ≤ (3 * T * H ^ Q) ^ (1 / Q) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hQ.ne', ENNReal.rpow_one]

/-- **Cotype from dyadic second-moment constants.** For `0 < q < ∞` and every moment `s ≥ 2`,
the optimal cotype constant of a sign-symmetric coefficient law with finite second moment is at
most `3 ^ (1 / q)` times the `ℓ^q` norm of the weighted second-moment constants
`2 ^ (k (1 / q - 1 / 2)) cotypeAt E ν 2 2 (2 ^ k)`, `k ≥ 0`. -/
theorem cot_le_three_rpow_mul_tsum_cotypeAt_two (hν : MemLp id 2 ν) (hq₀ : q ≠ 0)
    (hq : q ≠ ∞) (hs : 2 ≤ s) :
    cot E ν q s ≤ 3 ^ (1 / q.toReal) *
      (∑' k : ℕ, ((2 ^ k : ℝ≥0∞) ^ (1 / q.toReal - 1 / 2) *
        cotypeAt E ν 2 2 (2 ^ k)) ^ q.toReal) ^ (1 / q.toReal) := by
  by_cases hT : ∑' k : ℕ, ((2 ^ k : ℝ≥0∞) ^ (1 / q.toReal - 1 / 2) *
      cotypeAt E ν 2 2 (2 ^ k)) ^ q.toReal = ∞
  · rw [hT, ENNReal.top_rpow_of_pos (by simp [ENNReal.toReal_pos hq₀ hq]),
      ENNReal.mul_top (by simp)]
    exact le_top
  rw [cot_def]
  refine iSup_le fun n ↦ ?_
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
  let σ := Tuple.sortDesc fun i ↦ ‖x i‖
  have h := ofReal_norm_toLp_le_of_antitone hν hq₀ hq hT (x ∘ σ)
    (Tuple.antitone_sortDesc fun i ↦ ‖x i‖)
  rw [lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv] at h
  exact h.trans (mul_le_mul' le_rfl (lawNorm_mono_exponent hs x))

end Cotype

end TauCeti.TypeCotype
