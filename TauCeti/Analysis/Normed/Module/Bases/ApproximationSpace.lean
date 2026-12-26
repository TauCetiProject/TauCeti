/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Analysis.MeanInequalities.DiscreteHardy
import TauCeti.Analysis.MeanInequalities.DyadicCondensation
import TauCeti.Analysis.Normed.Lp.DecreasingRearrangement
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Approximation spaces of `n`-term approximation from an unconditional basis

Let `b` be an unconditional basis and `σ_N(f)` the distance from `f` to the linear combinations of
at most `N` basis vectors. Suppose that `b` has Temlyakov's `p`-property: a sum over `S` whose
coefficients have norm at most (at least) `M` has norm at most (at least) a constant times
`M (#S)^{1/p}`. Then the decay of `σ_N(f)` is described exactly by the size of the coefficients
`c_i(f)`. With `c*` the decreasing rearrangement of `(‖c_i(f)‖)_i`, `0 < α` and `0 < q ≤ ∞`, the
two quantities

`‖f‖ + ‖(2^{jα} σ_{2^j}(f))_j‖_{ℓ_q}` and `‖((n + 1)^{α + 1/p - 1/q} c*_n)_n‖_{ℓ_q}`

are each at most a constant times the other. The first is the dyadic quasi-norm of the
approximation space `A^α_q` of `n`-term approximation, and the second is the quasi-norm of the
Lorentz sequence space `ℓ_{τ,q}` with `1/τ = α + 1/p`. For `q = τ` it is the `ℓ_τ` quasi-norm of the
coefficients.

Each of the two estimates uses only one half of Temlyakov's property, so they are stated separately.
The bound on the errors uses the upper half, and holds for the sums of any family of vectors. The
bound on the coefficients uses the lower half and a uniform bound on the coordinate projections.

## Main results

* `TauCeti.exists_eNorm_sub_sum_le_tsum_decreasingRearrangement`: the error of keeping the
  coefficients above `c*_{2^j}` is at most a constant times `∑_{k ≥ j} 2^{k/p} c*_{2^k}`.
* `GeneralSchauderBasis.add_one_rpow_mul_decreasingRearrangement_le_infEDist`: conversely
  `(n + 1)^{1/p} c*_{m+n}` is at most a constant times `σ_m(f)`.
* `TauCeti.exists_eNorm_add_eLpNorm_infEDist_le` and
  `GeneralSchauderBasis.exists_eLpNorm_decreasingRearrangement_le`: the two estimates between the
  approximation quasi-norm and the Lorentz quasi-norm.
* `TauCeti.exists_eNorm_add_rpow_tsum_infEDist_le` and
  `GeneralSchauderBasis.exists_rpow_tsum_coord_le`: the case `q = τ`.
* `UnconditionalSchauderBasis.exists_rpow_tsum_coord_le_and_le`: the equivalence for `q = τ` in a
  Banach space.

## Implementation notes

The error `σ_N(f)` is written as `Metric.infEDist`, with values in `ℝ≥0∞`. The `ℓ_q` quasi-norm of a
sequence is its `L^q` seminorm `eLpNorm · q count`, as in the discrete Hardy inequalities
that the proof uses. Since `TauCeti.decreasingRearrangement` is indexed from `0`, its term at `n` is
the `(n + 1)`-st largest coefficient.

## References

* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.
* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications 32,
  North-Holland, 2003, §§4.2–4.3.
* V. N. Temlyakov, *The best m-term approximation and greedy algorithms*, Adv. Comput. Math. 8
  (1998), 249–265.
-/

public section

open Filter Finset MeasureTheory Measure Topology
open scoped ENNReal NNReal

namespace TauCeti

section Family

variable {ι 𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  {e : ι → X} {a : ι → 𝕜} {f : X} {p : ℝ} {C : ℝ≥0}

/-- An upper bound for sums with small coefficients, for sums over at most `N` indices and with
values in `ℝ≥0∞`. -/
private theorem eNorm_sum_le_of_card_le (hp : 0 ≤ p)
    (hC : ∀ (S : Finset ι) (M : ℝ), (∀ i ∈ S, ‖a i‖ ≤ M) →
      ‖∑ i ∈ S, a i • e i‖ ≤ C * M * (#S : ℝ) ^ (1 / p))
    {S : Finset ι} {M : ℝ} {N : ℕ} (hM : 0 ≤ M) (hS : #S ≤ N) (ha : ∀ i ∈ S, ‖a i‖ ≤ M) :
    ‖∑ i ∈ S, a i • e i‖ₑ ≤ C * ENNReal.ofReal M * (N : ℝ≥0∞) ^ (1 / p) := by
  have hp' : 0 ≤ 1 / p := by positivity
  calc ‖∑ i ∈ S, a i • e i‖ₑ ≤ ENNReal.ofReal (C * M * (#S : ℝ) ^ (1 / p)) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC S M ha)
    _ = C * ENNReal.ofReal M * (#S : ℝ≥0∞) ^ (1 / p) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp',
          ENNReal.ofReal_natCast]
    _ ≤ C * ENNReal.ofReal M * (N : ℝ≥0∞) ^ (1 / p) := by gcongr

/-- Let `Λ` be an increasing sequence of finite sets such that sums of `g` over subsets of
`Λ (k + 1) \ Λ k` have norm at most `D k`. Then sums over finite sets that are disjoint from `Λ 0`
and exhausted by the `Λ k`, up to a sum of norm zero, have norm at most `∑ k, D k`. -/
private theorem eNorm_sum_sdiff_le_tsum [DecidableEq ι] {g : ι → X} {Λ : ℕ → Finset ι}
    (hΛ : Monotone Λ) {D : ℕ → ℝ≥0∞}
    (hD : ∀ k, ∀ B ⊆ Λ (k + 1), Disjoint B (Λ k) → ‖∑ i ∈ B, g i‖ₑ ≤ D k)
    {B : Finset ι} {K : ℕ} (hB : ‖∑ i ∈ B \ Λ K, g i‖ₑ = 0) :
    ‖∑ i ∈ B \ Λ 0, g i‖ₑ ≤ ∑' k, D k := by
  have htelescope (K : ℕ) : ‖∑ i ∈ B \ Λ 0, g i‖ₑ ≤
      ∑ k ∈ range K, D k + ‖∑ i ∈ B \ Λ K, g i‖ₑ := by
    induction K with
    | zero => simp
    | succ K ih =>
      refine ih.trans ?_
      rw [sum_range_succ, add_assoc]
      gcongr
      have hsub : (B \ Λ K) \ Λ (K + 1) = B \ Λ (K + 1) := by
        rw [Finset.sdiff_sdiff_left', inter_eq_right.2 (sdiff_subset_sdiff le_rfl (hΛ K.le_succ))]
      rw [← sum_inter_add_sum_sdiff (B \ Λ K) (Λ (K + 1)), hsub]
      refine (eNorm_add_le _ _).trans ?_
      gcongr
      exact hD _ _ inter_subset_right (disjoint_of_subset_left inter_subset_left sdiff_disjoint)
  exact ((htelescope K).trans_eq (by rw [hB, add_zero])).trans (sum_le_tsum _)

/-- **Error of thresholding.** Let `f = ∑ i, a i • e i` with `a i → 0`, and suppose that every
finite partial sum over `S` whose coefficients have norm at most `M` has norm at most
`C * M * #S ^ (1 / p)`. Write `a*` for the decreasing rearrangement of `(‖a i‖)_i`. Then keeping
at most `2 ^ j` terms leaves an error of at most `C 2^{1/p} ∑_{k ≥ j} 2^{k/p} a*_{2^k}`. -/
theorem exists_eNorm_sub_sum_le_tsum_decreasingRearrangement (hp : 0 ≤ p)
    (ha : Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0)) (hf : HasSum (fun i ↦ a i • e i) f)
    (hC : ∀ (S : Finset ι) (M : ℝ), (∀ i ∈ S, ‖a i‖ ≤ M) →
      ‖∑ i ∈ S, a i • e i‖ ≤ C * M * (#S : ℝ) ^ (1 / p)) (j : ℕ) :
    ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ‖f - ∑ i ∈ Λ, a i • e i‖ₑ ≤
      C * 2 ^ (1 / p) * ∑' k : ℕ, (2 : ℝ≥0∞) ^ (((j + k : ℕ) : ℝ) * (1 / p)) *
        ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖a i‖) (2 ^ (j + k))) := by
  classical
  set u := decreasingRearrangement fun i ↦ ‖a i‖ with hu_def
  have hbdd := ha.bddAbove_range_of_cofinite
  -- `Λ k` holds the at most `2 ^ (j + k)` indices of the coefficients above `u (2 ^ (j + k))`.
  let Λ (k : ℕ) : Finset ι := (finite_setOf_decreasingRearrangement_lt hbdd (2 ^ (j + k))).toFinset
  have hΛ (k : ℕ) (i : ι) : i ∈ Λ k ↔ u (2 ^ (j + k)) < ‖a i‖ := by simp [Λ, u]
  have hcard (k : ℕ) : #(Λ k) ≤ 2 ^ (j + k) :=
    card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ (hΛ k i).1 hi
  have hmono : Monotone Λ := fun k l hkl i hi ↦ (hΛ l i).2 <|
    (antitone_decreasingRearrangement (Nat.pow_le_pow_right two_pos (by lia))).trans_lt
      ((hΛ k i).1 hi)
  refine ⟨Λ 0, hcard 0, ?_⟩
  rw [← ENNReal.tsum_mul_left]
  refine le_of_tendsto (hf.sub_const _).eNorm ?_
  filter_upwards [eventually_ge_atTop (Λ 0)] with B hB
  rw [← sum_sdiff hB, add_sub_cancel_right]
  -- For large `K`, all coefficients left outside `Λ K` vanish.
  have hu : Tendsto (fun K ↦ u (2 ^ (j + K))) atTop (𝓝 0) :=
    (tendsto_decreasingRearrangement ha).comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop_mono (fun K ↦ Nat.le_add_left K j) tendsto_id))
  obtain ⟨K, hK⟩ := ((eventually_all_finset (B.filter fun i ↦ 0 < ‖a i‖)).2 fun i hi ↦
    hu.eventually_lt_const (mem_filter.1 hi).2).exists
  refine eNorm_sum_sdiff_le_tsum hmono (K := K) (fun k A hA hA' ↦ ?_) ?_
  · -- The terms of `Λ (k + 1)` outside `Λ k`.
    refine (eNorm_sum_le_of_card_le hp hC (decreasingRearrangement_nonneg (2 ^ (j + k)))
      ((card_le_card hA).trans (hcard _)) fun i hi ↦
        not_lt.1 (mt (hΛ k i).2 (disjoint_left.1 hA' hi))).trans_eq ?_
    rw [← hu_def, ← add_assoc, Nat.cast_pow, Nat.cast_ofNat, pow_succ',
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p), ENNReal.rpow_natCast_mul]
    ring
  · refine le_antisymm ((eNorm_sum_le_of_card_le hp hC le_rfl le_rfl fun i hi ↦ ?_).trans_eq
      (by simp)) bot_le
    by_contra! hi'
    have hi := Finset.mem_sdiff.1 hi
    exact hi.2 ((hΛ _ i).2 (hK i (mem_filter.2 ⟨hi.1, hi'⟩)))

/-- The norm of `f` is bounded by the largest coefficient and the weighted sum of the coefficients
at dyadic positions. -/
private theorem eNorm_le_add_tsum_decreasingRearrangement (hp : 0 ≤ p)
    (ha : Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0)) (hf : HasSum (fun i ↦ a i • e i) f)
    (hC : ∀ (S : Finset ι) (M : ℝ), (∀ i ∈ S, ‖a i‖ ≤ M) →
      ‖∑ i ∈ S, a i • e i‖ ≤ C * M * (#S : ℝ) ^ (1 / p)) :
    ‖f‖ₑ ≤ C * ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖a i‖) 0) +
      C * 2 ^ (1 / p) * ∑' k : ℕ, (2 : ℝ≥0∞) ^ ((k : ℝ) * (1 / p)) *
        ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖a i‖) (2 ^ k)) := by
  obtain ⟨Λ, hΛ, h⟩ := exists_eNorm_sub_sum_le_tsum_decreasingRearrangement hp ha hf hC 0
  have hhead := eNorm_sum_le_of_card_le hp hC (decreasingRearrangement_nonneg 0) hΛ
    fun i _ ↦ le_decreasingRearrangement ha.bddAbove_range_of_cofinite (card_singleton i) (by simp)
  simp only [zero_add] at h
  simp only [pow_zero, Nat.cast_one, ENNReal.one_rpow, mul_one] at hhead
  calc ‖f‖ₑ ≤ ‖∑ i ∈ Λ, a i • e i‖ₑ + ‖f - ∑ i ∈ Λ, a i • e i‖ₑ := by
        simpa using eNorm_add_le (∑ i ∈ Λ, a i • e i) (f - ∑ i ∈ Λ, a i • e i)
    _ ≤ _ := add_le_add hhead h

/-- **Direct estimate.** For `0 < α`, `0 ≤ p` and `q ≠ 0` there is a constant `C'` with the
following property. Let `f = ∑ i, a i • e i` with `a i → 0`, and suppose that every finite partial
sum over `S` whose coefficients have norm at most `M` has norm at most `C * M * #S ^ (1 / p)`. Then
the dyadic approximation quasi-norm of order `α` and fine index `q` of `f`, for approximation by
linear combinations of at most `N` of the vectors `e i`, is at most `C'` times the Lorentz
quasi-norm `‖((n + 1)^{α + 1/p - 1/q} a*_n)_n‖_{ℓ_q}`, where `a*` is the decreasing rearrangement of
`(‖a i‖)_i`. -/
theorem exists_eNorm_add_eLpNorm_infEDist_le {α : ℝ} (hα : 0 < α) (hp : 0 ≤ p) (C : ℝ≥0)
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C' : ℝ≥0, ∀ {e : ι → X} {a : ι → 𝕜} {f : X}, Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0) →
      HasSum (fun i ↦ a i • e i) f →
      (∀ (S : Finset ι) (M : ℝ), (∀ i ∈ S, ‖a i‖ ≤ M) →
        ‖∑ i ∈ S, a i • e i‖ ≤ C * M * (#S : ℝ) ^ (1 / p)) →
      ‖f‖ₑ + eLpNorm (fun j : ℕ ↦ (2 : ℝ≥0∞) ^ ((j : ℝ) * α) * Metric.infEDist f
          {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • e i}) q count ≤
        C' * eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (α + 1 / p - 1 / q.toReal) *
          ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖a i‖) n)) q count := by
  obtain ⟨H, hH⟩ := exists_eLpNorm_two_rpow_mul_rpow_tsum_le hα one_pos q
  obtain ⟨D, hD⟩ := exists_add_eLpNorm_two_rpow_mul_le_of_antitone (α + 1 / p) hq
  set B : ℝ≥0 := C * 2 ^ (1 / p)
  have hB : (B : ℝ≥0∞) = C * 2 ^ (1 / p) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_ofNat]
  refine ⟨(C + 2 * B * H) * D, fun {e a f} ha hf hC ↦ ?_⟩
  set U : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖a i‖) n)
  have hU : Antitone U := fun _ _ hmn ↦
    ENNReal.ofReal_le_ofReal (antitone_decreasingRearrangement hmn)
  set G := eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((α + 1 / p) * k) * U (2 ^ k)) q count
  -- The weighted tails that bound the errors, and Hardy's inequality for them.
  set T : ℕ → ℝ≥0∞ := fun j ↦ (2 : ℝ≥0∞) ^ ((j : ℝ) * α) *
    ∑' k : ℕ, (2 : ℝ≥0∞) ^ (((j + k : ℕ) : ℝ) * (1 / p)) * U (2 ^ (j + k))
  have hT : eLpNorm T q count ≤ H * G := by
    have h := hH fun k ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * (1 / p)) * U (2 ^ k)
    simp only [ENNReal.rpow_one, div_one] at h
    refine h.trans_eq ?_
    congr 2 with k
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    ring_nf
  have herror (j : ℕ) : (2 : ℝ≥0∞) ^ ((j : ℝ) * α) * Metric.infEDist f
      {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • e i} ≤ B * T j := by
    obtain ⟨Λ, hΛ, h⟩ := exists_eNorm_sub_sum_le_tsum_decreasingRearrangement hp ha hf hC j
    rw [mul_left_comm, hB]
    gcongr
    rw [← eDist_eq_eNorm_sub] at h
    exact (Metric.infEDist_le_edist_of_mem (Set.mem_ofPred.2 ⟨Λ, hΛ, a, rfl⟩)).trans h
  have hnorm : ‖f‖ₑ ≤ C * U 0 + B * eLpNorm T q count := by
    refine (eNorm_le_add_tsum_decreasingRearrangement hp ha hf hC).trans ?_
    rw [hB]
    gcongr
    simpa [T] using eNorm_le_eLpNorm_count T 0 hq
  calc _ ≤ (C * U 0 + B * eLpNorm T q count) + B * eLpNorm T q count := by
        gcongr
        rw [← eLpNorm_const_mul_ennreal .of_discrete]
        exact eLpNorm_mono_eNorm .of_discrete fun j ↦ by simpa using herror j
    _ ≤ (C * U 0 + B * (H * G)) + B * (H * G) := by gcongr
    _ = C * U 0 + 2 * B * H * G := by ring
    _ ≤ (C + 2 * B * H) * (U 0 + G) := by
        rw [add_mul]
        gcongr
        exacts [le_self_add, le_add_self]
    _ ≤ (C + 2 * B * H) * (D * _) := by gcongr; exact hD U hU
    _ = _ := by push_cast; ring

/-- **Direct estimate for `ℓ_τ` coefficients.** For `0 < τ < p` there is a constant `C'` with the
following property. Let `f = ∑ i, a i • e i`, and suppose that every finite partial sum over `S`
whose coefficients have norm at most `M` has norm at most `C * M * #S ^ (1 / p)`. Then the dyadic
approximation quasi-norm of order `1/τ - 1/p` and fine index `τ` of `f`, for approximation by linear
combinations of at most `N` of the vectors `e i`, is at most `C'` times the `ℓ_τ` quasi-norm of the
coefficients. -/
theorem exists_eNorm_add_rpow_tsum_infEDist_le {τ : ℝ} (hτ : 0 < τ) (hτp : τ < p) (C : ℝ≥0) :
    ∃ C' : ℝ≥0, ∀ {e : ι → X} {a : ι → 𝕜} {f : X}, HasSum (fun i ↦ a i • e i) f →
      (∀ (S : Finset ι) (M : ℝ), (∀ i ∈ S, ‖a i‖ ≤ M) →
        ‖∑ i ∈ S, a i • e i‖ ≤ C * M * (#S : ℝ) ^ (1 / p)) →
      ‖f‖ₑ + (∑' j : ℕ, ((2 : ℝ≥0∞) ^ ((j : ℝ) * (1 / τ - 1 / p)) * Metric.infEDist f
          {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • e i}) ^ τ) ^ (1 / τ) ≤
        C' * (∑' i, ‖a i‖ₑ ^ τ) ^ (1 / τ) := by
  have hq : ENNReal.ofReal τ ≠ 0 := (ENNReal.ofReal_pos.2 hτ).ne'
  obtain ⟨C', hC'⟩ := exists_eNorm_add_eLpNorm_infEDist_le (ι := ι) (𝕜 := 𝕜) (X := X)
    (sub_pos.2 (one_div_lt_one_div_of_lt hτ hτp)) (hτ.trans hτp).le C hq
  refine ⟨C' + 1, fun {e a f} hf hC ↦ ?_⟩
  obtain htop | htop := eq_or_ne (∑' i, ‖a i‖ₑ ^ τ) ∞
  · rw [htop, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by simp)]
    exact le_top
  have ha : Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0) := by
    have h := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top htop).ennrpow_const τ⁻¹
    simp only [ENNReal.rpow_rpow_inv hτ.ne', ENNReal.zero_rpow_of_pos (inv_pos.2 hτ)] at h
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h := hC' ha hf hC
  simp only [eLpNorm_count_eq_tsum hq ENNReal.ofReal_ne_top, eNorm_eq_self,
    ENNReal.toReal_ofReal hτ.le, sub_add_cancel, sub_self, ENNReal.rpow_zero, one_mul,
    ha.bddAbove_range_of_cofinite.tsum_ofReal_rpow_decreasingRearrangement hτ, ofReal_norm] at h
  refine h.trans ?_
  gcongr
  exact le_self_add

end Family

end TauCeti

open TauCeti

namespace GeneralSchauderBasis

variable {ι 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {L : SummationFilter ι} (b : GeneralSchauderBasis ι 𝕜 X L) {p K C : ℝ}

/-- **Lower estimate for the error of `m`-term approximation.** Let the finite coordinate
projections of `b` have norm at most `K`, and let every linear combination over a finite set `S`
with coefficients of norm at least `M` have norm at least `C * M * #S ^ (1 / p)`, where `0 < C`.
Then `(n + 1)^{1/p} c*_{m+n} ≤ (K / C) σ_m(f)`, where `σ_m(f)` is the distance from `f` to the
linear combinations of at most `m` basis vectors, and `c*` is the decreasing rearrangement of the
norms of the coefficients of `f`. -/
theorem add_one_rpow_mul_decreasingRearrangement_le_infEDist (hC₀ : 0 < C)
    (hK : ∀ A : Finset ι, ‖b.proj A‖ ≤ K)
    (hC : ∀ (S : Finset ι) (a : ι → 𝕜) (M : ℝ), (∀ i ∈ S, M ≤ ‖a i‖) →
      C * M * (#S : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ S, a i • b i‖) (f : X) (m n : ℕ) :
    ((n : ℝ≥0∞) + 1) ^ (1 / p) *
        ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖b.coord i f‖) (m + n)) ≤
      ENNReal.ofReal (K / C) * Metric.infEDist f
        {g | ∃ Λ : Finset ι, #Λ ≤ m ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i} := by
  classical
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK ∅)
  have hn : 0 < ((n : ℝ) + 1) ^ (1 / p) := by positivity
  have hcast : ((n : ℝ≥0∞) + 1) ^ (1 / p) = ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_add (by positivity) one_pos.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hzero : (0 : X) ∈ {g | ∃ Λ : Finset ι, #Λ ≤ m ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i} :=
    ⟨∅, by simp, 0, by simp⟩
  rw [mul_comm (ENNReal.ofReal (K / C)), ← ENNReal.div_le_iff_le_mul
    (.inr (ne_top_of_le_ne_top (edist_ne_top _ _) (Metric.infEDist_le_edist_of_mem hzero)))
    (.inl ENNReal.ofReal_ne_top), Metric.le_infEDist]
  rintro _ ⟨Λ, hΛ, c, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (.inr (edist_ne_top _ _)) (.inl ENNReal.ofReal_ne_top),
    edist_dist, dist_eq_norm, hcast, ← ENNReal.ofReal_mul hn.le,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm, ← le_div_iff₀ hn, decreasingRearrangement_def]
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro M (rfl | ⟨S, hS, hM⟩)
  · positivity
  -- At least `n + 1` of the `m + n + 1` indices in `S` are missed by the approximant.
  obtain ⟨A, hA, hAcard⟩ := exists_subset_card_eq (s := S \ Λ) (n := n + 1)
    (by have := le_card_sdiff Λ S; lia)
  have hproj : b.proj A (∑ i ∈ Λ, c i • b i) = 0 := by
    rw [_root_.map_sum]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, b.proj_apply_basis_mem,
      ite_eq_right fun hiA ↦ (Finset.mem_sdiff.1 (hA hiA)).2 hi, smul_zero]
  have hlow := hC A (fun i ↦ b.coord i f) M fun i hi ↦ hM i (Finset.mem_sdiff.1 (hA hi)).1
  have hup := (b.proj A).le_of_opNorm_le (hK A) (f - ∑ i ∈ Λ, c i • b i)
  rw [map_sub, hproj, sub_zero, b.proj_apply] at hup
  rw [hAcard, Nat.cast_add_one] at hlow
  rw [le_div_iff₀ hn, mul_div_assoc', le_div_iff₀ hC₀]
  linarith

/-- The term of the Lorentz quasi-norm at the dyadic position `2 ^ (k + 1)` is bounded by the `k`-th
term of the dyadic approximation quasi-norm. -/
private theorem two_rpow_mul_decreasingRearrangement_le_infEDist (hC₀ : 0 < C)
    (hK : ∀ A : Finset ι, ‖b.proj A‖ ≤ K)
    (hC : ∀ (S : Finset ι) (a : ι → 𝕜) (M : ℝ), (∀ i ∈ S, M ≤ ‖a i‖) →
      C * M * (#S : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ S, a i • b i‖) (α : ℝ) (f : X) (k : ℕ) :
    (2 : ℝ≥0∞) ^ ((α + 1 / p) * (k + 1 : ℕ)) *
        ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖b.coord i f‖) (2 ^ (k + 1))) ≤
      2 ^ (α + 1 / p) * ENNReal.ofReal (K / C) * (2 ^ ((k : ℝ) * α) * Metric.infEDist f
        {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ k ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i}) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h := b.add_one_rpow_mul_decreasingRearrangement_le_infEDist hC₀ hK hC f (2 ^ k) (2 ^ k - 1)
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos, Nat.cast_pow, Nat.cast_ofNat,
    ← ENNReal.rpow_natCast_mul] at h
  have hexp : (2 : ℝ≥0∞) ^ ((α + 1 / p) * (k + 1 : ℕ)) =
      2 ^ (α + 1 / p) * (2 ^ ((k : ℝ) * α) * 2 ^ ((k : ℝ) * (1 / p))) := by
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    push_cast
    ring_nf
  have hanti : decreasingRearrangement (fun i ↦ ‖b.coord i f‖) (2 ^ (k + 1)) ≤
      decreasingRearrangement (fun i ↦ ‖b.coord i f‖) (2 ^ k + (2 ^ k - 1)) :=
    antitone_decreasingRearrangement (by rw [pow_succ]; lia)
  rw [hexp, mul_assoc, mul_assoc, mul_assoc, mul_left_comm (ENNReal.ofReal (K / C))]
  gcongr _ * (_ * ?_)
  exact le_trans (by gcongr) h

/-- **Inverse estimate.** Let the finite coordinate projections of `b` have norm at most `K`, and
let every linear combination over a finite set `S` with coefficients of norm at least `M` have norm
at least `C * M * #S ^ (1 / p)`, where `0 < C`. For every `α` and `q`, the Lorentz quasi-norm
`‖((n + 1)^{α + 1/p - 1/q} c*_n)_n‖_{ℓ_q}` of the coefficients of `f` is at most a constant times
the dyadic approximation quasi-norm of order `α` and fine index `q` of `f`, for approximation by
linear combinations of at most `N` basis vectors. Here `c*` is the decreasing rearrangement of the
norms of the coefficients of `f`. -/
theorem exists_eLpNorm_decreasingRearrangement_le (hC₀ : 0 < C)
    (hK : ∀ A : Finset ι, ‖b.proj A‖ ≤ K)
    (hC : ∀ (S : Finset ι) (a : ι → 𝕜) (M : ℝ), (∀ i ∈ S, M ≤ ‖a i‖) →
      C * M * (#S : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ S, a i • b i‖) (α : ℝ) (q : ℝ≥0∞) :
    ∃ C' : ℝ≥0, ∀ f : X,
      eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (α + 1 / p - 1 / q.toReal) *
          ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖b.coord i f‖) n)) q count ≤
        C' * (‖f‖ₑ + eLpNorm (fun j : ℕ ↦ (2 : ℝ≥0∞) ^ ((j : ℝ) * α) * Metric.infEDist f
          {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i}) q count) := by
  obtain ⟨D, hD⟩ := exists_eLpNorm_add_one_rpow_mul_le_of_antitone (α + 1 / p) q
  set κ : ℝ≥0 := (K / C).toNNReal
  have hκ : (κ : ℝ≥0∞) = ENNReal.ofReal (K / C) := ENNReal.ofNNReal_toNNReal _
  set A : ℝ≥0 := (ENNReal.LpAddConst q).toNNReal
  have hA : (A : ℝ≥0∞) = ENNReal.LpAddConst q :=
    ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top q).ne
  set B : ℝ≥0 := 2 ^ (α + 1 / p)
  have hB : (B : ℝ≥0∞) = 2 ^ (α + 1 / p) := by
    rw [ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]
  refine ⟨D * (κ + A * (κ + B * κ)), fun f ↦ ?_⟩
  set U : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖b.coord i f‖) n)
  have hU : Antitone U := fun _ _ hmn ↦
    ENNReal.ofReal_le_ofReal (antitone_decreasingRearrangement hmn)
  set E : ℕ → ℝ≥0∞ := fun j ↦ (2 : ℝ≥0∞) ^ ((j : ℝ) * α) * Metric.infEDist f
    {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i}
  have hzero : U 0 ≤ κ * ‖f‖ₑ := by
    simpa [hκ, U] using b.add_one_rpow_mul_decreasingRearrangement_le_infEDist hC₀ hK hC f 0 0
  refine (hD U hU).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  calc U 0 + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((α + 1 / p) * k) * U (2 ^ k)) q count
      ≤ κ * ‖f‖ₑ + A * (κ * ‖f‖ₑ + B * κ * eLpNorm E q count) := by
        refine add_le_add hzero ((eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ _ q).trans ?_)
        rw [← hA]
        gcongr
        · simpa using (hU zero_le_one).trans hzero
        · rw [← eLpNorm_const_mul_ennreal .of_discrete]
          refine eLpNorm_mono_eNorm .of_discrete fun k ↦ ?_
          simpa only [eNorm_eq_self, hB, hκ] using
            b.two_rpow_mul_decreasingRearrangement_le_infEDist hC₀ hK hC α f k
    _ ≤ κ * (‖f‖ₑ + eLpNorm E q count) + A * (κ * (‖f‖ₑ + eLpNorm E q count) +
          B * κ * (‖f‖ₑ + eLpNorm E q count)) := by
        gcongr <;> first | exact le_self_add | exact le_add_self
    _ = _ := by push_cast; ring

/-- **Inverse estimate for `ℓ_τ` coefficients.** Let the finite coordinate projections of `b` have
norm at most `K`, and let every linear combination over a finite set `S` with coefficients of norm
at least `M` have norm at least `C * M * #S ^ (1 / p)`, where `0 < C`. For `0 < τ`, the `ℓ_τ`
quasi-norm of the coefficients of `f` is at most a constant times the dyadic approximation
quasi-norm of order `1/τ - 1/p` and fine index `τ` of `f`, for approximation by linear combinations
of at most `N` basis vectors. -/
theorem exists_rpow_tsum_coord_le {τ : ℝ} (hτ : 0 < τ) (hC₀ : 0 < C)
    (hK : ∀ A : Finset ι, ‖b.proj A‖ ≤ K)
    (hC : ∀ (S : Finset ι) (a : ι → 𝕜) (M : ℝ), (∀ i ∈ S, M ≤ ‖a i‖) →
      C * M * (#S : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ S, a i • b i‖) :
    ∃ C' : ℝ≥0, ∀ f : X, (∑' i, ‖b.coord i f‖ₑ ^ τ) ^ (1 / τ) ≤
      C' * (‖f‖ₑ + (∑' j : ℕ, ((2 : ℝ≥0∞) ^ ((j : ℝ) * (1 / τ - 1 / p)) * Metric.infEDist f
        {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i}) ^ τ) ^
          (1 / τ)) := by
  obtain ⟨C', hC'⟩ := b.exists_eLpNorm_decreasingRearrangement_le hC₀ hK hC (1 / τ - 1 / p)
    (ENNReal.ofReal τ)
  refine ⟨C', fun f ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun i ↦ ‖b.coord i f‖) := by
    refine ⟨K * ‖f‖ / C, ?_⟩
    rintro _ ⟨i, rfl⟩
    have h := (hC {i} (fun i ↦ b.coord i f) ‖b.coord i f‖ (by simp)).trans_eq
      (congrArg norm (b.proj_apply {i} f).symm)
    rw [le_div_iff₀' hC₀]
    simpa only [card_singleton, Nat.cast_one, Real.one_rpow, mul_one] using
      h.trans ((b.proj {i}).le_of_opNorm_le (hK {i}) f)
  have h := hC' f
  simpa only [eLpNorm_count_eq_tsum (ENNReal.ofReal_pos.2 hτ).ne' ENNReal.ofReal_ne_top,
    eNorm_eq_self, ENNReal.toReal_ofReal hτ.le, sub_add_cancel, sub_self, ENNReal.rpow_zero,
    one_mul, hbdd.tsum_ofReal_rpow_decreasingRearrangement hτ, ofReal_norm] using h

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

variable {ι 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (b : UnconditionalSchauderBasis ι 𝕜 X)

/-- **The `ℓ_τ` coefficient space is an approximation space.** In a Banach space, let `b` be an
unconditional basis with Temlyakov's `p`-property: the norm of a linear combination over a finite
set `S` is at most `C₂ * M * #S ^ (1 / p)` if its coefficients have norm at most `M`, and at least
`C₁ * M * #S ^ (1 / p)` if they have norm at least `M`. Then, for `0 < τ < p`, the `ℓ_τ` quasi-norm
of the coefficients of `f` is equivalent to the dyadic approximation quasi-norm of order
`1/τ - 1/p` and fine index `τ` of `f`, for approximation by linear combinations of at most `N` basis
vectors. -/
theorem exists_rpow_tsum_coord_le_and_le {p τ C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hup : ∀ (S : Finset ι) (a : ι → 𝕜) (M : ℝ), (∀ i ∈ S, ‖a i‖ ≤ M) →
      ‖∑ i ∈ S, a i • b i‖ ≤ C₂ * M * (#S : ℝ) ^ (1 / p))
    (hlow : ∀ (S : Finset ι) (a : ι → 𝕜) (M : ℝ), (∀ i ∈ S, M ≤ ‖a i‖) →
      C₁ * M * (#S : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ S, a i • b i‖) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ f : X,
      (∑' i, ‖b.coord i f‖ₑ ^ τ) ^ (1 / τ) ≤
        C * (‖f‖ₑ + (∑' j : ℕ, ((2 : ℝ≥0∞) ^ ((j : ℝ) * (1 / τ - 1 / p)) * Metric.infEDist f
          {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i}) ^ τ) ^
            (1 / τ)) ∧
      ‖f‖ₑ + (∑' j : ℕ, ((2 : ℝ≥0∞) ^ ((j : ℝ) * (1 / τ - 1 / p)) * Metric.infEDist f
          {g | ∃ Λ : Finset ι, #Λ ≤ 2 ^ j ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • b i}) ^ τ) ^ (1 / τ) ≤
        C * (∑' i, ‖b.coord i f‖ₑ ^ τ) ^ (1 / τ) := by
  have hp : 0 < p := hτ.trans hτp
  obtain ⟨C, hC⟩ := b.exists_rpow_tsum_coord_le hτ hC₁ b.norm_proj_le_nnNormProjBound hlow
  obtain ⟨C', hC'⟩ := exists_eNorm_add_rpow_tsum_infEDist_le (ι := ι) (𝕜 := 𝕜) (X := X) hτ hτp
    C₂.toNNReal
  refine ⟨max C C', fun f ↦ ⟨(hC f).trans ?_, (hC' (by simpa using b.expansion f)
    fun S M hM ↦ (hup S _ M hM).trans ?_).trans ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · simp [hp.ne']
    · have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM i hi)
      gcongr
      exact Real.le_coe_toNNReal C₂
  · gcongr
    exact le_max_right _ _

end UnconditionalSchauderBasis
