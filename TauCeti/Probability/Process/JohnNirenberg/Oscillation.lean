/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Probability.Process.StoppedValue

/-!
# Conditional oscillations of adapted sequences

Let `f : ℤ → Ω → E` be a sequence indexed by `ℤ` and `ℱ` a filtration. A test of the
oscillation of `f` consists of a time `k`, an `ℱₖ`-measurable set `A` of positive finite measure,
and the increment `‖fₙ - fₖ₋₁‖` from the last value `fₖ₋₁` known before time `k`, averaged over
`A` in the `p`-th power mean. This file defines the two conditional oscillations

* `TauCeti.oscillation μ ℱ f p` (`A_p`), the supremum of these power means over all tests and all
  deterministic times `n ≥ k`;
* `TauCeti.maximalOscillation μ ℱ f p` (`B_p`), the same supremum with the running oscillation
  `⨆ n ≥ k, ‖fₙ - fₖ₋₁‖` inside the average,

and proves `A_p ≤ B_p` (`TauCeti.oscillation_le_maximalOscillation`). The John–Nirenberg
inequality for adapted sequences bounds `B_p` in turn by a multiple of `A_q`, for all exponents
`p, q > 0`.

The first step of that bound tests `A_q` at a stopping time. If `τ ≥ k` is a stopping time on
`A ∈ ℱₖ`, then counting only the finite values of `τ`,

`∫_A ‖f_τ - fₖ₋₁‖^q ≤ 2^max(q, 1) A_q^q μ(A)`

(`TauCeti.setLIntegral_eNorm_stoppedValue_sub_rpow_le`). Indeed, on `A ∩ {τ = j}` with `j < N`
compare `f_j` with `f_N`: the set lies in `ℱⱼ`, so the increment `f_N - f_j` is a test of `A_q`
starting at time `j + 1`, and these sets are disjoint. The remaining increment `f_N - fₖ₋₁` is a
test on `A` itself, and the constant comes from `(x + y)^q ≤ 2^(max(q, 1) - 1) (x^q + y^q)`.
Markov's inequality turns the moment bound into a bound on the part of `A` where the stopped
oscillation exceeds a given height (`TauCeti.rpow_mul_measure_inter_lt_stopped_le`). Both
statements hold for sets of finite measure, and for all of `ℱₖ` when `μ` is σ-finite on `ℱₖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Section 3.2.d, pp. 187–191.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E} {p q : ℝ} {k : ℤ} {A : Set Ω}

/-- The conditional `p`-oscillation `A_p` of a sequence `f` indexed by `ℤ`: the supremum, over
times `k ≤ n` and `ℱₖ`-measurable sets `A` of positive finite measure, of the `p`-th power mean
over `A` of the increment `‖fₙ - fₖ₋₁‖`. -/
noncomputable def oscillation (μ : Measure Ω) (F : Filtration ℤ m) (f : ℤ → Ω → E) (p : ℝ) :
    ℝ≥0∞ :=
  ⨆ (k : ℤ) (A : Set Ω) (_ : MeasurableSet[F k] A) (_ : 0 < μ A) (_ : μ A < ∞) (n : ℤ)
    (_ : k ≤ n), (⨍⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ p ∂μ) ^ p⁻¹

/-- The maximal conditional `p`-oscillation `B_p` of a sequence `f` indexed by `ℤ`: the supremum,
over times `k` and `ℱₖ`-measurable sets `A` of positive finite measure, of the `p`-th power mean
over `A` of the running oscillation `⨆ n ≥ k, ‖fₙ - fₖ₋₁‖`. -/
noncomputable def maximalOscillation (μ : Measure Ω) (F : Filtration ℤ m) (f : ℤ → Ω → E)
    (p : ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (A : Set Ω) (_ : MeasurableSet[F k] A) (_ : 0 < μ A) (_ : μ A < ∞),
    (⨍⁻ ω in A, (⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ) ^ p ∂μ) ^ p⁻¹

/-- The conditional oscillation is at most `c` exactly when every test of it is. -/
theorem oscillation_le_iff {c : ℝ≥0∞} :
    oscillation μ F f p ≤ c ↔ ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A →
      μ A < ∞ → ∀ n, k ≤ n → (⨍⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [oscillation, iSup_le_iff]

/-- The maximal conditional oscillation is at most `c` exactly when every test of it is. -/
theorem maximalOscillation_le_iff {c : ℝ≥0∞} :
    maximalOscillation μ F f p ≤ c ↔ ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A →
      μ A < ∞ → (⨍⁻ ω in A, (⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ) ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [maximalOscillation, iSup_le_iff]

/-- Each test of the conditional oscillation is bounded by it. -/
theorem le_oscillation (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A) (h_top : μ A < ∞) {n : ℤ}
    (hkn : k ≤ n) :
    (⨍⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ oscillation μ F f p :=
  oscillation_le_iff.1 le_rfl k A hA h₀ h_top n hkn

/-- Each test of the maximal conditional oscillation is bounded by it. -/
theorem le_maximalOscillation (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A) (h_top : μ A < ∞) :
    (⨍⁻ ω in A, (⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ) ^ p ∂μ) ^ p⁻¹ ≤ maximalOscillation μ F f p :=
  maximalOscillation_le_iff.1 le_rfl k A hA h₀ h_top

/-- The conditional oscillation is at most the maximal conditional oscillation, since a power
mean is monotone in the function averaged. -/
theorem oscillation_le_maximalOscillation (μ : Measure Ω) (F : Filtration ℤ m) (f : ℤ → Ω → E)
    (p : ℝ) : oscillation μ F f p ≤ maximalOscillation μ F f p := by
  refine oscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ le_trans ?_ (le_maximalOscillation hA h₀
    h_top)
  have hle (ω : Ω) : ‖f n ω - f (k - 1) ω‖ₑ ≤ ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ :=
    le_iSup₂_of_le n hkn le_rfl
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · -- For a negative exponent both powers reverse the order.
    have anti {x y : ℝ≥0∞} {z : ℝ} (hz : z < 0) (hxy : x ≤ y) : y ^ z ≤ x ^ z := by
      rw [show z = -(-z) by ring, ENNReal.rpow_neg y, ENNReal.rpow_neg x, ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow hxy (by linarith)
    exact anti (inv_lt_zero.2 hp) <| setLAverage_mono_ae _ <| ae_of_all _ fun ω ↦ anti hp (hle ω)
  · simp
  · exact ENNReal.rpow_le_rpow (setLAverage_mono_ae _ <| ae_of_all _ fun ω ↦
      ENNReal.rpow_le_rpow (hle ω) hp.le) (inv_nonneg.2 hp.le)

/-- A test of the conditional `q`-oscillation, written as a set integral: for `k ≤ n` and an
`ℱₖ`-measurable set `A` of finite measure, `∫_A ‖fₙ - fₖ₋₁‖^q ≤ A_q^q μ(A)`. -/
theorem setLIntegral_eNorm_sub_rpow_le_oscillation (hq : 0 ≤ q) {n : ℤ} (hkn : k ≤ n)
    (hA : MeasurableSet[F k] A) (hA_top : μ A ≠ ∞) :
    ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤ oscillation μ F f q ^ q * μ A := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rcases eq_or_ne (μ A) 0 with h₀ | h₀
  · simp [setLIntegral_measure_zero _ _ h₀, h₀]
  have h := le_oscillation (f := f) (p := q) hA (pos_iff_ne_zero.2 h₀) hA_top.lt_top hkn
  rw [ENNReal.rpow_inv_le_iff hq, setLAverage_eq] at h
  calc ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ
      = (∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ) / μ A * μ A :=
        (ENNReal.div_mul_cancel h₀ hA_top).symm
    _ ≤ oscillation μ F f q ^ q * μ A := by gcongr

/-- On `A`, a stopping time `τ ≥ k` is finite exactly on the disjoint sets `A ∩ {τ = k + i}`. -/
private theorem inter_ne_top_eq_iUnion {τ : Ω → WithTop ℤ}
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    A ∩ {ω | τ ω ≠ ⊤} = ⋃ i : ℕ, A ∩ {ω | τ ω = ↑(k + i)} := by
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
  refine ⟨fun ⟨hω, hne⟩ ↦ ?_, fun ⟨i, hω, hi⟩ ↦ ⟨hω, by simp [hi]⟩⟩
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 hne
  have hkj : k ≤ j := by simpa [← hj] using hk ω hω
  exact ⟨(j - k).toNat, hω, by rw [← hj]; congr 1; omega⟩

private theorem pairwise_disjoint_inter_eq (τ : Ω → WithTop ℤ) :
    Pairwise (Function.onFun Disjoint fun i : ℕ ↦ A ∩ {ω | τ ω = ↑(k + i)}) := by
  intro i j hij
  refine disjoint_left.2 fun ω hi hj ↦ hij ?_
  have := hi.2.symm.trans hj.2
  rw [WithTop.coe_inj] at this
  omega

/-- The `q`-th moment of the stopped increment over the part of `A` where `τ ≥ k` is finite
splits into the moments of the increments over `A ∩ {τ = k + i}`. -/
private theorem setLIntegral_eNorm_stoppedValue_sub_rpow_eq_tsum {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, ‖stoppedValue f τ ω - f (k - 1) ω‖ₑ ^ q ∂μ =
      ∑' i : ℕ, ∫⁻ ω in A ∩ {ω | τ ω = ↑(k + i)}, ‖f (k + i) ω - f (k - 1) ω‖ₑ ^ q ∂μ := by
  rw [inter_ne_top_eq_iUnion hk, lintegral_iUnion (fun i ↦ F.le _ _
    ((F.mono (by omega) _ hA).inter (hτ.measurableSet_eq _))) (pairwise_disjoint_inter_eq τ)]
  refine tsum_congr fun i ↦ setLIntegral_congr_fun (F.le _ _
    ((F.mono (by omega) _ hA).inter (hτ.measurableSet_eq _))) fun ω hω ↦ ?_
  rw [stoppedValue_of_eq (show τ ω = ↑(k + i) from hω.2)]

/-- Compare an increment `fⱼ - fₗ` on an `ℱⱼ`-measurable set `B` of finite measure with the
increment `f_N - fₗ` from a later time `N`: the difference `f_N - fⱼ` is a test of the conditional
oscillation starting at time `j + 1`, and `(x + y)^q ≤ 2^(max(q, 1) - 1) (x^q + y^q)`. -/
private theorem setLIntegral_eNorm_sub_rpow_le_of_lt (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hq : 0 ≤ q) {j N l : ℤ} (hjN : j < N) {B : Set Ω} (hB : MeasurableSet[F j] B)
    (hB_top : μ B ≠ ∞) :
    ∫⁻ ω in B, ‖f j ω - f l ω‖ₑ ^ q ∂μ ≤ 2 ^ (max q 1 - 1) *
      (oscillation μ F f q ^ q * μ B + ∫⁻ ω in B, ‖f N ω - f l ω‖ₑ ^ q ∂μ) := by
  have hconv (x y : ℝ≥0∞) : (x + y) ^ q ≤ 2 ^ (max q 1 - 1) * (x ^ q + y ^ q) := by
    rcases le_total 1 q with h | h
    · rw [max_eq_left h]
      exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ h
    · rw [max_eq_right h, sub_self, ENNReal.rpow_zero, one_mul]
      exact ENNReal.rpow_add_le_add_rpow _ _ hq h
  have hc_top : (2 : ℝ≥0∞) ^ (max q 1 - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (le_max_right _ _)) ENNReal.ofNat_ne_top
  have hstep := setLIntegral_eNorm_sub_rpow_le_oscillation (f := f) hq (k := j + 1) (n := N)
    (by omega) (F.mono (by omega) _ hB) hB_top
  rw [add_sub_cancel_right] at hstep
  calc ∫⁻ ω in B, ‖f j ω - f l ω‖ₑ ^ q ∂μ
      ≤ ∫⁻ ω in B, 2 ^ (max q 1 - 1) * (‖f N ω - f j ω‖ₑ ^ q + ‖f N ω - f l ω‖ₑ ^ q) ∂μ := by
        refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow ?_ hq).trans (hconv _ _)
        rw [← sub_sub_sub_cancel_left (f l ω) (f j ω) (f N ω), add_comm]
        exact eNorm_sub_le
    _ = 2 ^ (max q 1 - 1) * (∫⁻ ω in B, ‖f N ω - f j ω‖ₑ ^ q ∂μ +
          ∫⁻ ω in B, ‖f N ω - f l ω‖ₑ ^ q ∂μ) := by
        have hmeas : AEMeasurable (fun ω ↦ ‖f N ω - f j ω‖ₑ ^ q) (μ.restrict B) :=
          (((hf N).sub (hf j)).eNorm.pow_const q).restrict
        rw [lintegral_const_mul' _ _ hc_top, lintegral_add_left' hmeas]
    _ ≤ _ := by gcongr

/-- The finite partial sums of the decomposition in
`setLIntegral_eNorm_stoppedValue_sub_rpow_eq_tsum` are bounded by `2^max(q, 1) A_q^q μ(A)`:
compare each stopped increment with the increment from the time `k + N`, which is a test of the
conditional oscillation on `A` itself. -/
private theorem sum_setLIntegral_inter_eq_le (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hq : 0 ≤ q) {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A)
    (hA_top : μ A ≠ ∞) (N : ℕ) :
    ∑ i ∈ Finset.range N, ∫⁻ ω in A ∩ {ω | τ ω = ↑(k + i)}, ‖f (k + i) ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤
      2 ^ max q 1 * oscillation μ F f q ^ q * μ A := by
  set B : ℕ → Set Ω := fun i ↦ A ∩ {ω | τ ω = ↑(k + i)}
  set O := oscillation μ F f q
  have hBF (i : ℕ) : MeasurableSet[F (k + i)] (B i) :=
    (F.mono (by omega) _ hA).inter (hτ.measurableSet_eq _)
  have hdisj : PairwiseDisjoint (↑(Finset.range N)) B :=
    fun i _ j _ hij ↦ pairwise_disjoint_inter_eq τ hij
  have hmass : ∑ i ∈ Finset.range N, μ (B i) ≤ μ A := by
    rw [← measure_biUnion_finset hdisj fun i _ ↦ F.le _ _ (hBF i)]
    exact measure_mono (iUnion₂_subset fun i _ ↦ inter_subset_left)
  have htail : ∑ i ∈ Finset.range N, ∫⁻ ω in B i, ‖f (k + N) ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤
      O ^ q * μ A := by
    rw [← lintegral_biUnion_finset hdisj fun i _ ↦ F.le _ _ (hBF i)]
    exact (lintegral_mono_set (iUnion₂_subset fun i _ ↦ inter_subset_left)).trans
      (setLIntegral_eNorm_sub_rpow_le_oscillation hq (by omega) hA hA_top)
  calc ∑ i ∈ Finset.range N, ∫⁻ ω in B i, ‖f (k + i) ω - f (k - 1) ω‖ₑ ^ q ∂μ
      ≤ ∑ i ∈ Finset.range N, 2 ^ (max q 1 - 1) *
          (O ^ q * μ (B i) + ∫⁻ ω in B i, ‖f (k + N) ω - f (k - 1) ω‖ₑ ^ q ∂μ) :=
        Finset.sum_le_sum fun i hi ↦ setLIntegral_eNorm_sub_rpow_le_of_lt hf hq
          (by simp at hi; omega) (hBF i) (measure_ne_top_of_subset inter_subset_left hA_top)
    _ = 2 ^ (max q 1 - 1) * (O ^ q * ∑ i ∈ Finset.range N, μ (B i) +
          ∑ i ∈ Finset.range N, ∫⁻ ω in B i, ‖f (k + N) ω - f (k - 1) ω‖ₑ ^ q ∂μ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 ^ (max q 1 - 1) * (O ^ q * μ A + O ^ q * μ A) := by gcongr
    _ = 2 ^ max q 1 * O ^ q * μ A := by
        conv_rhs => rw [show max q 1 = (max q 1 - 1) + 1 by ring,
          ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
        ring

/-- **Stopped oscillation moment.** Let `τ ≥ k` be a stopping time on an `ℱₖ`-measurable set
`A` of finite measure. Counting only the finite values of `τ`, the stopped increment
`‖f_τ - fₖ₋₁‖` satisfies `∫_A ‖f_τ - fₖ₋₁‖^q ≤ 2^max(q, 1) A_q^q μ(A)`. -/
theorem setLIntegral_eNorm_stoppedValue_sub_rpow_le_of_ne_top
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hq : 0 ≤ q) {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A) (hA_top : μ A ≠ ∞)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, ‖stoppedValue f τ ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤
      2 ^ max q 1 * oscillation μ F f q ^ q * μ A := by
  rw [setLIntegral_eNorm_stoppedValue_sub_rpow_eq_tsum hτ hA hk]
  exact ENNReal.tsum_le_of_sum_range_le (sum_setLIntegral_inter_eq_le hf hq hτ hA hA_top)

/-- **Stopped oscillation moment.** Let `τ ≥ k` be a stopping time on an `ℱₖ`-measurable set
`A`, and let `μ` be σ-finite on `ℱₖ`. Counting only the finite values of `τ`, the stopped
increment `‖f_τ - fₖ₋₁‖` satisfies `∫_A ‖f_τ - fₖ₋₁‖^q ≤ 2^max(q, 1) A_q^q μ(A)`. -/
theorem setLIntegral_eNorm_stoppedValue_sub_rpow_le [SigmaFinite (μ.trim (F.le k))]
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hq : 0 ≤ q) {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, ‖stoppedValue f τ ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤
      2 ^ max q 1 * oscillation μ F f q ^ q * μ A := by
  set S := spanningSets (μ.trim (F.le k))
  have hS (i : ℕ) : MeasurableSet[F k] (S i) := measurableSet_spanningSets _ i
  have hU : A ∩ {ω | τ ω ≠ ⊤} = ⋃ i, A ∩ S i ∩ {ω | τ ω ≠ ⊤} := by
    rw [← iUnion_inter, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hmono : Monotone fun i ↦ A ∩ S i ∩ {ω | τ ω ≠ ⊤} := fun i j hij ↦
    inter_subset_inter_left _ (inter_subset_inter_right _ (monotone_spanningSets _ hij))
  rw [hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun i ↦ ?_
  have hfin : μ (A ∩ S i) ≠ ∞ := by
    refine measure_ne_top_of_subset inter_subset_right ?_
    rw [← trim_measurableSet_eq (F.le k) (hS i)]
    exact (measure_spanningSets_lt_top _ i).ne
  calc _ ≤ 2 ^ max q 1 * oscillation μ F f q ^ q * μ (A ∩ S i) :=
        setLIntegral_eNorm_stoppedValue_sub_rpow_le_of_ne_top hf hq hτ (hA.inter (hS i)) hfin
          fun ω hω ↦ hk ω hω.1
    _ ≤ 2 ^ max q 1 * oscillation μ F f q ^ q * μ A := by
        gcongr
        exact inter_subset_left

/-- Markov's inequality for the stopped increments: the part of `A` where `τ ≥ k` is finite and
`‖f_τ - fₖ₋₁‖ > a` has `a^q` times its measure bounded by `∫_A ‖f_τ - fₖ₋₁‖^q`. -/
private theorem rpow_mul_measure_inter_lt_stopped_le_setLIntegral
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hq : 0 ≤ q) {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A) (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω)
    (a : ℝ≥0∞) :
    a ^ q * μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ a < ‖f j ω - f (k - 1) ω‖ₑ}) ≤
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, ‖stoppedValue f τ ω - f (k - 1) ω‖ₑ ^ q ∂μ := by
  set B : ℕ → Set Ω := fun i ↦ A ∩ {ω | τ ω = ↑(k + i)}
  have hB (i : ℕ) : MeasurableSet (B i) :=
    F.le _ _ ((F.mono (by omega) _ hA).inter (hτ.measurableSet_eq _))
  have hsub : A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ a < ‖f j ω - f (k - 1) ω‖ₑ} ⊆
      ⋃ i : ℕ, B i ∩ {ω | a < ‖f (k + i) ω - f (k - 1) ω‖ₑ} := by
    rintro ω ⟨hω, j, hj, hlt⟩
    have hkj : k ≤ j := by simpa [hj] using hk ω hω
    have hj' : j = k + (j - k).toNat := by omega
    exact mem_iUnion.2 ⟨(j - k).toNat, ⟨hω, by simp only [mem_ofPred_eq]; rw [hj, ← hj']⟩,
      by simp only [mem_ofPred_eq]; rwa [← hj']⟩
  rw [setLIntegral_eNorm_stoppedValue_sub_rpow_eq_tsum hτ hA hk]
  calc a ^ q * μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ a < ‖f j ω - f (k - 1) ω‖ₑ})
      ≤ a ^ q * ∑' i : ℕ, μ (B i ∩ {ω | a < ‖f (k + i) ω - f (k - 1) ω‖ₑ}) := by
        gcongr
        exact (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' i : ℕ, a ^ q * μ (B i ∩ {ω | a < ‖f (k + i) ω - f (k - 1) ω‖ₑ}) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i : ℕ, ∫⁻ ω in B i, ‖f (k + i) ω - f (k - 1) ω‖ₑ ^ q ∂μ := by
        refine tsum_le_tsum fun i ↦ ?_
        calc a ^ q * μ (B i ∩ {ω | a < ‖f (k + i) ω - f (k - 1) ω‖ₑ})
            ≤ a ^ q * μ.restrict (B i) {ω | a ^ q ≤ ‖f (k + i) ω - f (k - 1) ω‖ₑ ^ q} := by
              rw [Measure.restrict_apply' (hB i), inter_comm]
              refine mul_le_mul_right (measure_mono (inter_subset_inter_left _ fun ω hω ↦ ?_)) _
              exact ENNReal.rpow_le_rpow (le_of_lt hω) hq
          _ ≤ ∫⁻ ω in B i, ‖f (k + i) ω - f (k - 1) ω‖ₑ ^ q ∂μ :=
              mul_meas_ge_le_lintegral₀
                (((hf _).sub (hf _)).eNorm.pow_const q).restrict _

/-- **Stopped oscillation tail.** Let `τ ≥ k` be a stopping time on an `ℱₖ`-measurable set `A`
of finite measure. The part of `A` where `τ` is finite and the stopped increment `‖f_τ - fₖ₋₁‖`
exceeds `a` has measure at most `2^max(q, 1) (A_q / a)^q μ(A)`, written without division. -/
theorem rpow_mul_measure_inter_lt_stopped_le_of_ne_top
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hq : 0 ≤ q) {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A) (hA_top : μ A ≠ ∞)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) (a : ℝ≥0∞) :
    a ^ q * μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ a < ‖f j ω - f (k - 1) ω‖ₑ}) ≤
      2 ^ max q 1 * oscillation μ F f q ^ q * μ A :=
  (rpow_mul_measure_inter_lt_stopped_le_setLIntegral hf hq hτ hA hk a).trans
    (setLIntegral_eNorm_stoppedValue_sub_rpow_le_of_ne_top hf hq hτ hA hA_top hk)

/-- **Stopped oscillation tail.** Let `τ ≥ k` be a stopping time on an `ℱₖ`-measurable set `A`,
and let `μ` be σ-finite on `ℱₖ`. The part of `A` where `τ` is finite and the stopped increment
`‖f_τ - fₖ₋₁‖` exceeds `a` has measure at most `2^max(q, 1) (A_q / a)^q μ(A)`, written without
division. -/
theorem rpow_mul_measure_inter_lt_stopped_le [SigmaFinite (μ.trim (F.le k))]
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hq : 0 ≤ q) {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) (a : ℝ≥0∞) :
    a ^ q * μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ a < ‖f j ω - f (k - 1) ω‖ₑ}) ≤
      2 ^ max q 1 * oscillation μ F f q ^ q * μ A :=
  (rpow_mul_measure_inter_lt_stopped_le_setLIntegral hf hq hτ hA hk a).trans
    (setLIntegral_eNorm_stoppedValue_sub_rpow_le hf hq hτ hA hk)

end TauCeti
