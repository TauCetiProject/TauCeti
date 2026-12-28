/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.Probability.IndependentSeries.KolmogorovMaximal

/-!
# The central limit theorem for a random number of summands

Let `X 0, X 1, …` be independent identically distributed square-integrable real random variables,
with mean `μ` and variance `v`, and let `N n` be random indices, depending on the `X i` in any way,
such that `N n / n → c` in probability for a constant `c`. Then

```text
(√n)⁻¹ * (∑_{k < N n} X k - N n * μ)  →  N(0, c v)   in distribution.
```

This is Anscombe's theorem for sums. It is the form of the central limit theorem used when a sum is
cut at random times, for instance at the renewals of a regenerative process: there `N n` is the
number of renewals before `n`, which is not independent of the summands.

The proof compares `N n` with the deterministic index `⌊c n⌋₊`. By Kolmogorov's maximal inequality
the partial sums of centred independent variables oscillate by `o(√n)` in probability over windows
of `o(n)` indices, uniformly over the window, so replacing the random index by the deterministic one
does not change the limit.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_exists_le_abs_sum_sub_sum_le`: the oscillation of the
  partial sums of independent centred variables over a window of indices around `m`.
* `ProbabilityTheory.iIndepFun.tendstoInMeasure_inv_sqrt_mul_sum_sub_sum`: the partial sums at two
  indices at distance `o(n)` in probability differ by `o(√n)` in probability.
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub_of_tendstoInMeasure`: the
  **central limit theorem with a random number of summands**.

## References

* F. J. Anscombe, *Large-sample theory of sequential estimation*, Proc. Cambridge Philos. Soc. 48
  (1952), 600–607.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 3.4.6.
-/

public section

open MeasureTheory Filter Finset TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {X : ℕ → Ω → ℝ}

/-- **Oscillation of partial sums over a window.** Let `X i` be independent centred random
variables with variances at most `v`. The probability that some partial sum `∑_{i < k} X i`, with
`k` at distance at most `L` from `m`, is at distance at least `a > 0` from `∑_{i < m} X i` is at
most `8 L v / a ^ 2`. -/
theorem iIndepFun.measureReal_exists_le_abs_sum_sub_sum_le (hind : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, P[X i] = 0) {v : ℝ} (hv : ∀ i, Var[X i; P] ≤ v)
    (m L : ℕ) {a : ℝ} (ha : 0 < a) :
    P.real {ω | ∃ k, m ≤ k + L ∧ k ≤ m + L ∧
      a ≤ |∑ i ∈ range k, X i ω - ∑ i ∈ range m, X i ω|} ≤ 8 * L * v / a ^ 2 := by
  have := hind.isProbabilityMeasure
  -- Compare both partial sums with the one at the left end `p` of the window.
  set p := m - L
  have hshift (j : ℕ) (ω : Ω) : ∑ i ∈ range (p + j), X i ω - ∑ i ∈ range p, X i ω =
      partialSum (fun i => X (p + i)) j ω := by
    rw [sum_range_add, add_sub_cancel_left, partialSum_apply]
  have hsub : {ω | ∃ k, m ≤ k + L ∧ k ≤ m + L ∧
      a ≤ |∑ i ∈ range k, X i ω - ∑ i ∈ range m, X i ω|} ⊆
      {ω | ∃ j ≤ 2 * L, a / 2 ≤ |partialSum (fun i => X (p + i)) j ω|} := by
    rintro ω ⟨k, hk₁, hk₂, hk⟩
    have hk' := hshift (k - p) ω
    have hm' := hshift (m - p) ω
    rw [Nat.add_sub_of_le (by omega)] at hk' hm'
    by_contra hne
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hne
    have h₁ := hne (k - p) (by omega)
    have h₂ := hne (m - p) (by omega)
    rw [← hk'] at h₁
    rw [← hm'] at h₂
    rw [abs_lt] at h₁ h₂
    exact hk.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ (∑ i ∈ range (2 * L), Var[X (p + i); P]) / (a / 2) ^ 2 :=
        (hind.precomp (add_right_injective p)).measureReal_exists_le_abs_partialSum_le
          (fun i _ => hX _) (fun i _ => hmean _) (half_pos ha)
    _ ≤ (∑ _i ∈ range (2 * L), v) / (a / 2) ^ 2 := by gcongr; exact hv _
    _ = 8 * L * v / a ^ 2 := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring

/-- **Partial sums at nearby random indices.** Let `X i` be independent centred random variables
with bounded variances. If the random indices `N n` and the deterministic indices `m n` satisfy
`(N n - m n) / n → 0` in probability, then
`(√n)⁻¹ * (∑_{i < N n} X i - ∑_{i < m n} X i) → 0` in probability. The indices `N n` may depend on
the variables `X i`. -/
theorem iIndepFun.tendstoInMeasure_inv_sqrt_mul_sum_sub_sum (hind : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, P[X i] = 0) {v : ℝ} (hv : ∀ i, Var[X i; P] ≤ v)
    {N : ℕ → Ω → ℕ} {m : ℕ → ℕ}
    (hN : TendstoInMeasure P (fun (n : ℕ) ω => ((N n ω : ℝ) - m n) / n) atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (√n)⁻¹ * (∑ i ∈ range (N n ω), X i ω - ∑ i ∈ range (m n), X i ω)) atTop 0 := by
  have := hind.isProbabilityMeasure
  have hv₀ : 0 ≤ v := (variance_nonneg _ _).trans (hv 0)
  rw [tendstoInMeasure_iff_measureReal_norm] at hN ⊢
  intro ε hε
  rw [Metric.tendsto_atTop']
  intro η hη
  -- The window has half-width `δ n`, with `δ` so small that the oscillation is below `η / 2`.
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * δ * v / ε ^ 2 < η / 2 := by
    refine ⟨η * ε ^ 2 / (16 * (v + 1)), by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_pos hη (pow_pos hε 2)]
  obtain ⟨n₀, hn₀⟩ := (((hN δ hδ).eventually (gt_mem_nhds (half_pos hη))).and
    (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hw, hn1⟩ := hn₀ n hn.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsub : {ω | ε ≤ ‖(√n)⁻¹ * (∑ i ∈ range (N n ω), X i ω - ∑ i ∈ range (m n), X i ω) -
        (0 : Ω → ℝ) ω‖} ⊆
      {ω | δ ≤ ‖((N n ω : ℝ) - m n) / n - (0 : Ω → ℝ) ω‖} ∪
      {ω | ∃ k, m n ≤ k + ⌊δ * n⌋₊ ∧ k ≤ m n + ⌊δ * n⌋₊ ∧
        ε * √n ≤ |∑ i ∈ range k, X i ω - ∑ i ∈ range (m n), X i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_pos hs,
      inv_mul_eq_div, le_div_iff₀ hs, Set.mem_union, abs_div, Nat.abs_cast,
      le_div_iff₀ hn'] at hω ⊢
    refine or_iff_not_imp_left.2 fun h => ⟨N n ω, ?_, ?_, hω⟩
    all_goals
      rw [not_le, abs_lt] at h
      have hfl := Nat.lt_floor_add_one (δ * n)
      refine Nat.lt_succ_iff.1 ?_
      rify
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc _ ≤ _ := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ < η / 2 + η / 2 := add_lt_add hw ?_
    _ = η := add_halves η
  refine (hind.measureReal_exists_le_abs_sum_sub_sum_le hX hmean hv _ _
    (mul_pos hε hs)).trans_lt (lt_of_le_of_lt ?_ hδη)
  rw [mul_pow, Real.sq_sqrt hn'.le, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfl := Nat.floor_le (mul_nonneg hδ.le hn'.le)
  calc 8 * (⌊δ * n⌋₊ : ℝ) * v * ε ^ 2 ≤ 8 * (δ * n) * v * ε ^ 2 := by gcongr
    _ = 8 * δ * v * (ε ^ 2 * n) := by ring

/-- The central limit theorem along the deterministic indices `⌊c n⌋₊`, for centred variables. -/
private theorem tendstoInDistribution_inv_sqrt_mul_sum_range_floor [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {c : ℝ} (hc : 0 ≤ c)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (c * Var[X 0; P]).toNNReal) P')
    (hX : MemLp (X 0) 2 P) (hmean : P[X 0] = 0) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * ∑ i ∈ range ⌊c * n⌋₊, X i ω) atTop Y
      (fun _ => P) P' := by
  rcases hc.eq_or_lt with rfl | hc
  · -- For `c = 0` both sides vanish.
    have hY0 : HasLaw Y (Measure.dirac 0) P' := by simpa using hY
    have hZ : (fun _ => 0) =ᵐ[P'] Y :=
      (hY0.ae_iff (p := fun y => 0 = y) (by fun_prop)).2 (by simp)
    simpa using TendstoInDistribution.const_const.congr (fun _ => .rfl) hZ
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  -- The central limit theorem along `⌊c n⌋₊ → ∞`, for the limit variable `Y / √c`.
  have hY' : HasLaw (fun ω => Y ω / √c) (gaussianReal 0 Var[X 0; P].toNNReal) P' := by
    convert gaussianReal_div_const hY (√c) using 2
    · simp
    · ext
      have hvar := variance_nonneg (X 0) P
      simp [Real.sq_sqrt hc.le, hc.le, hvar, mul_nonneg, hc.ne']
  have hm : Tendsto (fun n : ℕ => ⌊c * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY' hX hind hident).comp_tendsto hm
  -- Rescale by `√⌊c n⌋₊ / √n → √c`.
  have hr : Tendsto (fun n : ℕ => √(⌊c * n⌋₊ : ℝ) / √(n : ℝ)) atTop (𝓝 √c) := by
    simp_rw [← Real.sqrt_div (Nat.cast_nonneg _)]
    exact ((tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop).sqrt
  refine (hclt.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun z : ℝ × ℝ => z.1 * z.2)
    (by fun_prop) (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => hr)) fun _ => aemeasurable_const).congr
    (fun n => .of_forall fun ω => ?_) (.of_forall fun ω => div_mul_cancel₀ _ hsc.ne')
  rcases Nat.eq_zero_or_pos ⌊c * n⌋₊ with h0 | h0
  · simp [h0]
  · have h0' : √(⌊c * n⌋₊ : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast h0)).ne'
    simp only [hmean, mul_zero, sub_zero]
    field_simp

/-- **The central limit theorem with a random number of summands** (Anscombe). Let `X i` be
independent identically distributed square-integrable random variables, and let `N n` be random
indices with `N n / n → c` in probability. Then `(√n)⁻¹ * (∑_{k < N n} X k - N n * E[X 0])`
converges in distribution to a centred Gaussian variable of variance `c * Var[X 0]`. The indices
`N n` need not be independent of the variables `X i`, and `c` may be `0`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_sub_of_tendstoInMeasure [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {c : ℝ} {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (c * Var[X 0; P]).toNNReal) P')
    (hX : MemLp (X 0) 2 P) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {N : ℕ → Ω → ℕ}
    (hNm : ∀ n, AEMeasurable (N n) P)
    (hN : TendstoInMeasure P (fun (n : ℕ) ω => (N n ω : ℝ) / n) atTop fun _ => c) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√n)⁻¹ * (∑ k ∈ range (N n ω), X k ω - N n ω * P[X 0])) atTop Y
      (fun _ => P) P' := by
  have hX' (i : ℕ) : MemLp (X i) 2 P := (hident i).memLp_iff.2 hX
  have hc : 0 ≤ c := by
    obtain ⟨ns, -, h⟩ := hN.exists_seq_tendsto_ae
    obtain ⟨ω, hω⟩ := h.exists
    exact ge_of_tendsto' hω fun _ => by positivity
  -- Centre the variables.
  set e : ℝ := P[X 0]
  set X' : ℕ → Ω → ℝ := fun i => (fun x => x - e) ∘ X i
  have hsum (ω : Ω) (k : ℕ) : ∑ i ∈ range k, X' i ω = ∑ i ∈ range k, X i ω - k * e := by
    simp [X']
  have hmean (i : ℕ) : P[X' i] = 0 := by
    simp only [X', Function.comp_apply]
    rw [integral_sub ((hX' i).integrable one_le_two) (integrable_const _), (hident i).integral_eq]
    simp [e]
  have hvar (i : ℕ) : Var[X' i; P] = Var[X 0; P] := by
    simp only [X', Function.comp_def]
    rw [variance_sub_const (hX' i).aestronglyMeasurable, (hident i).variance_eq]
  have hind' : iIndepFun X' P := hind.comp (fun _ x => x - e) fun _ => by fun_prop
  have hL (i : ℕ) : MemLp (X' i) 2 P := (hX' i).sub (memLp_const _)
  -- Compare the random index with `⌊c n⌋₊`.
  have hN' : TendstoInMeasure P (fun (n : ℕ) ω => ((N n ω : ℝ) - ⌊c * n⌋₊) / n) atTop 0 := by
    have hfl : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) atTop (𝓝 c) :=
      (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop
    have h := hN.sub (tendstoInMeasure_of_tendsto_ae (μ := P)
      (fun _ => aestronglyMeasurable_const) (ae_of_all P fun _ => hfl))
    simpa only [sub_div, sub_self] using! h
  have hosc := hind'.tendstoInMeasure_inv_sqrt_mul_sum_sub_sum hL hmean (fun i => (hvar i).le) hN'
  have hdet := tendstoInDistribution_inv_sqrt_mul_sum_range_floor hc
    (by rwa [hvar 0]) (hL 0) (hmean 0) hind'
    fun i => (hident i).comp (u := fun x => x - e) (by fun_prop)
  simp_rw [← hsum]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hdet ?_ fun n => ?_
  · convert hosc using 3
    simp [mul_sub]
  · exact (AEMeasurable.eval_selector_of_countable (Y := fun k ω => ∑ i ∈ range k, X' i ω) (hNm n)
      fun _ _ => Finset.aemeasurable_fun_sum _ fun i _ => (hL i).aemeasurable).const_mul _

end ProbabilityTheory
