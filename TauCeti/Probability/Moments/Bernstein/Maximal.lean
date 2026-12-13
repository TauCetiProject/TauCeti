/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.IndependentSeries.MaximalChernoff
import TauCeti.Probability.Moments.Basic

/-!
# Maximal forms of Bernstein's inequality for independent sums

Let `X 0, X 1, …` be independent real random variables and
`S k = TauCeti.Probability.partialSum X k = ∑ i < k, X i` their partial sums. The maximal Chernoff
bound `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]`, valid for `t ≥ 0` when every
`E[exp (t X i)]`, `i < n`, is at least `1`
(`ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_exp_mul_mgf`), combined with
Bernstein's bound on the moment-generating function of `S n`, gives the maximal form of
Bernstein's inequality: if the `X i`, `i < n`, have mean `0`, finite second moments and `X i ≤ b`
almost surely, and `v = ∑ i < n, E[X i ^ 2]`, then
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, the same bound as for `S n` alone.
This is the estimate on the maxima of the partial sums along geometric blocks that drives the
upper half of Kolmogorov's law of the iterated logarithm.

Apart from the independence of the whole family, these bounds constrain only the summands `X i`
with `i < n`: the others need not even be measurable.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_of_ae_le`: **the maximal
  Bernstein inequality** for the upper tail;
* `ProbabilityTheory.iIndepFun.measureReal_exists_abs_partialSum_ge_le_of_abs_le`: the two-sided
  form `P(∃ k ≤ n, ε ≤ |S k|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` when `|X i| ≤ b`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135, §2, pp. 132–133.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.8.
-/

public section

open MeasureTheory ProbabilityTheory Real
open TauCeti.Probability (partialSum partialSum_apply partialSum_neg)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace ProbabilityTheory.iIndepFun

variable {X : ℕ → Ω → ℝ}

/-- **The maximal Bernstein inequality.** Let `X` be an independent family and `n : ℕ`, and
suppose that for every `i < n` the summand `X i` has mean zero, a finite second moment and
`X i ≤ b` almost surely. Let `v = ∑ i < n, E[X i ^ 2]`. Then for `0 ≤ ε`, the probability that
some partial sum `S k = ∑ i < k, X i` with `k ≤ n` reaches `ε` obeys Bernstein's bound for `S n`:
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_exists_partialSum_ge_le_of_ae_le (h_indep : iIndepFun X μ) {n : ℕ}
    {b ε : ℝ} (hX : ∀ i < n, MemLp (X i) 2 μ) (hmean : ∀ i < n, μ[X i] = 0)
    (hb : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω} ≤
      exp (-ε ^ 2 / (2 * ((∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v := ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  -- Optimise the maximal Chernoff bound over `t`.
  refine TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp hv0 hε fun t ht htb ↦ ?_
  have hexp (i : ℕ) (hi : i < n) : Integrable (fun ω ↦ exp (t * X i ω)) μ :=
    integrable_exp_mul_of_le t b ht (hX i hi).aestronglyMeasurable.aemeasurable (hb i hi)
  calc μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω}
      ≤ exp (-t * ε) * mgf (partialSum X n) μ t :=
        h_indep.measureReal_exists_partialSum_ge_le_exp_mul_mgf (fun i hi ↦ by
          simpa [hmean i hi] using TauCeti.exp_mul_integral_le_mgf
            ((hX i hi).integrable one_le_two) (hexp i hi)) ht ε
    _ ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3))) := by
        rw [show partialSum X n = fun ω ↦ ∑ i ∈ Finset.range n, X i ω from
          funext (partialSum_apply X n)]
        gcongr
        exact h_indep.mgf_sum_le_exp_of_ae_le (fun i hi ↦ hX i (Finset.mem_range.1 hi))
          (fun i hi ↦ hmean i (Finset.mem_range.1 hi)) (fun i hi ↦ hb i (Finset.mem_range.1 hi))
          ht htb

/-- **The maximal Bernstein inequality, two-sided form.** Let `X` be an independent family and
`n : ℕ`, and suppose that for every `i < n` the summand `X i` is almost everywhere measurable with
mean zero and `|X i| ≤ b` almost surely. Let `v = ∑ i < n, E[X i ^ 2]`. Then for `0 ≤ ε`,
`P(∃ k ≤ n, ε ≤ |S k|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, where
`S k = ∑ i < k, X i`. -/
theorem measureReal_exists_abs_partialSum_ge_le_of_abs_le (h_indep : iIndepFun X μ)
    {n : ℕ} {b ε : ℝ} (hX : ∀ i < n, AEMeasurable (X i) μ) (hmean : ∀ i < n, μ[X i] = 0)
    (hb : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ |partialSum X k ω|} ≤
      2 * exp (-ε ^ 2 / (2 * ((∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i < n, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  -- The lower deviations are the upper deviations of the negated family.
  have hneg_indep : iIndepFun (-X) μ := h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hlow := hneg_indep.measureReal_exists_partialSum_ge_le_of_ae_le (n := n) (b := b)
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω) hε
  have hupper := h_indep.measureReal_exists_partialSum_ge_le_of_ae_le hL2 hmean
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω) hε
  simp only [partialSum_neg, Pi.neg_apply, neg_sq] at hlow
  calc μ.real {ω | ∃ k ≤ n, ε ≤ |partialSum X k ω|}
      ≤ μ.real ({ω | ∃ k ≤ n, ε ≤ partialSum X k ω} ∪
          {ω | ∃ k ≤ n, ε ≤ -partialSum X k ω}) := by
        refine measureReal_mono (fun ω ⟨k, hk, hεk⟩ ↦ ?_)
        rcases le_abs'.1 hεk with h | h
        · exact Or.inr ⟨k, hk, by linarith⟩
        · exact Or.inl ⟨k, hk, h⟩
    _ ≤ _ := (measureReal_union_le _ _).trans ((add_le_add hupper hlow).trans_eq (by ring))

end ProbabilityTheory.iIndepFun
