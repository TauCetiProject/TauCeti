/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Data.Real.Supremum
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.LocalLimit.Nonlattice
import TauCeti.Probability.LocalLimit.RealLattice
import TauCeti.Topology.Order.Lattice

/-!
# The largest probability of an interval in a local limit theorem

Let `S i` be random variables, `a i > 0` scales, `b i` centres and `g` a function on `ℝ`. A local
limit theorem approximates `a i P(S i ∈ [x, x + h])` by `h g((x - b i) / a i)`, uniformly in `x`. If
the `S i` take their values in cosets `c i + dℤ`, it approximates `(a i / d) P(S i = k)` by
`g((k - b i) / a i)`, uniformly over the `k` in the coset. This file deduces the limit of the
largest probability of an interval of length `h`:

* `a i sup_x P(x ≤ S i ≤ x + h) → h sup g` in the first case;
* `a i sup_x P(x ≤ S i ≤ x + h) → d (⌊h / d⌋ + 1) sup g` in the second case, if `a i → ∞` and `g` is
  continuous and bounded above. The factor `⌊h / d⌋ + 1` is the largest number of points of a coset
  of `dℤ` in an interval of length `h`. For `h = 0` the limit is that of the largest probability of
  a single value, `a i max_k P(S i = k) → d sup g`.

For sums of independent identically distributed variables in a domain of attraction,
`TauCeti.Probability.LocalLimit.UniformBound` bounds `a n P(x ≤ S n ≤ x + h)` by a constant. The
limits here are the best constants for large `n`, and they show how these depend on the span. They
hold for every norming, centering and limit density for which the local limit theorem is known. At
the scale `√n` it is known for all summands with a finite second moment, and the constants are
explicit.

## Main results

* `TauCeti.Probability.tendsto_mul_iSup_measureReal_mem_Icc_of_localLimit`: the first limit.
* `TauCeti.Probability.tendsto_mul_iSup_measureReal_intCast_mem_Icc_of_localLimit`: the second
  limit.
* `TauCeti.Probability.tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc_of_localLimit`: the second
  limit for sums of identically distributed variables.
* `ProbabilityTheory.iIndepFun.tendsto_sqrt_mul_iSup_measureReal_sum_mem_Icc`: for nonlattice
  summands of variance `σ²`, `√n sup_x P(x ≤ S n ≤ x + h) → h / √(2πσ²)`.
* `ProbabilityTheory.iIndepFun.tendsto_sqrt_mul_iSup_measureReal_intCast_sum_mem_Icc`: for integer
  summands of maximal span `d` and variance `σ²`,
  `√n sup_x P(x ≤ S n ≤ x + h) → d (⌊h / d⌋ + 1) / √(2πσ²)`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*,
  arXiv:1612.07635, (2.6) and (2.7), for the uniform bound as a consequence of the local limit
  theorems.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Transfer

variable {ι : Type*} {l : Filter ι} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
  {P' : ∀ i, Measure (Ω' i)} {a b : ι → ℝ} {g : ℝ → ℝ}

/-- **The largest probability of an interval in a local limit theorem.** Suppose that `a i > 0`
eventually and that `a i P(S i ∈ [x, x + h]) - h g((x - b i) / a i) → 0` uniformly in the real `x`.
Then `a i sup_x P(S i ∈ [x, x + h]) → h sup g`. The variables may live on different probability
spaces. Nothing is assumed on `g` or on the sign of `h`. For `h < 0` the intervals are empty and
both sides are `0`. For `h > 0` and probability measures the hypothesis implies that `g` is bounded
above, unless the filter is trivial. -/
theorem tendsto_mul_iSup_measureReal_mem_Icc_of_localLimit (S : ∀ i, Ω' i → ℝ)
    (ha : ∀ᶠ i in l, 0 < a i) (h : ℝ)
    (hloc : ∀ ε > 0, ∀ᶠ i in l, ∀ x,
      |a i * (P' i).real {ω | S i ω ∈ Icc x (x + h)} - h * g ((x - b i) / a i)| ≤ ε) :
    Tendsto (fun i ↦ a i * ⨆ x, (P' i).real {ω | S i ω ∈ Icc x (x + h)}) l (𝓝 (h * ⨆ y, g y)) := by
  have key : Tendsto (fun i ↦ a i * ⨆ x, (P' i).real {ω | S i ω ∈ Icc x (x + h)}) l
      (𝓝 (⨆ y, h * g y)) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
    filter_upwards [hloc ε hε, ha] with i hi hai
    have hsurj : Function.Surjective fun x ↦ (x - b i) / a i := fun y ↦
      ⟨a i * y + b i, by field_simp; ring⟩
    rw [Metric.mem_closedBall, Real.dist_eq, Real.mul_iSup_of_nonneg hai.le,
      ← hsurj.iSup_comp fun y ↦ h * g y]
    exact Real.abs_iSup_sub_iSup_le_of_abs_le hε.le hi
  rcases le_or_gt 0 h with hh | hh
  · rwa [Real.mul_iSup_of_nonneg hh]
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- For `h < 0` the intervals are empty, which forces `g = 0`.
  have hg (y : ℝ) : g y = 0 := by
    have hy : |h * g y| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨i, hi, hai⟩ := ((hloc ε hε).and ha).exists
      have := hi (a i * y + b i)
      rw [add_sub_cancel_right, mul_div_cancel_left₀ y hai.ne'] at this
      simpa [Icc_eq_empty, hh] using this
    exact (mul_eq_zero.1 (abs_nonpos_iff.1 hy)).resolve_left hh.ne
  simpa [hg] using key

variable {c : ι → ℤ} {d : ℕ}

/-- For a variable `S` with values in `c + dℤ`, the probability of `[x, x + h]` is at most the sum
of those of `⌊h / d⌋ + 1` consecutive points of `c + dℤ`. -/
private theorem exists_measureReal_intCast_mem_Icc_le_sum [IsFiniteMeasure P] {S : Ω → ℤ}
    (hd : d ≠ 0) {c : ℤ} (hc : ∀ᵐ ω ∂P, (d : ℤ) ∣ S ω - c) (x h : ℝ) :
    ∃ k : ℤ, (d : ℤ) ∣ k - c ∧ P.real {ω | (S ω : ℝ) ∈ Icc x (x + h)} ≤
      ∑ j ∈ Finset.range (⌊h / d⌋₊ + 1), P.real {ω | S ω = k + d * j} := by
  have hd' : (0 : ℝ) < d := by positivity
  -- The first point of `c + dℤ` to the right of `x`.
  obtain ⟨m, hm₁, hm₂⟩ := (existsUnique_add_zsmul_mem_Ico hd' (c : ℝ) x).exists
  rw [zsmul_eq_mul] at hm₁ hm₂
  refine ⟨c + d * m, by simp, le_trans ?_ (measureReal_biUnion_finset_le _ _)⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hc.mono fun ω ⟨n, hn⟩ hω ↦ ?_))
  have hS : S ω = c + d * n := by linear_combination hn
  have hSx : (c + d * n : ℝ) ∈ Icc x (x + h) := by simpa [hS] using hω
  have hmn : m < n + 1 := by
    have : (m : ℝ) < n + 1 := lt_of_mul_lt_mul_right (by linarith [hSx.1]) hd'.le
    exact_mod_cast this
  obtain ⟨j, rfl⟩ := Int.exists_add_of_le (Int.lt_add_one_iff.1 hmn)
  refine mem_iUnion₂.2 ⟨j, Finset.mem_range_succ_iff.2 (Nat.le_floor ?_), ?_⟩
  · rw [le_div_iff₀ hd']
    push_cast at hSx
    linarith [hSx.2]
  · rw [mem_ofPred_eq, hS, mul_add, add_assoc]

/-- For an integer variable `S`, the interval `[k, k + h]` has at least the probability of the
`⌊h / d⌋ + 1` points `k, k + d, …` that it contains. -/
private theorem sum_le_measureReal_intCast_mem_Icc [IsFiniteMeasure P] {S : Ω → ℤ}
    (hS : AEMeasurable S P) (hd : d ≠ 0) (k : ℤ) {h : ℝ} (hh : 0 ≤ h) :
    ∑ j ∈ Finset.range (⌊h / d⌋₊ + 1), P.real {ω | S ω = k + d * j} ≤
      P.real {ω | (S ω : ℝ) ∈ Icc (k : ℝ) (k + h)} := by
  have hd' : (0 : ℝ) < d := by positivity
  rw [← measureReal_biUnion_finset₀]
  · refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_iUnion, Finset.mem_range_succ_iff, mem_ofPred_eq] at hω
    obtain ⟨j, hj, hω⟩ := hω
    have hj' := (le_div_iff₀ hd').1 ((Nat.le_floor_iff (by positivity)).1 hj)
    have : (0 : ℝ) ≤ d * j := by positivity
    simp only [mem_ofPred_eq, hω, mem_Icc]
    push_cast
    constructor <;> linarith
  · refine fun i _ j _ hij ↦ Disjoint.aedisjoint (disjoint_left.2 fun ω hi hj ↦ hij ?_)
    simp only [mem_ofPred_eq] at hi hj
    simpa [hd] using hi.symm.trans hj
  · exact fun j _ ↦ hS.nullMeasurableSet_preimage (measurableSet_singleton (k + d * j))

/-- **The largest probability of an interval in a lattice local limit theorem.** Let `S i` be
integer random variables, possibly on different probability spaces, with values in `c i + dℤ` almost
surely, `d ≠ 0`, let `a i → ∞`, and let `g` be continuous and bounded above. Suppose that
`(a i / d) P(S i = k) - g((k - b i) / a i) → 0` uniformly over the `k` in `c i + dℤ`. Then, for
`h ≥ 0`, `a i sup_x P(S i ∈ [x, x + h]) → d (⌊h / d⌋ + 1) sup g`, where `x` ranges over the real
numbers. -/
theorem tendsto_mul_iSup_measureReal_intCast_mem_Icc_of_localLimit
    [∀ i, IsFiniteMeasure (P' i)] (S : ∀ i, Ω' i → ℤ)
    (hS : ∀ᶠ i in l, AEMeasurable (S i) (P' i)) (hd : d ≠ 0)
    (hc : ∀ᶠ i in l, ∀ᵐ ω ∂P' i, (d : ℤ) ∣ S i ω - c i) (ha : Tendsto a l atTop)
    (hg : Continuous g) (hbdd : BddAbove (range g)) {h : ℝ} (hh : 0 ≤ h)
    (hloc : ∀ ε > 0, ∀ᶠ i in l, ∀ k : ℤ, (d : ℤ) ∣ k - c i →
      |a i / d * (P' i).real {ω | S i ω = k} - g ((k - b i) / a i)| ≤ ε) :
    Tendsto (fun i ↦ a i * ⨆ x : ℝ, (P' i).real {ω | (S i ω : ℝ) ∈ Icc x (x + h)}) l
      (𝓝 (d * (⌊h / d⌋₊ + 1) * ⨆ y, g y)) := by
  have hd' : (0 : ℝ) < d := by positivity
  set N := ⌊h / d⌋₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  suffices Tendsto (fun i ↦ ⨆ x : ℝ, a i / d * (P' i).real {ω | (S i ω : ℝ) ∈ Icc x (x + h)}) l
      (𝓝 (N * ⨆ y, g y)) by
    refine ((this.const_mul (d : ℝ)).congr' ?_).trans_eq (by rw [hN]; push_cast; ring_nf)
    filter_upwards [ha.eventually_ge_atTop 0] with i hi
    rw [← Real.mul_iSup_of_nonneg (by positivity), ← mul_assoc, mul_div_cancel₀ _ hd'.ne']
  refine tendsto_ciSup_of_eventually_forall_lt_of_eventually_exists_lt (fun y' hy' ↦ ?_)
    fun y hy ↦ ?_
  · -- An interval of length `h` meets the lattice in at most `N` points.
    obtain ⟨y, hy, hyy'⟩ := exists_between hy'
    filter_upwards [hloc (y / N - ⨆ y, g y) (sub_pos.2 ((lt_div_iff₀' hN0).2 hy)), hc,
      ha.eventually_ge_atTop 0] with i hi hci hai x
    obtain ⟨k, hk, hle⟩ := exists_measureReal_intCast_mem_Icc_le_sum hd hci x h
    calc _ ≤ a i / d * ∑ j ∈ Finset.range N, (P' i).real {ω | S i ω = k + d * j} := by gcongr
      _ ≤ ∑ _j ∈ Finset.range N, y / N := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h₁ := hi (k + d * j) (by simpa [add_sub_right_comm] using hk)
          linarith [(abs_le.1 h₁).2, le_ciSup hbdd (((k + d * j : ℤ) - b i) / a i)]
      _ = y := by simp [mul_div_cancel₀ _ hN0.ne']
      _ < y' := hyy'
  · -- `N` consecutive lattice points near a point where `g` is almost largest.
    obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup ((div_lt_iff₀' hN0).2 hy)
    obtain ⟨w, hyw, hwz⟩ := exists_between hz
    obtain ⟨m, hm⟩ :=
      ha.exists_int_forall_tendsto_add_mul_add_sub_div b (fun i ↦ (c i : ℝ)) hd'.ne' z
    have hlim (j : ℕ) : Tendsto (fun i ↦ g (((c i + d * m i + d * j : ℤ) - b i) / a i)) l
        (𝓝 (g z)) := by
      simpa [Function.comp_def] using (hg.tendsto z).comp (hm (d * j))
    filter_upwards [hloc (w - y / N) (sub_pos.2 hyw), hS, ha.eventually_ge_atTop 0,
      (Finset.range N).eventually_all.2 fun j _ ↦ (hlim j).eventually_const_lt hwz]
      with i hi hSi hai hw
    refine ⟨(c i + d * m i : ℤ), ?_⟩
    calc y = ∑ _j ∈ Finset.range N, y / N := by simp [mul_div_cancel₀ _ hN0.ne']
      _ < ∑ j ∈ Finset.range N, a i / d * (P' i).real {ω | S i ω = c i + d * m i + d * j} := by
          refine Finset.sum_lt_sum_of_nonempty (by simp [hN]) fun j hj ↦ ?_
          linarith [(abs_le.1 (hi (c i + d * m i + d * j) ⟨m i + j, by ring⟩)).1, hw j hj]
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          gcongr
          exact sum_le_measureReal_intCast_mem_Icc hSi hd _ hh

end Transfer

section Sums

variable {c : ℤ} {d : ℕ} {h : ℝ}

/-- **The largest probability of an interval for lattice sums.** Let `X 0, X 1, …` be identically
distributed integer random variables whose law is carried by `c + dℤ`, `d ≠ 0`, with sums
`S n = X 0 + ⋯ + X (n - 1)`. Let `a n → ∞`, let `g` be continuous and bounded above, and suppose
that `(a n / d) P(S n = k) - g((k - b n) / a n) → 0` uniformly over the `k` in `n c + dℤ`. Then, for
`h ≥ 0`, `a n sup_x P(S n ∈ [x, x + h]) → d (⌊h / d⌋ + 1) sup g`. -/
theorem tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc_of_localLimit [IsFiniteMeasure P]
    {X : ℕ → Ω → ℤ} (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hd : d ≠ 0)
    (hc : ∀ᵐ k ∂P.map (X 0), (d : ℤ) ∣ k - c) {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {g : ℝ → ℝ} (hg : Continuous g) (hbdd : BddAbove (range g)) (hh : 0 ≤ h)
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} - g ((k - b n) / a n)| ≤ ε) :
    Tendsto (fun n ↦ a n * ⨆ x : ℝ,
        P.real {ω | ((∑ i ∈ Finset.range n, X i ω : ℤ) : ℝ) ∈ Icc x (x + h)}) atTop
      (𝓝 (d * (⌊h / d⌋₊ + 1) * ⨆ y, g y)) := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  exact tendsto_mul_iSup_measureReal_intCast_mem_Icc_of_localLimit (P' := fun _ ↦ P)
    (fun n ω ↦ ∑ i ∈ Finset.range n, X i ω) (.of_forall fun n ↦ by fun_prop) hd
    (.of_forall (ae_dvd_sum_range_sub_of_identDistrib hident hc)) ha hg hbdd hh hloc

/-- **The largest probability of an interval at the scale `√n`, for integer summands.** Let
`X 0, X 1, …` be independent identically distributed integer random variables whose law has maximal
span `d`, with sums `S n` and variance `σ²`. Then, for `h ≥ 0`,
`√n sup_x P(S n ∈ [x, x + h]) → d (⌊h / d⌋ + 1) / √(2πσ²)`. No moment is assumed: if `X 0` is not
square integrable, then `σ² = 0` by convention and the limit is `0`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_sqrt_mul_iSup_measureReal_intCast_sum_mem_Icc
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ⨆ x : ℝ,
        P.real {ω | ((∑ i ∈ Finset.range n, X i ω : ℤ) : ℝ) ∈ Icc x (x + h)}) atTop
      (𝓝 (d * (⌊h / d⌋₊ + 1) / √(2 * Real.pi * Var[fun ω ↦ (X 0 ω : ℝ); P]))) := by
  have := hindep.isProbabilityMeasure
  have hlim := tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc_of_localLimit hident hspan.pos.ne'
    hspan.ae_dvd_sub (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (a := fun n : ℕ ↦ √(n : ℝ)) (b := fun n ↦ n * P[fun ω ↦ (X 0 ω : ℝ)])
    (g := gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal)
    (contDiff_gaussianPDFReal 0 _ (n := 0)).continuous
    ⟨_, forall_mem_range.2 (gaussianPDFReal_le 0 _)⟩ hh fun ε hε ↦ ?_
  · rwa [iSup_gaussianPDFReal, Real.coe_toNNReal _ (variance_nonneg _ _), ← div_eq_mul_inv] at hlim
  · filter_upwards [localLimit_lattice_of_hasMaximalSpan X hindep hident hspan ε hε]
      with n hn k ⟨j, hj⟩
    obtain rfl : k = n * c + d * j := by linear_combination hj
    simpa using hn j

/-- **The largest probability of an interval at the scale `√n`, for nonlattice summands.** Let
`X 0, X 1, …` be independent identically distributed real random variables whose law is carried by
no coset `x₀ + rℤ`, `r > 0`, with sums `S n` and variance `σ²`. Then, for `h ≥ 0`,
`√n sup_x P(S n ∈ [x, x + h]) → h / √(2πσ²)`. No moment is assumed: if `X 0` is not square
integrable, then `σ² = 0` by convention and the limit is `0`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_sqrt_mul_iSup_measureReal_sum_mem_Icc
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ⨆ x,
        P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)}) atTop
      (𝓝 (h / √(2 * Real.pi * Var[X 0; P]))) := by
  have ha : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hlim := tendsto_mul_iSup_measureReal_mem_Icc_of_localLimit (P' := fun _ ↦ P)
    (fun n ω ↦ ∑ i ∈ Finset.range n, X i ω) ha h fun ε hε ↦
      (localLimit_nonlattice X hindep hident hlattice h ε hε).mono fun n hn x ↦ hn x h ⟨hh, le_rfl⟩
  rwa [iSup_gaussianPDFReal, Real.coe_toNNReal _ (variance_nonneg _ _), ← div_eq_mul_inv] at hlim

end Sums

end TauCeti.Probability
