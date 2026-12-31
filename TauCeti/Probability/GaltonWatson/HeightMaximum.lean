/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Regeneration
public import TauCeti.Probability.GaltonWatson.Tree
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Subadditive
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Order.SuccPred.IntermediateValue
import TauCeti.Probability.GaltonWatson.Forest
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.Process
import TauCeti.Probability.GaltonWatson.Survival.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.IndependentSeries.LevyOttaviani
import TauCeti.Probability.ProductMeasure

/-!
# The maximum of the height process of a critical forest

Let `x 0, x 1, …` be independent offspring numbers of law `ν`, the numbers of children of the
vertices of a forest of independent Bienaymé–Galton–Watson (BGW) trees in depth-first order, and
let `H k = TauCeti.forestHeight x k` be the height of the vertex `k`. For `ν` of mean `1` and finite
variance `σ² > 0`, the maximum of the height process over `m` steps is at most of order `√m`, with
an exponential tail that is uniform in `m`:
`P(max_{k ≤ m} H k ≥ h) ≤ exp (1 - c h / √m)`.

The proof rests on an inequality for every offspring law: to reach the height `a + b` within `m`
steps, the height process must first reach `a`, where its value is exactly `a` because it rises by
at most one per step, and then rise by `b` within `m` further steps. By regeneration at that time,
`P(max_{k ≤ m} H k ≥ a + b) ≤ P(max_{k ≤ m} H k ≥ a) P(max_{k ≤ m} H k ≥ b)`.
It remains to find `K` such that `H` reaches `K √m` within `m` steps with probability at most
`1 / e`. Within `m` steps the walk stays above `-r` with high probability, for `r` a large multiple
of `√m`, and then at most `r` trees are explored. Each of them reaches generation `h` with
probability `O(1 / h)` by Kolmogorov's estimate.

By regeneration at a fixed time, the same tail bounds the rises of the height process after any
time, so these are uniformly small on short intervals. This is one half of the tightness of the
rescaled height process; its descents are not treated here.

The statements hold for every measure `ν` on `ℕ`: unless `ν` is a probability measure, the product
measure is `0` and there is nothing to prove.

## Main results

* `MeasureTheory.Measure.infinitePi_exists_add_le_forestHeight_le`: the submultiplicative
  inequality, for every offspring law.
* `MeasureTheory.Measure.infinitePi_exists_le_forestHeight_le`: for every offspring law, a bound for
  the probability that the height process reaches `h` within `m` steps, by the probabilities that
  one of the first `r` trees reaches generation `h` and that the walk reaches `(-∞, -r]` within `m`
  steps.
* `MeasureTheory.Measure.exists_infinitePi_real_exists_le_forestHeight_le`: the exponential tail of
  the maximum over `m` steps.
* `MeasureTheory.Measure.exists_infinitePi_real_exists_add_le_forestHeight_add_le`: the exponential
  tail of the largest rise within `m` steps, over the starting times below `N m`.
* `MeasureTheory.Measure.exists_infinitePi_real_exists_add_mul_sqrt_le_forestHeight_add_le`: for
  small `η`, the height rises by `ε √n` within `η n` steps after some time at most `A n` with small
  probability, uniformly in `n ≥ 1`.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), proof of Theorem 2.3.1, where the rises of discrete height
  processes are controlled by regeneration (Lemmas 2.3.3–2.3.5) and by the extinction times of
  `⌊η √n⌋` trees. The submultiplicative inequality replaces the count of successive rises there.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped Topology

namespace MeasureTheory.Measure

/-! ### Submultiplicativity -/

/-- **The maximum of the height process is submultiplicative.** For independent offspring numbers of
any law, the probability that the height process reaches `a + b` within `m` steps is at most the
product of the probabilities that it reaches `a` and `b` within `m` steps. -/
theorem infinitePi_exists_add_le_forestHeight_le (ν : Measure ℕ) (m a b : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k ≤ m, a + b ≤ forestHeight x k} ≤
      infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k ≤ m, a ≤ forestHeight x k} *
        infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k ≤ m, b ≤ forestHeight x k} := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  -- `τ` is the first time at which the height is `a`.
  set τ : (ℕ → ℕ) → WithTop ℕ := fun x ↦ Function.hittingAfter (forestHeight x) {a} 0
  have hτ : IsStoppingTime forestWalkFiltration τ :=
    adapted_forestHeight.isStoppingTime_hittingAfter (measurableSet_singleton a)
  have hτa : {x | τ x ≤ WithTop.some m} ⊆ {x | ∃ k ≤ m, a ≤ forestHeight x k} := fun x hx ↦ by
    obtain ⟨k, hk, hka⟩ := Function.hittingAfter_le_iff.1 hx
    exact ⟨k, hk.2, (Set.mem_singleton_iff.1 hka).ge⟩
  have hfin : {x | τ x ≤ WithTop.some m} ∩ {x | τ x ≠ ⊤} = {x | τ x ≤ WithTop.some m} :=
    Set.inter_eq_left.2 fun x hx ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hx
  -- On `τ ≤ m`, the height restarted at `τ` has the law of the height process.
  have hB : MeasurableSet {H : ℕ → ℕ | ∃ k ≤ m, b ≤ H k} := by measurability
  have hlaw := hτ.hasLaw_restrict_restartedForestHeight (ν := ν) (hτ.measurableSet_le' m)
  rw [hfin] at hlaw
  have hprod := hlaw.measure_eq hB
  rw [smul_apply, smul_eq_mul, map_apply measurable_forestHeight hB,
    restrict_apply' (hτ.measurableSpace_le _ (hτ.measurableSet_le' m))] at hprod
  refine (measure_mono ?_).trans (hprod.trans_le (mul_le_mul_left (measure_mono hτa) _))
  rintro x ⟨k, hkm, hk⟩
  -- The height rises by at most one per step, so it is `a` at some time `j ≤ k`.
  obtain ⟨j, ⟨-, hjk⟩, hj⟩ := Nat.exists_mem_Icc_eq_of_le_succ (y := a) (Nat.zero_le k)
    (fun i _ _ ↦ forestHeight_succ_le x i) (by simp) ((Nat.le_add_right a b).trans hk)
  have hτj : τ x ≤ WithTop.some j := Function.hittingAfter_le_of_mem (Nat.zero_le j) hj
  have hne : τ x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτj
  have hτk : (τ x).untopA ≤ k := (WithTop.untopA_le hτj).trans hjk
  have hna : forestHeight x (τ x).untopA = a := Function.hittingAfter_mem_of_ne_top hne
  refine ⟨⟨k - (τ x).untopA, by omega, ?_⟩, hτj.trans (WithTop.coe_le_coe.2 (hjk.trans hkm))⟩
  have h := forestHeight_add_le_add_restartedForestHeight x (τ x).untopA
    (Nat.zero_le (k - (τ x).untopA))
  rw [Nat.add_sub_cancel' hτk, add_zero, hna] at h
  omega

/-! ### The maximum before the exploration of a given number of trees -/

/-- The height process reaches `h` before its walk equals `-r`, that is, within the first `r` trees,
with probability at most `r` times the probability that one tree reaches generation `h`. -/
theorem infinitePi_exists_lt_hittingAfter_le_forestHeight_le (ν : Measure ℕ) (r h : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k : ℕ,
        k < Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 ∧ h ≤ forestHeight x k} ≤
      r * bgwLaw ν {T | T.generationSize h ≠ 0} := by
  have hi (i : Fin r) : bgwForestLaw ν r {F | (F i).generationSize h ≠ 0} ≤
      bgwLaw ν {T | T.generationSize h ≠ 0} := by
    by_cases hν : IsProbabilityMeasure ν
    · rw [bgwForestLaw_def]
      exact ((measurePreserving_eval (fun _ : Fin r ↦ bgwLaw ν) i).measure_preimage
        (LocallyFiniteTree.measurable_generationSize h
          (measurableSet_singleton 0)).compl.nullMeasurableSet).le
    · simp [bgwForestLaw_of_not_isProbabilityMeasure ν hν i.pos.ne']
  rw [← bgwForestLaw_exists_generationSize_ne_zero_eq_hittingAfter_forestHeight, Set.ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans ?_)
  simp

/-- **The maximum of the height process and the extinction of a forest.** For every `r`, the height
process reaches `h` within `m` steps with probability at most `r` times the probability that one
tree reaches generation `h`, plus the probability that the walk reaches `(-∞, -r]` within `m` steps,
that is, that the first `r` trees have at most `m` vertices. -/
theorem infinitePi_exists_le_forestHeight_le (ν : Measure ℕ) (m r h : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k ≤ m, h ≤ forestHeight x k} ≤
      r * bgwLaw ν {T | T.generationSize h ≠ 0} +
        infinitePi (fun _ : ℕ ↦ ν) {x | ∃ j ≤ m, forestWalk x j ≤ -r} := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add_left (infinitePi_exists_lt_hittingAfter_le_forestHeight_le ν r h) _))
  rintro x ⟨k, hkm, hk⟩
  by_cases hkτ : (k : WithTop ℕ) < Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0
  · exact Or.inl ⟨k, hkτ, hk⟩
  · rw [not_lt, Nat.cast_withTop, Function.hittingAfter_le_iff] at hkτ
    obtain ⟨j, hj, hjr⟩ := hkτ
    exact Or.inr ⟨j, hj.2.trans hkm, hjr.le⟩

variable {ν : Measure ℕ}

/-! ### The scale of the maximum -/

section Scale

variable [IsProbabilityMeasure ν]

/-- Chebyshev's inequality for the walk of a forest with critical offspring numbers of variance
`σ² > 0`: the absolute value of a sum of at most `m` steps exceeds `a > 0` with probability at most
`m σ² / a²`. -/
private theorem infinitePi_real_lt_abs_sum_le (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {m : ℕ} {s : Finset ℕ} (hs : s.card ≤ m) {a : ℝ}
    (ha : 0 < a) :
    (infinitePi fun _ : ℕ ↦ ν).real {x | a < |∑ i ∈ s, ((x i : ℝ) - 1)|} ≤
      m * Var[fun k : ℕ ↦ (k : ℝ); ν] / a ^ 2 := by
  have hν := memLp_two_of_variance_ne_zero (by fun_prop) hvar.ne'
  have hmean : ∫ k, (k : ℝ) ∂ν = 1 := by
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one]
  -- The sum of the offspring numbers has the law of the offspring of `#s` individuals.
  have hlaw := ν.hasLaw_finset_sum_infinitePi_convolutionPower s
  rw [← gwKernel_apply] at hlaw
  have h := ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg a))
    (meas_ge_le_variance_div_sq (memLp_gwKernel_apply hν s.card) ha)
  rw [integral_gwKernel_apply, hmean, mul_one, variance_gwKernel_apply hν] at h
  have hevent := hlaw.measureReal_eq (p := fun k : ℕ ↦ a ≤ |(k : ℝ) - s.card|) .of_discrete
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun x hx ↦ ?_)).trans
    (hevent.trans_le (h.trans (by gcongr)))
  simpa using hx.le

/-- For critical offspring numbers of variance `σ² > 0`, the walk reaches `(-∞, -r]` within `m`
steps with probability at most `18 m σ² / r²`. -/
private theorem infinitePi_real_exists_forestWalk_le_neg_mul_sq_le (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (m r : ℕ) :
    (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ j ≤ m, forestWalk x j ≤ -r} * r ^ 2 ≤
      18 * m * Var[fun k : ℕ ↦ (k : ℝ); ν] := by
  set P := infinitePi fun _ : ℕ ↦ ν
  set σ2 := Var[fun k : ℕ ↦ (k : ℝ); ν]
  set X : ℕ → (ℕ → ℕ) → ℝ := fun i x ↦ (x i : ℝ) - 1
  rcases le_or_gt ((r : ℝ) ^ 2) (18 * m * σ2) with hlarge | hsmall
  · exact (mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one).trans hlarge
  -- The Lévy–Ottaviani inequality with `a = r / 3`, for which `P(|S m - S k| ≤ a) ≥ 1 / 2`.
  have hr' : (0 : ℝ) < r := by
    refine lt_of_le_of_ne r.cast_nonneg fun h0 ↦ hsmall.not_ge ?_
    rw [← h0, zero_pow two_ne_zero]
    positivity
  have hcheb (s : Finset ℕ) (hs : s.card ≤ m) :
      P.real {x | (r : ℝ) / 3 < |∑ i ∈ s, X i x|} ≤ m * σ2 / (r / 3 : ℝ) ^ 2 :=
    infinitePi_real_lt_abs_sum_le hcrit hvar hs (by positivity)
  have hbound : m * σ2 / (r / 3 : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hind : iIndepFun X P :=
    (ν.isIndependentIdenticallyDistributed_eval_infinitePi.comp
      (f := fun k : ℕ ↦ (k : ℝ) - 1) (by fun_prop)).iIndepFun
  have hLO := hind.mul_measureReal_exists_two_mul_lt_abs_partialSum_le (n := m) (a := r / 3)
    (c := 1 / 2) (fun i _ ↦ by fun_prop) fun k hk ↦ by
      have hc : {x | |partialSum X m x - partialSum X k x| ≤ r / 3} =
          {x | r / 3 < |∑ i ∈ Finset.Ico k m, X i x|}ᶜ := by
        ext x
        simp [partialSum_sub_partialSum X (Finset.mem_Icc.1 hk).2]
      rw [hc, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (by fun_prop))]
      linarith [hcheb (Finset.Ico k m) (by simp)]
  have hS (j : ℕ) (x : ℕ → ℕ) : partialSum X j x = forestWalk x j := by
    simp [partialSum_apply, forestWalk_eq_sum, X]
  have hsub : {x : ℕ → ℕ | ∃ j ≤ m, forestWalk x j ≤ -r} ⊆
      {x | ∃ k ∈ Finset.Icc 1 m, 2 * (r / 3 : ℝ) < |partialSum X k x|} := by
    rintro x ⟨j, hjm, hj⟩
    have hj' : (forestWalk x j : ℝ) ≤ -r := by exact_mod_cast hj
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [forestWalk_zero, Int.cast_zero] at hj'
      linarith
    refine ⟨j, Finset.mem_Icc.2 ⟨by omega, hjm⟩, ?_⟩
    rw [hS, abs_of_nonpos (by linarith)]
    linarith
  have hm := hcheb (Finset.range m) (by simp)
  simp only [← partialSum_apply] at hm
  have h := (measureReal_mono (μ := P) hsub).trans (by linarith :
    _ ≤ 2 * (m * σ2 / (r / 3 : ℝ) ^ 2))
  calc _ ≤ 2 * (m * σ2 / (r / 3 : ℝ) ^ 2) * r ^ 2 := by gcongr
    _ = 18 * m * σ2 := by field_simp; ring

/-- For critical offspring numbers of variance `σ² > 0`, a tree reaches generation `h` with
probability at most `C / h`, for `h ≥ 1`, by Kolmogorov's estimate. The bound is stated after
multiplication by `h`, and is trivial for `h = 0`. -/
private theorem exists_mul_bgwLaw_real_generationSize_ne_zero_le (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    ∃ C > (0 : ℝ), ∀ h : ℕ, h * (bgwLaw ν).real {T | T.generationSize h ≠ 0} ≤ C := by
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν := memLp_two_of_variance_ne_zero (by fun_prop) hvar.ne'
  have heVar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] ≠ 0 := by
    rw [← hL2.ofReal_variance_eq]
    exact (ENNReal.ofReal_pos.2 hvar).ne'
  obtain ⟨C, hC⟩ := ((ENNReal.tendsto_toReal (ENNReal.div_ne_top ENNReal.ofNat_ne_top heVar)).comp
    (tendsto_natCast_mul_one_sub_iterate_pgf_zero hcrit)).bddAbove_range
  refine ⟨|C| + 1, by positivity, fun h ↦ ?_⟩
  have hCh := hC (Set.mem_range_self h)
  rw [Function.comp_apply, ← bgwLaw_setOf_generationSize_ne_zero, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ← measureReal_def] at hCh
  linarith [le_abs_self C]

/-- The scale of the maximum is `√m`: for critical offspring numbers of variance `σ² > 0` there is
`K` such that for `m ≥ 1` and `h ≥ K √m` the height process reaches `h` within `m` steps with
probability at most `1 / e`. -/
private theorem exists_infinitePi_real_exists_le_forestHeight_le_exp_neg_one
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    ∃ K > (0 : ℝ), ∀ m h : ℕ, 0 < m → K * √m ≤ h →
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ k ≤ m, h ≤ forestHeight x k} ≤ Real.exp (-1) := by
  set σ2 := Var[fun k : ℕ ↦ (k : ℝ); ν]
  obtain ⟨C, hC0, hC⟩ := exists_mul_bgwLaw_real_generationSize_ne_zero_le hcrit hvar
  -- Explore `r = ⌈A √m⌉` trees, where `A² = 108 σ²`.
  set A := √(108 * σ2)
  have : 0 < A := Real.sqrt_pos.2 (by positivity)
  refine ⟨6 * (A + 1) * C, by positivity, fun m h hm hh ↦ ?_⟩
  have hsqrt : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  set r := ⌈A * √m⌉₊
  have : 0 < r := Nat.ceil_pos.2 (by positivity)
  have hr : (r : ℝ) ≤ (A + 1) * √m := by
    linarith [Nat.ceil_lt_add_one (a := A * √m) (by positivity)]
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh
  have hwalk : (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ j ≤ m, forestWalk x j ≤ -r} ≤ 1 / 6 := by
    have h := infinitePi_real_exists_forestWalk_le_neg_mul_sq_le hcrit hvar m r
    have hr2 : 108 * m * σ2 ≤ (r : ℝ) ^ 2 := by
      calc 108 * m * σ2 = (A * √m) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
        _ ≤ (r : ℝ) ^ 2 := by gcongr; exact Nat.le_ceil _
    refine le_of_mul_le_mul_right (h.trans ?_) (by positivity : (0 : ℝ) < r ^ 2)
    linarith
  have hheight : r * (bgwLaw ν).real {T | T.generationSize h ≠ 0} ≤ 1 / 6 := by
    refine le_of_mul_le_mul_left ?_ hh0
    calc h * (r * (bgwLaw ν).real {T | T.generationSize h ≠ 0})
        = r * (h * (bgwLaw ν).real {T | T.generationSize h ≠ 0}) := by ring
      _ ≤ (A + 1) * √m * C := by gcongr; exact hC h
      _ ≤ h * (1 / 6) := by linarith
  have hmax := ENNReal.toReal_mono (by finiteness) (infinitePi_exists_le_forestHeight_le ν m r h)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hmax
  calc _ ≤ 1 / 6 + 1 / 6 := hmax.trans (add_le_add hheight hwalk)
    _ ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_three]

end Scale

/-! ### Exponential tails -/

/-- **The maximum of the height process of a critical forest has an exponential tail.** For
independent offspring numbers of mean `1` and finite variance `σ² > 0`, the probability that the
height process reaches `h` within `m` steps is at most `exp (1 - c h / √m)`, where `c > 0` depends
only on the offspring law. For `m = 0`, where `h / √0 = 0` by convention, the bound is trivial. -/
theorem exists_infinitePi_real_exists_le_forestHeight_le
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    ∃ c > (0 : ℝ), ∀ m h : ℕ,
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ k ≤ m, h ≤ forestHeight x k} ≤
        Real.exp (1 - c * (h / √m)) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · exact ⟨1, one_pos, fun m h ↦ by
      simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0), Real.exp_nonneg]⟩
  obtain ⟨K, hK, hbase⟩ := exists_infinitePi_real_exists_le_forestHeight_le_exp_neg_one hcrit hvar
  refine ⟨(K + 1)⁻¹, by positivity, fun m h ↦ ?_⟩
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using measureReal_le_one.trans (Real.one_le_exp zero_le_one)
  have hsqrt : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  set a := ⌈K * √m⌉₊
  have : 0 < a := Nat.ceil_pos.2 (by positivity)
  have ha : (a : ℝ) ≤ (K + 1) * √m := by
    linarith [Nat.ceil_lt_add_one (a := K * √m) (by positivity)]
  -- To reach `h`, the height process must rise `h / a` times by `a`.
  have hsub : Submultiplicative fun b : ℕ ↦
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ k ≤ m, b ≤ forestHeight x k} := fun b b' ↦ by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (by finiteness) (infinitePi_exists_add_le_forestHeight_le ν m b b')
  have hpow := hsub.apply_mul_add_le (h / a) a (h % a) measureReal_nonneg
  rw [Nat.div_add_mod'] at hpow
  refine hpow.trans ((mul_le_of_le_one_right (by positivity) measureReal_le_one).trans
    ((pow_le_pow_left₀ measureReal_nonneg (hbase m a hm (Nat.le_ceil _)) _).trans ?_))
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have hlt : (h : ℝ) / a < (h / a : ℕ) + 1 := by
    simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((h : ℝ) / a)
  have hle : (K + 1)⁻¹ * (h / √m) ≤ h / a := by
    rw [← div_eq_inv_mul, div_div, mul_comm (√m : ℝ)]
    gcongr
  linarith

/-- **Rises of the height process of a critical forest.** For independent offspring numbers of mean
`1` and finite variance `σ² > 0`, the probability that the height process rises by at least `h`
within `m` steps after some time `i < N m` is at most `N exp (1 - c h / √m)`, where `c > 0` depends
only on the offspring law. For `m = 0` there is no such time `i`, and the bound is trivial. -/
theorem exists_infinitePi_real_exists_add_le_forestHeight_add_le
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    ∃ c > (0 : ℝ), ∀ N m h : ℕ,
      (infinitePi fun _ : ℕ ↦ ν).real
          {x | ∃ i < N * m, ∃ k ≤ m, forestHeight x i + h ≤ forestHeight x (i + k)} ≤
        N * Real.exp (1 - c * (h / √m)) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · exact ⟨1, one_pos, fun N m h ↦ by
      simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0), mul_nonneg, Real.exp_nonneg]⟩
  obtain ⟨c, hc, hmax⟩ := exists_infinitePi_real_exists_le_forestHeight_le hcrit hvar
  refine ⟨c / √2, by positivity, fun N m h ↦ ?_⟩
  -- Cut at the multiples of `m`: the heights restarted there have the law of the height process.
  have hcut (j : ℕ) : (infinitePi fun _ : ℕ ↦ ν).real
      {x | ∃ k ≤ 2 * m, h ≤ restartedForestHeight x (j * m) k} ≤
        Real.exp (1 - c / √2 * (h / √m)) := by
    have hE : MeasurableSet {x : ℕ → ℕ | ∃ k ≤ 2 * m, h ≤ forestHeight x k} := by
      measurability
    have heq := (SymbolicDynamics.FullShift.measurePreserving_shift ν (j * m)).measureReal_preimage
      hE.nullMeasurableSet
    simp only [restartedForestHeight_eq]
    refine heq.trans_le ((hmax (2 * m) h).trans_eq ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul zero_le_two, div_mul_div_comm, mul_div_assoc]
  have hsub : {x : ℕ → ℕ | ∃ i < N * m, ∃ k ≤ m, forestHeight x i + h ≤ forestHeight x (i + k)} ⊆
      ⋃ j ∈ Finset.range N, {x | ∃ k ≤ 2 * m, h ≤ restartedForestHeight x (j * m) k} := by
    rintro x ⟨i, hi, k, hk, hh⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    have hdiv : i / m * m + i % m = i := Nat.div_add_mod' i m
    have hmod := Nat.mod_lt i hm
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨i / m, (Nat.div_lt_iff_lt_mul hm).2 hi, i % m + k, by omega, ?_⟩
    have hrise := forestHeight_add_le_add_restartedForestHeight x (i / m * m)
      (Nat.le_add_right (i % m) k)
    rw [← add_assoc, hdiv] at hrise
    omega
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  simpa using Finset.sum_le_card_nsmul (Finset.range N) _ _ fun j _ ↦ hcut j

/-- A rise by `ε √n` within `n / t²` steps after a time `i ≤ A n` is a rise by `⌈ε √n⌉` within
`m = ⌊n / t²⌋` steps after a time below `N m`, with `N ≤ 2 |A| t² + 1`, and `t ≤ √n / √m` when
`m > 0`. -/
private theorem exists_setOf_add_mul_sqrt_le_forestHeight_add_subset (A t : ℝ) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 0 < n) :
    ∃ N m : ℕ, N ≤ 2 * |A| * t ^ 2 + 1 ∧ (0 < m → t ≤ √n / √m) ∧
      {x : ℕ → ℕ | ∃ i k : ℕ, i ≤ A * n ∧ k ≤ (t ^ 2)⁻¹ * n ∧
        forestHeight x i + ε * √n ≤ forestHeight x (i + k)} ⊆
      {x | ∃ i < N * m, ∃ k ≤ m, forestHeight x i + ⌈ε * √n⌉₊ ≤ forestHeight x (i + k)} := by
  rcases eq_or_ne t 0 with rfl | ht
  -- For `t = 0`, where `n / 0 = 0` by convention, there is no such rise.
  · refine ⟨0, 0, by simp, by simp, ?_⟩
    rintro x ⟨i, k, -, hk, hh⟩
    obtain rfl : k = 0 := by simpa using hk
    rw [add_zero] at hh
    linarith [(by positivity : 0 < ε * √n)]
  have ht2 : t ^ 2 * ((t ^ 2)⁻¹ * n) = n := mul_inv_cancel_left₀ (by positivity) _
  set m := ⌊(t ^ 2)⁻¹ * n⌋₊
  have hmle : (m : ℝ) ≤ (t ^ 2)⁻¹ * n := Nat.floor_le (by positivity)
  have hnm : n / m ≤ 2 * t ^ 2 := by
    rcases m.eq_zero_or_pos with hm0 | hm0
    · simp only [hm0, Nat.cast_zero, div_zero]
      positivity
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have h1 : (t ^ 2)⁻¹ * n ≤ m + 1 := (Nat.lt_floor_add_one _).le
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
  refine ⟨⌊|A| * n / m⌋₊ + 1, m, ?_, fun hm ↦ ?_, ?_⟩
  · rw [Nat.cast_add_one]
    gcongr
    calc (⌊|A| * n / m⌋₊ : ℝ) ≤ |A| * (n / m) :=
          (Nat.floor_le (by positivity)).trans_eq (mul_div_assoc _ _ _)
      _ ≤ |A| * (2 * t ^ 2) := by gcongr
      _ = 2 * |A| * t ^ 2 := by ring
  · rw [← Real.sqrt_div (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity), ← ht2]
    gcongr
  · rintro x ⟨i, k, hi, hk, hh⟩
    have hkm : k ≤ m := Nat.le_floor hk
    have hpos : 0 < ε * √n := by positivity
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [add_zero] at hh
      linarith
    have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hk0).trans_le hkm
    refine ⟨i, ?_, k, hkm, ?_⟩
    · have h1 : (i : ℝ) / m < ⌊|A| * n / m⌋₊ + 1 :=
        lt_of_le_of_lt (by gcongr; exact hi.trans (by gcongr; exact le_abs_self A))
          (Nat.lt_floor_add_one _)
      exact_mod_cast (div_lt_iff₀ hm).1 h1
    · have h1 : forestHeight x i ≤ forestHeight x (i + k) := by
        exact_mod_cast (by linarith : (forestHeight x i : ℝ) ≤ forestHeight x (i + k))
      have h2 : ⌈ε * √n⌉₊ ≤ forestHeight x (i + k) - forestHeight x i :=
        Nat.ceil_le.2 (by rw [Nat.cast_sub h1]; linarith)
      omega

/-- **The height process of a critical forest rarely rises quickly.** For independent offspring
numbers of mean `1` and finite variance `σ² > 0`, and for all `A`, `ε > 0` and `δ > 0`, there is
`η > 0` such that for every `n ≥ 1`, the height process rises by at least `ε √n` within `η n` steps
after some time `i ≤ A n` with probability at most `δ`. -/
theorem exists_infinitePi_real_exists_add_mul_sqrt_le_forestHeight_add_le
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (A : ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ n : ℕ, 0 < n →
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ i k : ℕ, i ≤ A * n ∧ k ≤ η * n ∧
        forestHeight x i + ε * √n ≤ forestHeight x (i + k)} ≤ δ := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · exact ⟨1, one_pos, fun n _ ↦ by
      simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0), hδ.le]⟩
  obtain ⟨c, hc, hrise⟩ := exists_infinitePi_real_exists_add_le_forestHeight_add_le hcrit hvar
  -- With `η = t⁻²`, the bound is `(2 |A| t² + 1) exp (1 - c ε t)`, which tends to `0` as `t → ∞`.
  have hlim : Tendsto (fun t : ℝ ↦ (2 * |A| * t ^ 2 + 1) * Real.exp (1 - c * (ε * t))) atTop
      (𝓝 0) := by
    have h (k : ℕ) : Tendsto (fun t : ℝ ↦ (c * ε * t) ^ k * Real.exp (-(c * ε * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop (by positivity))
    have h2 := ((h 2).const_mul (Real.exp 1 * (2 * |A| / (c * ε) ^ 2))).add
      ((h 0).const_mul (Real.exp 1))
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun t ↦ ?_
    rw [sub_eq_add_neg, Real.exp_add]
    field_simp
  obtain ⟨t, htδ, ht⟩ := ((hlim.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  refine ⟨(t ^ 2)⁻¹, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨N, m, hN, hm, hsub⟩ :=
    exists_setOf_add_mul_sqrt_le_forestHeight_add_subset A t hε hn
  refine (measureReal_mono hsub).trans ?_
  rcases m.eq_zero_or_pos with rfl | hm0
  · simpa using hδ.le
  refine (hrise N m _).trans (le_trans ?_ htδ)
  gcongr
  calc ε * t ≤ ε * (√n / √m) := by gcongr; exact hm hm0
    _ = ε * √n / √m := by ring
    _ ≤ ⌈ε * √n⌉₊ / √m := by gcongr; exact Nat.le_ceil _

end MeasureTheory.Measure
