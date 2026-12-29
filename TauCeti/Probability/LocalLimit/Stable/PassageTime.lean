/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomWalk.Simple
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.HasLawExists
import TauCeti.Analysis.SpecialFunctions.Complex.OneSubSqrt
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.Probability.Distributions.Stable.Levy
import TauCeti.Probability.GeneratingFunction.Complex
import TauCeti.Probability.LocalLimit.LargestProbability
import TauCeti.Probability.LocalLimit.Stable.NormalAttraction
import TauCeti.Probability.RandomWalk.PassageTime

/-!
# Stable limit theorems for passage times of the simple random walk

Let `Tₙ` be the first time at which the simple random walk started at `0` is at the level `n`. It
is distributed as a sum of `n` independent copies of `T₁`, whose characteristic function agrees at
the origin, up to `O(t)`, with that of the Lévy law `levyMeasure 0 1 = stableMeasure 2⁻¹ 1 1 1`,
which has density

`g(y) = (2π y³) ^ (-1/2) exp (-1 / (2 y))` for `y > 0`, and `g(y) = 0` for `y ≤ 0`.

So `T₁` is in the domain of normal attraction of a totally skewed stable law of index `1 / 2`. The
norming constants are `n ^ (1 / α) = n²`, and no centering is needed. This file proves the
convergence in distribution of `Tₙ / n²` and the local limit theorem: uniformly over the `m` with
the parity of `n`,

`(n² / 2) · P(Tₙ = m) - g(m / n²) → 0`.

The factor `1 / 2` is due to the maximal span `2` of the law of `T₁`: the probabilities vanish for
the `m` of the other parity. Since `g` is largest at `1 / 3`, the largest probability satisfies
`n² max_m P(Tₙ = m) → 2 g(1 / 3)`.

## Main results

* `TauCeti.Probability.IsSimpleRandomWalk.isBigO_charFun_hittingAfter_sub`: the characteristic
  functions of `T₁` and of the Lévy law differ by `O(t)` at the origin.
* `TauCeti.Probability.IsSimpleRandomWalk.tendstoInDistribution_hittingAfter_div_sq`: `Tₙ / n²`
  converges in distribution to the Lévy law.
* `TauCeti.Probability.IsSimpleRandomWalk.localLimit_hittingAfter`: the local limit theorem.
* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_sq_mul_iSup_measureReal_hittingAfter`: the limit
  of `n² max_m P(Tₙ = m)`; with the suffix `_mem_Icc`, the limit of `n² sup_x P(x ≤ Tₙ ≤ x + t)`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  Example 3.8.5, p. 190, for the limit in distribution, and (3.8.12), p. 189, for the density.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121, for the local limit theorem.
-/

public section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The characteristic functions of the passage time to `1` and of the Lévy law `levyMeasure 0 1`
differ by `O(t)` at the origin. -/
theorem IsSimpleRandomWalk.isBigO_charFun_hittingAfter_sub (h : IsSimpleRandomWalk P ξ) :
    (fun t ↦ charFun (P.map fun ω ↦
        (((hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0 : ℕ) : ℝ)) t -
      charFun (levyMeasure 0 1) t) =O[𝓝 0] fun t ↦ t := by
  have hT := h.aemeasurable_untopD_hittingAfter {1} 0 0
  have hφ (t : ℝ) : charFun (P.map fun ω ↦
      (((hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0 : ℕ) : ℝ)) t =
        (1 - Complex.sqrt (1 - Complex.exp (t * Complex.I) ^ 2)) / Complex.exp (t * Complex.I) := by
    have hmap := AEMeasurable.map_map_of_aemeasurable
      (g := (Nat.cast : ℕ → ℝ)) (by fun_prop) hT
    rw [comp_def] at hmap
    rw [← hmap, Measure.charFun_map_natCast, integral_map hT (by fun_prop),
      h.integral_pow_untopD_hittingAfter_one (Complex.norm_exp_ofReal_mul_I t).le]
  have htend : Tendsto (fun t : ℝ ↦ (t * Complex.I : ℂ)) (𝓝 0) (𝓝[{z | z.re ≤ 0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t ↦ by simp⟩
    have hcont : Continuous fun t : ℝ ↦ (t * Complex.I : ℂ) := by fun_prop
    simpa using hcont.tendsto 0
  have hO := Complex.isBigO_one_sub_sqrt_div_exp_sub_exp_neg_sqrt.comp_tendsto htend
  refine (hO.trans (.of_bound 1 (.of_forall fun t ↦ by simp))).congr_left fun t ↦ ?_
  rw [comp_apply, hφ, charFun_levyMeasure one_pos]
  congr 2
  push_cast
  ring_nf

/-- There are independent copies of the passage time to `1` on some probability space. -/
private theorem exists_iIndepFun_identDistrib (h : IsSimpleRandomWalk P ξ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X : ℕ → Ω' → ℕ), iIndepFun X P' ∧
      ∀ i, IdentDistrib (X i)
        (fun ω ↦ (hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0) P' P := by
  have := (h.hasLaw 0).isProbabilityMeasure
  have hT := h.aemeasurable_untopD_hittingAfter {1} 0 0
  have := (Measure.isProbabilityMeasure_map_iff hT).2 inferInstance
  obtain ⟨Ω', _, P', X, -, hlaw, hX, -⟩ := exists_iid ℕ
    (P.map fun ω ↦ (hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0)
  exact ⟨Ω', _, P', X, hX, fun i ↦ (hlaw i).identDistrib ⟨hT, rfl⟩⟩

/-- The characteristic functions of a copy of the passage time to `1` and of the Lévy law, written
as a stable law, differ by `o(√|t|)` at the origin. -/
private theorem isLittleO_charFun_sub_of_identDistrib (h : IsSimpleRandomWalk P ξ) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} {X : Ω' → ℕ}
    (hX : IdentDistrib X (fun ω ↦ (hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0) P' P) :
    (fun t ↦ charFun (P'.map fun ω ↦ (X ω : ℝ)) t - charFun (stableMeasure 2⁻¹ 1 1 1) t)
      =o[𝓝 0] fun t ↦ |t| ^ (2⁻¹ : ℝ) := by
  have hmap := (hX.comp (u := (Nat.cast : ℕ → ℝ)) (by fun_prop)).map_eq
  rw [comp_def, comp_def] at hmap
  have ho : (fun t : ℝ ↦ t) =o[𝓝 0] fun t ↦ |t| ^ (2⁻¹ : ℝ) := by
    have hsqrt : Tendsto (fun t : ℝ ↦ √|t|) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ √|t| := by fun_prop
      simpa using hcont.tendsto 0
    have hpow := (isLittleO_pow_pow (𝕜 := ℝ) one_lt_two).comp_tendsto hsqrt
    refine (IsBigO.of_norm_le fun t ↦ ?_).trans_isLittleO (hpow.congr_right fun t ↦ ?_)
    · simp
    · rw [comp_apply, pow_one, Real.sqrt_eq_rpow, one_div]
  simpa [hmap] using h.isBigO_charFun_hittingAfter_sub.trans_isLittleO ho

/-- **The stable limit theorem for passage times.** Let `Tₙ` be the first time at which the simple
random walk is at the level `n`. Then `Tₙ / n²` converges in distribution to the Lévy law
`levyMeasure 0 1`. -/
theorem IsSimpleRandomWalk.tendstoInDistribution_hittingAfter_div_sq [IsProbabilityMeasure P]
    (h : IsSimpleRandomWalk P ξ) {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z : Ω' → ℝ} (hZ : HasLaw Z (levyMeasure 0 1) Q) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        (((hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ 2)
      atTop Z (fun _ ↦ P) Q := by
  obtain ⟨Ω₁, _, P', X, hX, hident⟩ := exists_iIndepFun_identDistrib h
  have := hX.isProbabilityMeasure
  have hstable : stableMeasure 2⁻¹ 1 1 1 = levyMeasure 0 1 := by simp
  have : IsProbabilityMeasure (stableMeasure 2⁻¹ 1 1 1) :=
    hstable ▸ isProbabilityMeasure_levyMeasure one_pos 0
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  have hlim := (hX.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦
    hcast).tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
      (X := fun i ω ↦ (X i ω : ℝ)) (α := 2⁻¹) (β := 1) (s := 1) (m := 1)
      (fun i ↦ ((hident i).trans (hident 0).symm).comp hcast)
      (isLittleO_charFun_sub_of_identDistrib h (hident 0))
  have hT (n : ℕ) : IdentDistrib
      (fun ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - stableCentering 2⁻¹ 1 1 1 n) /
        (n : ℝ) ^ (2⁻¹ : ℝ)⁻¹)
      (fun ω ↦ (((hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ 2)
      P' P := by
    have hcomp := (h.identDistrib_sum_range_untopD_hittingAfter hX hident n).comp
      (u := fun k : ℕ ↦ (k : ℝ) / (n : ℝ) ^ 2) (by fun_prop)
    simpa only [comp_def, Nat.cast_sum, stableCentering_one_half_one, NNReal.coe_one, sub_self,
      mul_zero, sub_zero, inv_inv, Real.rpow_two] using hcomp
  rw [tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (hT n).aemeasurable_fst)
    aemeasurable_id] at hlim
  rw [tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (hT n).aemeasurable_snd) hZ.aemeasurable]
  simpa only [(hT _).map_eq, Measure.map_id, hstable, hZ.map_eq] using hlim

/-- **The local limit theorem for passage times.** Let `Tₙ` be the first time at which the simple
random walk is at the level `n`, and let `g` be the density of the Lévy law `levyMeasure 0 1`. Then
`(n² / 2) · P(Tₙ = m) - g(m / n²) → 0` as `n → ∞`, uniformly over the `m : ℕ` with the parity
of `n`. -/
theorem IsSimpleRandomWalk.localLimit_hittingAfter (h : IsSimpleRandomWalk P ξ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≡ n [MOD 2] →
      |(n : ℝ) ^ 2 / 2 * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} -
        levyPDFReal 0 1 (m / (n : ℝ) ^ 2)| ≤ ε := by
  intro ε hε
  obtain ⟨Ω₁, _, P', X, hX, hident⟩ := exists_iIndepFun_identDistrib h
  have hcast : Measurable (Nat.cast : ℕ → ℤ) := by fun_prop
  have hspan : (P'.map fun ω ↦ (X 0 ω : ℤ)).HasMaximalSpan 1 2 := by
    have h₁ := h.hasMaximalSpan_map_untopD_hittingAfter one_ne_zero
    rw [Nat.cast_one, ← (hident 0).map_eq, AEMeasurable.map_map_of_aemeasurable
      hcast.aemeasurable (hident 0).aemeasurable_fst] at h₁
    exact h₁
  have hlim := (hX.comp (fun _ ↦ (Nat.cast : ℕ → ℤ)) fun _ ↦
    hcast).localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure
      (X := fun i ω ↦ (X i ω : ℤ)) (α := 2⁻¹) (β := 1) (s := 1) (m := 1)
      (fun i ↦ ((hident i).trans (hident 0).symm).comp hcast) hspan one_pos (by
        simpa only [Int.cast_natCast] using
          isLittleO_charFun_sub_of_identDistrib h (hident 0)) ε hε
  filter_upwards [hlim] with n hn m hm
  have hmn := hn m (by simpa using (Nat.modEq_iff_dvd.1 hm.symm))
  have hprob : P'.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℤ) = m} =
      P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} := by
    have hsum := (h.identDistrib_sum_range_untopD_hittingAfter hX hident n).measure_mem_eq
      (measurableSet_singleton m)
    simpa [← h.measureReal_untopD_hittingAfter_singleton_eq, measureReal_def, ← Nat.cast_sum,
      Set.preimage] using congrArg ENNReal.toReal hsum
  rw [hprob] at hmn
  simpa using hmn

/-- **The largest probability of an interval for passage times.** Let `Tₙ` be the first time at
which the simple random walk is at the level `n`, and let `g` be the density of the Lévy law
`levyMeasure 0 1`. Then, for `t ≥ 0`, `n² sup_x P(x ≤ Tₙ ≤ x + t) → 2 (⌊t / 2⌋ + 1) g(1 / 3)`, where
`g(1 / 3)` is the largest value of `g`. The event that the level is never reached, of probability
`0`, is counted in `Tₙ = 0`. -/
theorem IsSimpleRandomWalk.tendsto_sq_mul_iSup_measureReal_hittingAfter_mem_Icc
    (h : IsSimpleRandomWalk P ξ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * ⨆ x : ℝ, P.real {ω |
        (((hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℝ) ∈ Set.Icc x (x + t)})
      atTop (𝓝 (2 * (⌊t / 2⌋₊ + 1) * levyPDFReal 0 1 (1 / 3))) := by
  have := (h.hasLaw 0).isProbabilityMeasure
  have hT (n : ℕ) := h.aemeasurable_untopD_hittingAfter {(n : ℤ)} 0 0
  have hcast : Measurable (Nat.cast : ℕ → ℤ) := by fun_prop
  have hsup : ⨆ y, levyPDFReal 0 1 y = levyPDFReal 0 1 (1 / 3) := by
    simpa using iSup_levyPDFReal 0 1
  have hlim := tendsto_mul_iSup_measureReal_intCast_mem_Icc_of_localLimit (P' := fun _ ↦ P)
    (fun (n : ℕ) ω ↦ (((hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℤ))
    (l := atTop) (d := 2) (c := fun n : ℕ ↦ (n : ℤ)) (a := fun n : ℕ ↦ (n : ℝ) ^ 2) (b := 0)
    (g := levyPDFReal 0 1)
    (.of_forall fun n ↦ hcast.comp_aemeasurable (hT n)) two_ne_zero ?_
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    (continuous_levyPDFReal 0 1) ⟨_, Set.forall_mem_range.2 (levyPDFReal_le_mode 0 1)⟩ ht ?_
  · simpa only [hsup, Int.cast_natCast, Nat.cast_ofNat] using hlim
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact ae_of_ae_map (hT n)
      (ae_of_ae_map hcast.aemeasurable (h.hasMaximalSpan_map_untopD_hittingAfter hn).ae_dvd_sub)
  · intro ε hε
    filter_upwards [h.localLimit_hittingAfter ε hε] with n hn k hk
    obtain ⟨m, rfl⟩ | hk₀ := (le_or_gt 0 k).imp_left Int.eq_ofNat_of_zero_le
    · have hm := hn m (Nat.modEq_iff_dvd.2 (by simpa using hk)).symm
      rw [← h.measureReal_untopD_hittingAfter_singleton_eq] at hm
      simpa using hm
    · -- Both terms vanish for `k < 0`.
      have hset :
          {ω | (((hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℤ) = k} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ (Int.natCast_nonneg _).not_gt (hω ▸ hk₀)
      have hneg : ((k : ℝ) - 0) / (n : ℝ) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by simpa using hk₀.le) (by positivity)
      rw [hset, measureReal_empty, Pi.zero_apply, levyPDFReal_of_le hneg]
      simpa using hε.le

/-- **The largest probability of a value of a passage time.** Let `Tₙ` be the first time at which
the simple random walk is at the level `n`, and let `g` be the density of the Lévy law
`levyMeasure 0 1`. Then `n² max_m P(Tₙ = m) → 2 g(1 / 3)`, where `g(1 / 3)` is the largest value of
`g`. -/
theorem IsSimpleRandomWalk.tendsto_sq_mul_iSup_measureReal_hittingAfter
    (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * ⨆ m : ℕ,
        P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m})
      atTop (𝓝 (2 * levyPDFReal 0 1 (1 / 3))) := by
  have hlim := h.tendsto_sq_mul_iSup_measureReal_hittingAfter_mem_Icc le_rfl
  simp only [add_zero, Set.Icc_self, Set.mem_singleton_iff, zero_div, Nat.floor_zero,
    Nat.cast_zero, zero_add, mul_one,
    Measure.iSup_measureReal_comp_eq _ _ Nat.cast_injective] at hlim
  simpa only [h.measureReal_untopD_hittingAfter_singleton_eq] using hlim

end TauCeti.Probability
