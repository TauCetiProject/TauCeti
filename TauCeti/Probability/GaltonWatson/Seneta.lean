/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Recursion
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Growth
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.MarkovChain.EventuallyConst

/-!
# Seneta's theorem for Galton–Watson processes with immigration

For supercritical reproduction with finite mean `m`, the generation sizes divided by `m ^ n`
converge almost surely if the immigration law has a finite logarithmic moment. Otherwise the
population exceeds every exponential bound infinitely often, even without any assumption on
the offspring mean.

Both hypotheses of the convergence statement are needed, for every process with a positive, finite
offspring mean and some immigration. If `m ≤ 1`, convergence of `Z n / m ^ n` would force the
integers `Z n` to be eventually constant, equal to some `k` with `k m = k`, but immigration keeps
the chain from resting at such a state. So `Z n / m ^ n` converges almost surely exactly when
`m > 1` and the immigration law has a finite logarithmic moment, and otherwise it almost surely has
no finite limit.

The key is to fix the entire immigration sequence `y` before averaging over the offspring
array. Its rows are independent, each a measurable sequence of independent counts with the
offspring law. Given the first `n` rows, the normalized recursion gains `y n / m ^ (n + 1)`
in conditional expectation. This makes it a nonnegative submartingale, bounded in `L¹` when
the discounted immigration is summable. Importantly, the bound may depend on `y`: the
immigration law need not have finite mean.

## Main results

* `TauCeti.Probability.submartingale_gwRecursion_div_pow` and
  `TauCeti.Probability.ae_exists_tendsto_gwRecursion_div_pow_of_summable` treat fixed immigration.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration.seneta` gives the dichotomy.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration.ae_exists_tendsto_div_pow_iff` characterizes the
  processes for which `Z n / m ^ n` converges almost surely, and
  `MeasureTheory.Measure.IsGaltonWatsonImmigration.ae_not_exists_tendsto_div_pow` shows that the
  others almost surely have no finite limit.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Theorem 12.3 and its proof following Asmussen and Hering.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace TauCeti.Probability

section FixedImmigration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℕ}
  {L : ℕ → Ω → ℕ → ℕ} (hL : ∀ n, Measurable (L n)) (y : ℕ → ℕ) (a : ℕ)
  [IsProbabilityMeasure ν] (hind : iIndepFun L μ)
  (hlaw : ∀ n, HasLaw (L n) (Measure.infinitePi fun _ : ℕ => ν) μ)
  (hm : 0 < ν.offspringMean.toReal)

include hind hlaw hm

private theorem setIntegral_gwRecursion_div_pow_succ (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[drawFiltration L hL n] s) :
    ∫ ω in s, (gwRecursion (fun k => L k ω) y a (n + 1) : ℝ) / ν.offspringMean.toReal ^ (n + 1) ∂μ =
      (∫ ω in s, (gwRecursion (fun k => L k ω) y a n : ℝ) / ν.offspringMean.toReal ^ n ∂μ) +
        y n / ν.offspringMean.toReal ^ (n + 1) * μ.real s := by
  have := hind.isProbabilityMeasure
  have htop := (ENNReal.toReal_pos_iff.mp hm).2.ne
  let Z (k : ℕ) (ω : Ω) : ℕ := gwRecursion (fun i => L i ω) y a k
  have hcast (k : ℕ) : (∫⁻ ω in s, (Z k ω : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (∫ ω in s, (Z k ω : ℝ) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_gwRecursion y a hind hlaw htop k).integrableOn
      (.of_forall fun _ => Nat.cast_nonneg _)]
    simp [Z]
  have h := setLIntegral_gwRecursion_succ hL y a n (hind.indepFun_prefix hL n) (hlaw n) hs
  rw [hcast (n + 1), hcast n] at h
  have hnonneg (k : ℕ) : 0 ≤ ∫ ω in s, (Z k ω : ℝ) ∂μ :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hnonneg _)] at he
  rw [integral_div, integral_div, he, Measure.real, pow_succ]
  field_simp
  ring

/-- With deterministic immigration, the population normalized by the offspring mean to the
power `n` is a submartingale for the filtration of past offspring rows. -/
theorem submartingale_gwRecursion_div_pow :
    Submartingale (fun n ω => (gwRecursion (fun k => L k ω) y a n : ℝ) /
      ν.offspringMean.toReal ^ n) (drawFiltration L hL) μ := by
  have := hind.isProbabilityMeasure
  refine submartingale_of_setIntegral_le_succ (fun n => ?_) (fun n => ?_) ?_
  · have hZ := measurable_gwRecursion_drawFiltration hL y a n
    exact (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hZ).div_const _).stronglyMeasurable
  · have htop := (ENNReal.toReal_pos_iff.mp hm).2.ne
    exact (integrable_gwRecursion y a hind hlaw htop n).div_const _
  · intro n s hs
    rw [setIntegral_gwRecursion_div_pow_succ hL y a hind hlaw hm n hs]
    exact le_add_of_nonneg_right (by positivity)

/-- If the discounted immigration is summable, the normalized Galton–Watson recursion with
that fixed immigration sequence converges almost surely to a finite limit. -/
theorem ae_exists_tendsto_gwRecursion_div_pow_of_summable
    (hy : Summable fun n => (y n : ℝ) / ν.offspringMean.toReal ^ (n + 1)) :
    ∀ᵐ ω ∂μ, ∃ w : ℝ, Tendsto (fun n => (gwRecursion (fun k => L k ω) y a n : ℝ) /
      ν.offspringMean.toReal ^ n) atTop (𝓝 w) := by
  have := hind.isProbabilityMeasure
  obtain ⟨L', hL', he, hind', -, -⟩ := hind.exists_measurable_ae_eq_of_identDistrib
    (fun k => (hlaw k).identDistrib (hlaw 0))
  have hlaw' (k : ℕ) := (hlaw k).congr (he k).symm
  let W (n : ℕ) (ω : Ω) := (gwRecursion (fun k => L' k ω) y a n : ℝ) / ν.offspringMean.toReal ^ n
  suffices h : ∀ᵐ ω ∂μ, ∃ w : ℝ, Tendsto (fun n => W n ω) atTop (𝓝 w) by
    filter_upwards [h, ae_all_iff.mpr he] with ω hω heω
    rw [funext heω]
    exact hω
  let b (n : ℕ) := (y n : ℝ) / ν.offspringMean.toReal ^ (n + 1)
  have hmean (n : ℕ) : (∫ ω, W n ω ∂μ) = a + ∑ i ∈ range n, b i := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have h := setIntegral_gwRecursion_div_pow_succ hL' y a hind' hlaw' hm n MeasurableSet.univ
      rw [Measure.restrict_univ, probReal_univ, mul_one, ih] at h
      rw [h, sum_range_succ, ← add_assoc]
  have hsub := submartingale_gwRecursion_div_pow hL' y a hind' hlaw' hm
  refine hsub.exists_ae_tendsto_of_bdd (lt_of_le_of_lt (iSup_le fun n => ?_)
    (show ENNReal.ofReal (a + ∑' i, b i) < ∞ from ENNReal.ofReal_lt_top))
  have hnorm : (fun ω => ‖W n ω‖) = W n := funext fun ω =>
    Real.norm_of_nonneg (by dsimp [W]; positivity)
  rw [(hsub.integrable n).eLpNorm_one_eq_ofReal_integral_norm, hnorm, hmean]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right
    (hy.sum_le_tsum (range n) (fun _ _ => by positivity)) _)

end FixedImmigration

end TauCeti.Probability

open TauCeti.Probability

namespace MeasureTheory.Measure.IsGaltonWatsonImmigration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν ρ : Measure ℕ}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {Z : ℕ → Ω → ℕ}

/-- Infinite logarithmic moment of immigration forces the population to exceed every
exponential bound infinitely often, simultaneously for all bases and multipliers. This holds
for arbitrary reproduction, including subcritical processes. -/
theorem ae_frequently_lt_div_pow_of_not_integrable_log (h : ν.IsGaltonWatsonImmigration ρ Z μ)
    (hy : ¬ Integrable (fun k : ℕ => Real.log k) ρ) :
    ∀ᵐ ω ∂μ, ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∃ᶠ n in atTop, C < (Z n ω : ℝ) / c ^ n := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => (Nat.cast : ℕ → ℝ))
    (fun _ => measurable_of_countable _)
  have hg := hi.ae_frequently_mul_pow_lt_abs_of_not_integrable_posLog
    (fun i => (ρ.identDistrib_eval_infinitePi i 0).comp (measurable_of_countable _))
    (by
      intro hpos
      apply hy
      refine ((measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) 0).integrable_comp
        (measurable_of_countable _).aestronglyMeasurable).mp ?_
      simpa only [Real.log_of_nat_eq_posLog, Function.comp_def, Function.eval] using hpos)
  -- Only countably many path events have to be transferred from the recursion.
  have hfreq (k : ℕ) : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, (k : ℝ) * k ^ n < (Z n ω : ℝ) := by
    let s (n : ℕ) := {z : ℕ → ℕ | (k : ℝ) * k ^ n < (z n : ℝ)}
    have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_lt measurable_const (by fun_prop)
    refine ((h.ae_iff_gwRecursion (p := fun z => z ∈ limsup s atTop)
      (MeasurableSet.measurableSet_limsup hs)).mpr ?_).mono fun ω hω =>
        mem_limsup_iff_frequently_mem.mp hω
    filter_upwards [hg] with y hy'
    refine .of_forall fun L => mem_limsup_iff_frequently_mem.mpr (frequently_atTop.mpr fun N => ?_)
    obtain ⟨n, hn, hn'⟩ := frequently_atTop.mp (hy' (k * k) k) N
    refine ⟨n + 1, hn.trans n.le_succ, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at hn'
    calc
      (k : ℝ) * k ^ (n + 1) = k * k * (k : ℝ) ^ n := by ring
      _ < y n := hn'
      _ ≤ (gwRecursion L y 0 (n + 1) : ℝ) := Nat.cast_le.mpr (le_gwRecursion_succ _ _ _ _)
  filter_upwards [ae_all_iff.mpr hfreq] with ω hω c hc C
  obtain ⟨k, hk⟩ := exists_nat_ge (max C c)
  obtain ⟨hC, hck⟩ := max_le_iff.mp hk
  refine (hω k).mono fun n hn => (lt_div_iff₀ (pow_pos hc n)).mpr (lt_of_le_of_lt ?_ hn)
  gcongr

/-- **Seneta's theorem.** For a Galton–Watson process with immigration and finite offspring mean
`m > 1`, the population divided by `m ^ n` converges almost surely to a finite limit when the
immigration law has a finite logarithmic moment. Otherwise the population divided by `c ^ n` is
almost surely unbounded above for every `c > 0`. -/
theorem seneta (h : ν.IsGaltonWatsonImmigration ρ Z μ) (hm1 : 1 < ν.offspringMean)
    (hm : ν.offspringMean ≠ ∞) :
    (Integrable (fun k : ℕ => Real.log k) ρ →
        ∀ᵐ ω ∂μ, ∃ w : ℝ, Tendsto (fun n => (Z n ω : ℝ) / ν.offspringMean.toReal ^ n)
          atTop (𝓝 w)) ∧
      (¬ Integrable (fun k : ℕ => Real.log k) ρ →
        ∀ᵐ ω ∂μ, ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∃ᶠ n in atTop, C < (Z n ω : ℝ) / c ^ n) := by
  refine ⟨fun hy => ?_, h.ae_frequently_lt_div_pow_of_not_integrable_log⟩
  have hm' : 1 < ν.offspringMean.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hm).mpr hm1
  have hid (n : ℕ) : IdentDistrib (fun y : ℕ → ℕ => (y n : ℝ)) (Nat.cast : ℕ → ℝ)
      (infinitePi fun _ : ℕ => ρ) ρ :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) n).hasLaw.identDistrib HasLaw.id).comp
      (measurable_of_countable _)
  have hsum := ae_summable_div_pow_of_integrable_posLog hid
    (by simpa only [Real.log_of_nat_eq_posLog] using hy)
  let p (z : ℕ → ℕ) := ∃ w : ℝ, Tendsto (fun n => (z n : ℝ) / ν.offspringMean.toReal ^ n)
    atTop (𝓝 w)
  have hp : MeasurableSet {z | p z} := measurableSet_exists_tendsto (fun n => by fun_prop)
  refine (h.ae_iff_gwRecursion hp).mpr ?_
  filter_upwards [hsum] with y hy'
  refine ae_exists_tendsto_gwRecursion_div_pow_of_summable (ν := ν)
    (L := fun n (L : ℕ → ℕ → ℕ) => L n)
    y 0 (iIndepFun_eval_infinitePi _)
    (fun n => (measurePreserving_eval_infinitePi
      (fun _ : ℕ => infinitePi fun _ : ℕ => ν) n).hasLaw) (one_pos.trans hm') ?_
  simpa only [pow_succ, div_div] using (hy' _ hm').div_const ν.offspringMean.toReal

/-- A state `k` with `k m = k`, where `m` is the offspring mean, is not absorbing for the
Galton–Watson chain with immigration, unless there is no immigration: immigration makes the mean
of the next generation larger than `k`. -/
private theorem immigrationKernel_apply_singleton_ne_one (hρ : ρ ≠ dirac 0) {k : ℕ}
    (hk : (k : ℝ≥0∞) * ν.offspringMean = k) : ν.immigrationKernel ρ k {k} ≠ 1 := by
  intro h
  have hmean := lintegral_immigrationKernel_apply (ν := ν) (ρ := ρ) k
  rw [eq_dirac_of_measure_singleton_eq_one h, lintegral_dirac, hk, ← offspringMean_def] at hmean
  have h0 : ρ.offspringMean = 0 :=
    (ENNReal.add_right_inj (ENNReal.natCast_ne_top k)).1 (by rw [← hmean, add_zero])
  refine hρ (eq_dirac_of_measure_singleton_eq_one ?_)
  exact (prob_compl_eq_zero_iff (measurableSet_singleton 0)).1 (offspringMean_eq_zero_iff.1 h0)

/-- **The hypotheses of Seneta's theorem are needed.** Let `Z` be a Galton–Watson process with
immigration, with offspring mean `m` in `(0, ∞)` and not without immigration. If `m ≤ 1`, or if the
immigration law has infinite logarithmic moment, then almost surely `Z n / m ^ n` does not converge
to a finite limit. -/
theorem ae_not_exists_tendsto_div_pow (h : ν.IsGaltonWatsonImmigration ρ Z μ)
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≠ ∞) (hρ : ρ ≠ dirac 0)
    (hlt : ¬ (1 < ν.offspringMean ∧ Integrable (fun k : ℕ => Real.log k) ρ)) :
    ∀ᵐ ω ∂μ, ¬ ∃ w : ℝ, Tendsto (fun n => (Z n ω : ℝ) / ν.offspringMean.toReal ^ n)
      atTop (𝓝 w) := by
  have hpos : 0 < ν.offspringMean.toReal := ENNReal.toReal_pos hm0 hm
  by_cases hy : Integrable (fun k : ℕ => Real.log k) ρ
  swap
  · filter_upwards [h.ae_frequently_lt_div_pow_of_not_integrable_log hy] with ω hω ⟨w, hw⟩
    obtain ⟨n, hn, hn'⟩ := ((hω _ hpos (w + 1)).and_eventually
      (hw.eventually (gt_mem_nhds (lt_add_one w)))).exists
    exact hn.not_gt hn'
  have hm1 : ν.offspringMean ≤ 1 := not_lt.1 fun h1 => hlt ⟨h1, hy⟩
  have hm1' : ν.offspringMean.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
  have hrest := (ν.immigrationKernel ρ).ae_forall_apply_singleton_eq_one_of_eventually_eq (dirac 0)
  rw [← (isGaltonWatsonImmigration_iff.1 h).map_eq] at hrest
  filter_upwards [ae_of_ae_map (isGaltonWatsonImmigration_iff.1 h).aemeasurable hrest]
    with ω hω ⟨w, hw⟩
  -- A limit of `Z n / m ^ n` makes the integers `Z n` converge, so they come to rest at some `k`.
  have hZ {l : ℝ} (hl : Tendsto (fun n => ν.offspringMean.toReal ^ n) atTop (𝓝 l)) :
      Tendsto (fun n => (Z n ω : ℝ)) atTop (𝓝 (w * l)) :=
    (hw.mul hl).congr fun n => div_mul_cancel₀ _ (pow_pos hpos n).ne'
  have hconst {k : ℕ} (hk : Tendsto (fun n => (Z n ω : ℝ)) atTop (𝓝 k)) :
      ν.immigrationKernel ρ k {k} = 1 := by
    refine hω k (tendsto_pure.1 ?_)
    rw [← nhds_discrete]
    exact Nat.isClosedEmbedding_coe_real.isEmbedding.tendsto_nhds_iff.2 hk
  rcases hm1'.lt_or_eq with hlt1 | heq1
  · have h0 := hZ (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt1)
    exact immigrationKernel_apply_singleton_ne_one (ν := ν) (k := 0) hρ (by simp)
      (hconst (by simpa using h0))
  · have h1 := hZ (l := 1) (by simp [heq1])
    obtain ⟨k, hk⟩ := Nat.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto h1
      (.of_forall fun n => ⟨Z n ω, rfl⟩)
    refine immigrationKernel_apply_singleton_ne_one (ν := ν) (k := k) hρ ?_ (hconst (hk ▸ h1))
    rw [(ENNReal.toReal_eq_one_iff _).1 heq1, mul_one]

/-- **Almost sure convergence in Seneta's theorem.** For a Galton–Watson process with immigration,
with offspring mean `m` in `(0, ∞)` and not without immigration, `Z n / m ^ n` converges almost
surely to a finite limit if and only if `m > 1` and the immigration law has a finite logarithmic
moment. -/
theorem ae_exists_tendsto_div_pow_iff (h : ν.IsGaltonWatsonImmigration ρ Z μ)
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≠ ∞) (hρ : ρ ≠ dirac 0) :
    (∀ᵐ ω ∂μ, ∃ w : ℝ, Tendsto (fun n => (Z n ω : ℝ) / ν.offspringMean.toReal ^ n)
      atTop (𝓝 w)) ↔ 1 < ν.offspringMean ∧ Integrable (fun k : ℕ => Real.log k) ρ := by
  have := h.isProbabilityMeasure
  refine ⟨fun hconv => ?_, fun ⟨hm1, hy⟩ => (h.seneta hm1 hm).1 hy⟩
  by_contra hlt
  obtain ⟨ω, hω, hω'⟩ := (hconv.and (h.ae_not_exists_tendsto_div_pow hm0 hm hρ hlt)).exists
  exact hω' hω

end MeasureTheory.Measure.IsGaltonWatsonImmigration
