/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Recursion
public import TauCeti.Probability.Process.Filtration.Draw
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Growth
import TauCeti.Probability.Independence.InfinitePi

/-!
# Seneta's theorem for Galton–Watson processes with immigration

For supercritical reproduction with finite mean `m`, the generation sizes divided by `m ^ n`
converge almost surely if the immigration law has a finite logarithmic moment. Otherwise the
population exceeds every exponential bound infinitely often, even without any assumption on
the offspring mean.

The key is to fix the entire immigration sequence `y` before averaging over the offspring
array. Its rows are independent, each a measurable sequence of independent counts with the
offspring law. Given the first `n` rows, the normalized recursion gains `y n / m ^ (n + 1)`
in conditional expectation. This makes it a nonnegative submartingale, bounded in `L¹` when
the discounted immigration is summable. Importantly, the bound may depend on `y`: the
immigration law need not have finite mean.

## Main results

* `TauCeti.Probability.submartingale_gwRecursion_div_pow` and
  `TauCeti.Probability.ae_exists_tendsto_gwRecursion_div_pow_of_summable` treat fixed immigration.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration.ae_iff_gwRecursion` transfers almost sure
  results from the recursion to a process specified by its path law.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration.seneta` gives the dichotomy.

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

/-- With fixed immigration, generation `n` is measurable given the first `n` offspring rows. -/
theorem measurable_gwRecursion_drawFiltration (n : ℕ) :
    Measurable[drawFiltration L hL n] fun ω => gwRecursion (fun k => L k ω) y a n := by
  -- Zeroing all later rows leaves generation `n` unchanged.
  let R (k i : ℕ) (ω : Ω) := if k < n then L k ω i else 0
  have hR (k i : ℕ) : Measurable[drawFiltration L hL n] (R k i) := by
    by_cases hk : k < n
    · simp only [R, hk, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_drawFiltration hL hk)
    · simp [R, hk]
  have he (ω : Ω) : gwRecursion (fun k => L k ω) y a n =
      gwRecursion (fun k i => R k i ω) y a n :=
    gwRecursion_congr (fun k hk i _ => by simp [R, hk]) (fun _ _ => rfl)
  simp_rw [he]
  exact @measurable_gwRecursion Ω (drawFiltration L hL n) R (fun k _ => y k) hR
    (fun _ => measurable_const) a n

variable [IsProbabilityMeasure ν] (hind : iIndepFun L μ)
  (hlaw : ∀ n, HasLaw (L n) (Measure.infinitePi fun _ : ℕ => ν) μ)

include hind hlaw in
/-- On any event determined by the previous offspring rows, the expected size of the next
generation is obtained by multiplying by the offspring mean and adding the immigrants. The
identity holds for the lower integral even when the offspring mean is infinite. -/
theorem setLIntegral_gwRecursion_succ (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[drawFiltration L hL n] s) :
    ∫⁻ ω in s, (gwRecursion (fun k => L k ω) y a (n + 1) : ℝ≥0∞) ∂μ =
      (∫⁻ ω in s, (gwRecursion (fun k => L k ω) y a n : ℝ≥0∞) ∂μ) * ν.offspringMean +
        y n * μ s := by
  have := hind.isProbabilityMeasure
  let Z (ω : Ω) := gwRecursion (fun k => L k ω) y a n
  have hZ : Measurable[drawFiltration L hL n] Z := measurable_gwRecursion_drawFiltration hL y a n
  have hZm := hZ.mono ((drawFiltration L hL).le n) le_rfl
  have hi : Indep (MeasurableSpace.pi.comap (L n)) (drawFiltration L hL n) μ := by
    rw [drawFiltration_eq_comap]
    exact (hind.indepFun_prefix hL n).symm
  let f (p : ℕ × (ℕ → ℕ)) : ℝ≥0∞ := (∑ i ∈ range p.1, (p.2 i : ℝ≥0∞)) + y n
  have hf : Measurable f := measurable_from_prod_countable_right fun j => by
    dsimp [f]
    fun_prop
  have hrow (j : ℕ) : (∫⁻ v, f (j, v) ∂Measure.infinitePi fun _ : ℕ => ν) =
      j * ν.offspringMean + y n := by
    dsimp only [f]
    rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ (by intros; fun_prop)]
    have he (i : ℕ) : (∫⁻ v, (v i : ℝ≥0∞) ∂Measure.infinitePi fun _ : ℕ => ν) =
        ν.offspringMean := by
      rw [Measure.offspringMean_def]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).lintegral_comp
        (f := fun k : ℕ => (k : ℝ≥0∞)) (by fun_prop)
    simp [he]
  calc
    _ = ∫⁻ p, f p ∂(μ.restrict s).map (fun ω => (Z ω, L n ω)) := by
      rw [lintegral_map hf (hZm.prodMk (hL n))]
      simp [f, Z]
    _ = _ := by
      rw [map_restrict_prodMk_eq_prod_of_indep ((drawFiltration L hL).le n) hZ (hL n) hi hs,
        (hlaw n).map_eq, lintegral_prod _ hf.aemeasurable]
      simp_rw [hrow]
      rw [lintegral_map (by fun_prop) hZm, lintegral_add_right _ measurable_const,
        lintegral_mul_const _ (by fun_prop), setLIntegral_const]

include hL hind hlaw

/-- With fixed immigration and finite offspring mean, each generation is integrable. -/
theorem integrable_gwRecursion (hm : ν.offspringMean ≠ ∞) (n : ℕ) :
    Integrable (fun ω => (gwRecursion (fun k => L k ω) y a n : ℝ)) μ := by
  have := hind.isProbabilityMeasure
  have hZ := (measurable_gwRecursion_drawFiltration hL y a n).mono
    ((drawFiltration L hL).le n) le_rfl
  refine (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hZ).aestronglyMeasurable
    (.of_forall fun _ => Nat.cast_nonneg _)).mp ?_
  simp only [Function.comp_apply, ENNReal.ofReal_natCast]
  clear hZ
  induction n with
  | zero => simp
  | succ n ih =>
    have h := setLIntegral_gwRecursion_succ hL y a hind hlaw n MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ] at h
    rw [h]
    finiteness

variable (hm : 0 < ν.offspringMean.toReal)

include hm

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
      (integrable_gwRecursion hL y a hind hlaw htop k).integrableOn
      (.of_forall fun _ => Nat.cast_nonneg _)]
    simp [Z]
  have h := setLIntegral_gwRecursion_succ hL y a hind hlaw n hs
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
    exact (integrable_gwRecursion hL y a hind hlaw htop n).div_const _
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
  let W (n : ℕ) (ω : Ω) := (gwRecursion (fun k => L k ω) y a n : ℝ) / ν.offspringMean.toReal ^ n
  let b (n : ℕ) := (y n : ℝ) / ν.offspringMean.toReal ^ (n + 1)
  have hmean (n : ℕ) : (∫ ω, W n ω ∂μ) = a + ∑ i ∈ range n, b i := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have h := setIntegral_gwRecursion_div_pow_succ hL y a hind hlaw hm n MeasurableSet.univ
      rw [Measure.restrict_univ, probReal_univ, mul_one, ih] at h
      rw [h, sum_range_succ, ← add_assoc]
  have hsub := submartingale_gwRecursion_div_pow hL y a hind hlaw hm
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

/-- A measurable path property holds almost surely for the process with immigration exactly
when, for almost every immigration sequence, it holds for almost every offspring array. -/
theorem ae_iff_gwRecursion (h : ν.IsGaltonWatsonImmigration ρ Z μ) {p : (ℕ → ℕ) → Prop}
    (hp : MeasurableSet {z | p z}) :
    (∀ᵐ ω ∂μ, p (fun n => Z n ω)) ↔
      ∀ᵐ y ∂infinitePi (fun _ : ℕ => ρ),
        ∀ᵐ L ∂infinitePi (fun _ : ℕ => infinitePi fun _ : ℕ => ν), p (gwRecursion L y 0) := by
  have hrec : Measurable fun q : (ℕ → ℕ → ℕ) × (ℕ → ℕ) => gwRecursion q.1 q.2 0 :=
    measurable_pi_iff.mpr fun n => measurable_gwRecursion
      (L := fun k i (q : (ℕ → ℕ → ℕ) × (ℕ → ℕ)) => q.1 k i) (Y := fun k q => q.2 k)
      (by fun_prop) (by fun_prop) 0 n
  have hid := (isGaltonWatsonImmigration_iff.mp h).identDistrib
    (hasLaw_gwRecursion_prod_infinitePi ν ρ 0)
  have he : MeasurableSet {q : (ℕ → ℕ → ℕ) × (ℕ → ℕ) | p (gwRecursion q.1 q.2 0)} := hrec hp
  exact Iff.trans ⟨hid.ae_snd hp, hid.symm.ae_snd hp⟩
    ((ae_prod_iff_ae_ae he).trans (ae_ae_comm (p := fun L y => p (gwRecursion L y 0)) he))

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
      simpa [Real.posLog_def, Real.log_natCast_nonneg, Function.comp_def] using hpos)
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
    (by simpa [Real.posLog_def, Real.log_natCast_nonneg] using hy)
  let p (z : ℕ → ℕ) := ∃ w : ℝ, Tendsto (fun n => (z n : ℝ) / ν.offspringMean.toReal ^ n)
    atTop (𝓝 w)
  have hp : MeasurableSet {z | p z} := measurableSet_exists_tendsto (fun n => by fun_prop)
  refine (h.ae_iff_gwRecursion hp).mpr ?_
  filter_upwards [hsum] with y hy'
  refine ae_exists_tendsto_gwRecursion_div_pow_of_summable (ν := ν)
    (L := fun n (L : ℕ → ℕ → ℕ) => L n)
    (fun n => measurable_pi_apply n) y 0
    (iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id)
    (fun n => (measurePreserving_eval_infinitePi
      (fun _ : ℕ => infinitePi fun _ : ℕ => ν) n).hasLaw) (one_pos.trans hm') ?_
  simpa only [pow_succ, div_div] using (hy' _ hm').div_const ν.offspringMean.toReal

end MeasureTheory.Measure.IsGaltonWatsonImmigration
