/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Integral.Bochner.TailSum
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.ProductMeasure

/-!
# Identically distributed random variables

If every member of a countable family of random variables is identically distributed with a
random variable that is almost surely equal to a constant, then almost surely every member of the
family equals that constant, on one event for all indices at once. Likewise, if the common law
is carried by a set, then almost surely every member of the family takes values in it. For integer
variables carried by a coset `c + dℤ`, this places the `n`-th partial sum in `n c + dℤ`.

Two identically distributed variables, possibly defined on different spaces, have equal
integrals after each is kept only where its norm is at most a common real level `R`. In
particular, truncated variables recentred by their integrals use the same centring constant
whenever the original variables have the same law.

An integrable common law also gives an eventual almost-sure bound on real variables by
their indices, so that `X n / n → 0` almost surely, and controls the prefix maxima of variables
with finite absolute moments.

Convergence in probability to a constant depends only on the law of each variable. So if one
coupling of the laws converges almost surely, every family with the same laws, on any measure
spaces, converges in probability. A common coupling reads finite blocks of coordinates of one
sample of an infinite product measure.

## Main results

* `ProbabilityTheory.IdentDistrib.congr` — replacing two identically distributed variables by
  almost everywhere equal ones keeps them identically distributed.
* `ProbabilityTheory.IdentDistrib.isFiniteMeasure_snd` — two spaces that carry identically
  distributed variables have finite measure together.
* `ProbabilityTheory.IdentDistrib.finsetSum` — families with the same joint law have identically
  distributed finite subsums when the selected coordinates are a.e. strongly measurable.
* `TauCeti.Probability.ae_forall_eq_of_identDistrib` — a countable family of random variables,
  each identically distributed with an almost surely constant random variable, is almost surely
  equal to that constant at every index simultaneously.
* `TauCeti.Probability.ae_forall_mem_of_identDistrib` — a countable family of random variables,
  each identically distributed with a random variable whose law is carried by a set `S`, almost
  surely takes values in `S` at every index simultaneously.
* `TauCeti.Probability.ae_dvd_sum_range_sub_of_identDistrib` — if the common law of integer
  random variables is carried by `c + dℤ`, their `n`-th partial sum lies in `n c + dℤ` almost
  surely.
* `ProbabilityTheory.IdentDistrib.integral_indicator_setOf_norm_le_eq` — identically distributed
  variables have equal integrals after cutting off the values of norm greater than `R`.
* `ProbabilityTheory.IdentDistrib.average_eq` — identically distributed functions have the same
  average, for measures of any total mass.
* `ProbabilityTheory.IdentDistrib.integrableOn_preimage_iff` and
  `ProbabilityTheory.IdentDistrib.setIntegral_preimage_eq` — if `(f, Y)` and `(g, Y')` have the
  same joint law, then `f` and `g` have the same integrability and integrals over the events
  `{Y ∈ B}` and `{Y' ∈ B}`.
* `TauCeti.Probability.ae_eventually_le_natCast_of_identDistrib` — real variables with a common
  integrable law are almost surely eventually at most their index.
* `TauCeti.Probability.ae_eventually_forall_lt_norm_le_mul_of_identDistrib` — for variables with a
  common law of finite `p`-th absolute moment, if the prefix length is eventually at most the
  `p`-th power of a divergent scale, then almost surely, for every `ε > 0`, all norms over the
  prefix are eventually at most `ε` times that scale.
* `TauCeti.Probability.ae_tendsto_iSup_norm_div_of_identDistrib` — under the same hypotheses, the
  maximal norm over the prefix divided by that scale tends to zero almost surely.
* `TauCeti.Probability.ae_tendsto_div_add_one_of_identDistrib` — for real variables with a common
  law of finite `p`-th absolute moment and a normaliser with `n ≤ |a n| ^ p` eventually,
  `X n / a (n + 1)` tends to zero almost surely.
* `TauCeti.Probability.ae_tendsto_div_natCast_of_identDistrib` — for real variables with a common
  integrable law, `X n / n` tends to zero almost surely.
* `TauCeti.Probability.tendsto_measure_le_dist_of_identDistrib_of_ae_tendsto` — if `Y n` tends to
  a constant almost surely, then every family `X n` with the laws of the `Y n`, on any measure
  spaces, tends to that constant in probability.
* `TauCeti.Probability.tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi` — if
  functionals of finite coordinate blocks of one sample of `Measure.infinitePi μ` tend to a
  constant almost surely, then the same functionals of any variables with the product laws of
  those blocks tend to that constant in probability.
* `ProbabilityTheory.IdentDistrib.isNegInvariant_map` — the law of a random variable with the law
  of its negative is invariant under negation.
* `ProbabilityTheory.IdentDistrib.inv_two_le_measureReal_nonneg` — a real random variable with
  the law of its negative is nonnegative with probability at least `1 / 2`.
-/

public section

open MeasureTheory ProbabilityTheory

/-- Replacing either of two identically distributed variables by an almost everywhere equal one
keeps them identically distributed. -/
theorem ProbabilityTheory.IdentDistrib.congr {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {f f' : α → γ}
    {g g' : β → γ} (h : IdentDistrib f g μ ν) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[ν] g') :
    IdentDistrib f' g' μ ν :=
  ((IdentDistrib.of_ae_eq h.aemeasurable_fst hf).symm.trans h).trans
    (.of_ae_eq h.aemeasurable_snd hg)

/-- If two variables are identically distributed and the measure of the first space is finite, then
so is that of the second. -/
theorem ProbabilityTheory.IdentDistrib.isFiniteMeasure_snd {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure β}
    {f : α → γ} {g : β → γ} (h : IdentDistrib f g μ ν) : IsFiniteMeasure ν := by
  have : IsFiniteMeasure (ν.map g) := h.map_eq ▸ Measure.isFiniteMeasure_map μ f
  exact Measure.isFiniteMeasure_of_map h.aemeasurable_snd

namespace TauCeti.Probability

/-- **Random variables identically distributed with an almost surely constant one are almost surely
constant simultaneously.** If each `T i` of a countable family has the same law as `X`, and `X`
equals `c` almost surely, then almost surely all of the `T i` equal `c`. The family and `X` may live
on different measure spaces. -/
theorem ae_forall_eq_of_identDistrib {ι : Sort*} [Countable ι] {Ω Ω' Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} {Q : Measure Ω'} {T : ι → Ω → Z} {X : Ω' → Z}
    (hid : ∀ i, IdentDistrib (T i) X P Q) {c : Z} (h : X =ᵐ[Q] fun _ ↦ c) :
    ∀ᵐ ω ∂P, ∀ i, T i ω = c :=
  ae_all_iff.2 fun i ↦ (hid i).symm.ae_mem_snd (measurableSet_singleton c) h

/-- **Random variables identically distributed with one carried by a set all take values in it
simultaneously.** If each `T i` of a countable family has the same law as `X`, and the law of `X`
gives no mass to the complement of `S`, then almost surely all of the `T i` lie in `S`. The set
`S` need not be measurable, and the family and `X` may live on different measure spaces. -/
theorem ae_forall_mem_of_identDistrib {ι : Sort*} [Countable ι] {Ω Ω' Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Z]
    {P : Measure Ω} {Q : Measure Ω'} {T : ι → Ω → Z} {X : Ω' → Z}
    (hid : ∀ i, IdentDistrib (T i) X P Q) {S : Set Z} (hS : Q.map X Sᶜ = 0) :
    ∀ᵐ ω ∂P, ∀ i, T i ω ∈ S :=
  ae_all_iff.2 fun i ↦ ae_of_ae_map (hid i).aemeasurable_fst ((hid i).map_eq ▸ ae_iff.2 hS)

/-- If the integer random variables `X i` are identically distributed and the law of `X 0` is
carried by `c + dℤ`, then `X 0 + ⋯ + X (n - 1)` lies in `n c + dℤ` almost surely. -/
theorem ae_dvd_sum_range_sub_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c d : ℤ}
    (hc : ∀ᵐ k ∂P.map (X 0), d ∣ k - c) (n : ℕ) :
    ∀ᵐ ω ∂P, d ∣ ∑ i ∈ Finset.range n, X i ω - n * c := by
  filter_upwards [ae_forall_mem_of_identDistrib hident (S := {k | d ∣ k - c})
    (ae_iff.1 hc)] with ω hω
  rw [show ∑ i ∈ Finset.range n, X i ω - n * c = ∑ i ∈ Finset.range n, (X i ω - c) by
    simp [Finset.sum_sub_distrib]]
  exact Finset.dvd_sum fun i _ ↦ hω i

open Filter Set
open scoped ENNReal NNReal

/-- A sequence of real variables with a common integrable law is eventually bounded above
by the index almost surely. The variables may be dependent, and the reference law may be
represented on another measure space. -/
theorem ae_eventually_le_natCast_of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {Z : ℕ → Ω → ℝ} {Y : Ω' → ℝ} (hid : ∀ i, IdentDistrib (Z i) Y P Q)
    (hint : Integrable Y Q) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop, Z i ω ≤ (i : ℝ) := by
  have heq (i : ℕ) : P {ω | Z (i + 1) ω ∈ Ioi ((i + 1 : ℕ) : ℝ)} =
      Q {ω | Y ω ∈ Ioi ((i + 1 : ℕ) : ℝ)} :=
    (hid (i + 1)).measure_mem_eq measurableSet_Ioi
  have hfinite : (∑' i : ℕ, P {ω | Z (i + 1) ω ∈ Ioi ((i + 1 : ℕ) : ℝ)}) < ∞ := by
    simpa only [heq] using hint.tsum_measure_mem_Ioi_nat_succ_lt_top
  filter_upwards [ae_eventually_notMem hfinite.ne] with ω hω
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  exact hω.mono fun _ h ↦ not_lt.1 h

section PrefixMaxima

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω} {Q : Measure Ω'}
  {X : ℕ → Ω → E} {Y : Ω' → E}

/-- If the prefix length is at most the `p`-th power of a divergent scale, its maximal
absolute entry divided by that scale tends to zero almost surely. The variables may be
dependent and share a reference law on another space with finite `p`-th absolute moment.
The tail-summability and Borel–Cantelli argument follows Mathlib's
`ProbabilityTheory.strong_law_aux5`. -/
theorem ae_eventually_forall_lt_norm_le_mul_of_identDistrib
    (hX : ∀ i, IdentDistrib (X i) Y P Q) {p : ℝ≥0} (hY : MemLp Y p Q)
    {m : ℕ → ℕ} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hm : ∀ᶠ n in atTop, (m n : ℝ) ≤ s n ^ (p : ℝ)) :
    ∀ᵐ ω ∂P, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i < m n, ‖X i ω‖ ≤ ε * s n := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine .of_forall fun ω ε hε ↦ ?_
    filter_upwards [hm, (tendsto_atTop.1 hs) (‖X 0 ω‖ / ε)] with n hn hs' i hi
    have hm' : m n ≤ 1 := by
      exact_mod_cast (by simpa only [NNReal.coe_zero, Real.rpow_zero] using hn : (m n : ℝ) ≤ 1)
    have hi' : i = 0 := by omega
    rw [hi', mul_comm]
    exact (div_le_iff₀ hε).1 hs'
  have htail (δ : ℝ) (hδ : 0 ≤ δ) :
      ∀ᵐ ω ∂P, ∀ᶠ i in atTop, (‖X i ω‖ / δ) ^ (p : ℝ) ≤ (i : ℝ) := by
    let f (x : E) := (‖x‖ / δ) ^ (p : ℝ)
    have hf : Measurable f := by
      unfold f
      fun_prop
    have hint : Integrable (fun ω ↦ f (Y ω)) Q := by
      simp only [f, Real.div_rpow (norm_nonneg _) hδ]
      simpa only [ENNReal.coe_toReal] using
        (hY.integrable_norm_rpow (by exact_mod_cast hp) ENNReal.coe_ne_top).div_const
          (δ ^ (p : ℝ))
    exact ae_eventually_le_natCast_of_identDistrib (fun i ↦ (hX i).comp hf) hint
  filter_upwards [ae_all_iff.2 (fun k : ℕ ↦ htail (1 / (k + 1)) (by positivity))] with ω hω
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  let δ : ℝ := 1 / (k + 1)
  have hδ : 0 < δ := by positivity
  have hsmall (i : Fin N) : ∀ᶠ n in atTop, ‖X i ω‖ / δ ≤ s n :=
    (tendsto_atTop.1 hs) _
  filter_upwards [hm, (tendsto_atTop.1 hs) 0, eventually_all.2 hsmall] with n hn hs₀ hsmall' i hi
  have hle : ‖X i ω‖ / δ ≤ s n := by
    by_cases hiN : i < N
    · exact hsmall' ⟨i, hiN⟩
    · by_contra! h
      have hp' : 0 < (p : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hp
      exact (not_lt_of_ge ((hN i (by omega)).trans
        ((Nat.cast_le.2 hi.le).trans hn))) (Real.rpow_lt_rpow hs₀ h hp')
  exact ((div_le_iff₀ hδ).1 hle).trans (by
    rw [mul_comm (s n) δ]
    exact mul_le_mul_of_nonneg_right hk.le hs₀)

open scoped Topology in
/-- If variables have a common law of finite `p`-th absolute moment and the prefix length `m n` is
eventually at most the `p`-th power of a divergent scale `s n`, then the maximal norm over the
prefix divided by `s n` tends to `0` almost surely. The maximum over an empty prefix is `0`, and the
variables may be dependent. -/
theorem ae_tendsto_iSup_norm_div_of_identDistrib
    (hX : ∀ i, IdentDistrib (X i) Y P Q) {p : ℝ≥0} (hY : MemLp Y p Q)
    {m : ℕ → ℕ} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hm : ∀ᶠ n in atTop, (m n : ℝ) ≤ s n ^ (p : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (⨆ i : Fin (m n), ‖X i ω‖) / s n) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_forall_lt_norm_le_mul_of_identDistrib hX hY hs hm] with ω hω
  refine (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_).tendsto_div_nhds_zero
  filter_upwards [hω ε hε, hs.eventually_ge_atTop 0] with n hn hsn
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _), Real.norm_of_nonneg hsn]
  exact Real.iSup_le (fun i : Fin (m n) ↦ hn i i.isLt) (by positivity)

end PrefixMaxima

section NormalisedTerms

open scoped Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}

/-- For real variables with a common law with finite `p`-th moment and a normalising sequence `a`
with `n ≤ |a n| ^ p` eventually, almost surely `X n / a (n + 1)` tends to `0`. -/
theorem ae_tendsto_div_add_one_of_identDistrib (hX : ∀ i, IdentDistrib (X i) Y P Q)
    {p : ℝ≥0} (hY : MemLp Y p Q) {a : ℕ → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ |a n| ^ (p : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω / a (n + 1)) atTop (𝓝 0) := by
  have ha' : ∀ᶠ n in atTop, ((n + 1 : ℕ) : ℝ) ≤ |a (n + 1)| ^ (p : ℝ) :=
    (tendsto_add_atTop_nat 1).eventually ha
  have hs : Tendsto (fun n ↦ |a (n + 1)|) atTop atTop := by
    rcases eq_or_ne p 0 with rfl | hp
    · -- For `p = 0` the growth condition `n + 1 ≤ 1` fails eventually.
      obtain ⟨n, hn⟩ := (ha'.and (eventually_ge_atTop 1)).exists
      have := hn.1
      norm_num at this
      omega
    have hp' : (0 : ℝ) < p := by positivity
    refine tendsto_atTop_mono' atTop ?_ (((tendsto_rpow_atTop (inv_pos.2 hp')).comp
      tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    filter_upwards [ha'] with n hn
    rw [Function.comp_apply, Function.comp_apply,
      ← Real.rpow_rpow_inv (abs_nonneg (a (n + 1))) hp'.ne']
    exact Real.rpow_le_rpow (by positivity) hn (by positivity)
  filter_upwards [ae_eventually_forall_lt_norm_le_mul_of_identDistrib hX hY hs ha'] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hω (ε / 2) (by positivity)] with n hn
  have hXn := hn n (Nat.lt_succ_self n)
  rw [Real.norm_eq_abs] at hXn
  rw [Real.dist_eq, sub_zero, abs_div]
  rcases eq_or_ne (a (n + 1)) 0 with h0 | h0
  · simp [h0, hε]
  rw [div_lt_iff₀ (abs_pos.2 h0)]
  exact hXn.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.2 h0))

/-- For real variables with a common integrable law, `X n / n` tends to `0` almost surely. The
variables may be dependent, and the reference law may be represented on another measure
space. -/
theorem ae_tendsto_div_natCast_of_identDistrib (hid : ∀ i, IdentDistrib (X i) Y P Q)
    (hint : Integrable Y Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω / n) atTop (𝓝 0) := by
  have h := ae_tendsto_div_add_one_of_identDistrib (p := 1) (a := fun n : ℕ ↦ (n : ℝ)) hid
    (memLp_one_iff_integrable.2 hint) (.of_forall fun n ↦ by simp)
  filter_upwards [h] with ω hω
  -- `X n / n = X n / (n + 1) * (1 + 1 / n)` for `n ≥ 1`, and `1 + 1 / n → 1`.
  have hratio : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmul := hω.mul hratio
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  push_cast
  field_simp

end NormalisedTerms

section ConvergenceInProbability

open scoped Topology

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsFiniteMeasure Q]
  {X : ∀ n, Ω n → E} {Y : ℕ → Ω' → E}

/-- **Convergence in probability to a constant through a coupling.** If `Y n` tends to `c`
almost surely and each `X n` has the law of `Y n`, then `X n` tends to `c` in probability: for
every `ε > 0`, the probability that `X n` is at distance at least `ε` from `c` tends to `0`. Each
`X n` may live on its own measure space, with no joint law across `n`. -/
theorem tendsto_measure_le_dist_of_identDistrib_of_ae_tendsto
    (hXY : ∀ n, IdentDistrib (X n) (Y n) (P n) Q) {c : E}
    (h : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Y n ω) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ dist (X n ω) c}) atTop (𝓝 0) := by
  have hS : MeasurableSet {x : E | ε ≤ dist x c} :=
    measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable
  have heq (n : ℕ) : P n {ω | ε ≤ dist (X n ω) c} = Q {ω | ε ≤ dist (Y n ω) c} :=
    (hXY n).measure_mem_eq hS
  simp_rw [heq]
  exact tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae_of_measurable_edist
    (g := fun _ ↦ c) (fun n ↦ measurable_edist_left.comp_aemeasurable (hXY n).aemeasurable_snd)
    h) ε hε

/-- **Convergence in probability through an infinite product coupling.** Let `ω` have the
product law `Measure.infinitePi μ`, and read the finitely many coordinates `ω (f n i)` along
injective maps `f n : ι n → κ`. If functionals `F n` of these coordinates tend to `c` almost
surely, then `F n (G n)` tends to `c` in probability for any `G n` with the product law
`Measure.pi fun i ↦ μ (f n i)`. Each `G n` may live on its own measure space, with no joint law
across `n`. -/
theorem tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi {κ : Type*}
    {α : κ → Type*} [∀ k, MeasurableSpace (α k)] {μ : ∀ k, Measure (α k)}
    [∀ k, IsProbabilityMeasure (μ k)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {f : ∀ n, ι n → κ}
    (hf : ∀ n, Function.Injective (f n)) {G : ∀ n, Ω n → ∀ i, α (f n i)}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun i ↦ μ (f n i)) (P n))
    {F : ∀ n, (∀ i, α (f n i)) → E} (hF : ∀ n, AEMeasurable (F n) (Measure.pi fun i ↦ μ (f n i)))
    {c : E}
    (h : ∀ᵐ ω ∂Measure.infinitePi μ, Tendsto (fun n ↦ F n fun i ↦ ω (f n i)) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ dist (F n (G n ω)) c}) atTop (𝓝 0) := by
  refine tendsto_measure_le_dist_of_identDistrib_of_ae_tendsto (fun n ↦ ?_) h hε
  -- The coordinates read along `f n` have the same law as `G n`.
  have hf' := measurePreserving_infinitePi_comp_of_injective μ (hf n)
  have hid : IdentDistrib (G n) (fun (ω : ∀ k, α k) i ↦ ω (f n i)) (P n)
      (Measure.infinitePi μ) :=
    ⟨(hG n).aemeasurable, hf'.measurable.aemeasurable,
      by rw [(hG n).map_eq, hf'.map_eq, Measure.infinitePi_eq_pi]⟩
  exact hid.comp_of_aemeasurable ((hG n).map_eq ▸ hF n)

end ConvergenceInProbability

end TauCeti.Probability

namespace ProbabilityTheory.IdentDistrib

/-- A common joint law gives identically distributed finite subsums. A.e. strong measurability
of the selected coordinates of the first family suffices, even when addition is not jointly
measurable on the ambient space. -/
theorem finsetSum {Ω Ω' ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [AddCommMonoid E] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {ν : Measure Ω'}
    {X : Ω → ι → E} {Y : Ω' → ι → E} (h : IdentDistrib X Y μ ν) (s : Finset ι)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (fun ω ↦ X ω i) μ) :
    IdentDistrib (fun ω ↦ ∑ i ∈ s, X ω i) (fun ω ↦ ∑ i ∈ s, Y ω i) μ ν := by
  have hcoord (i : ι) (hi : i ∈ s) :
      AEStronglyMeasurable (fun z : ι → E ↦ z i) (μ.map X) :=
    (((hasLaw_map h.aemeasurable_fst).identDistrib HasLaw.id).comp
      (measurable_pi_apply i)).aestronglyMeasurable_snd (hX i hi)
  exact h.comp_of_aemeasurable (Finset.aestronglyMeasurable_fun_sum s hcoord).aemeasurable

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure α} {ν : Measure β} {f : α → E} {g : β → E}

/-- Identically distributed variables have equal integrals after cutting off the values of
norm greater than `R`. -/
theorem integral_indicator_setOf_norm_le_eq (h : IdentDistrib f g μ ν) (R : ℝ) :
    ∫ x, {x | ‖f x‖ ≤ R}.indicator f x ∂μ = ∫ x, {x | ‖g x‖ ≤ R}.indicator g x ∂ν := by
  simpa only [Function.comp_def, Set.indicator_apply, Set.mem_ofPred_eq, id_eq] using
    (h.comp (measurable_id.indicator_setOf_norm_le R)).integral_eq

end ProbabilityTheory.IdentDistrib

/-! ### Restriction to events determined by a second variable

If `(f, Y)` and `(g, Y')` have the same joint law, then restricting `f` to an event `{Y ∈ B}` and
`g` to `{Y' ∈ B}` keeps them identically distributed. Their integrability and integrals over these
events therefore agree; this is how equality of joint laws transfers conditional expectations given
`Y`. -/

namespace ProbabilityTheory.IdentDistrib

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] {μ : Measure α} {ν : Measure β} {f : α → γ} {g : β → γ}
  {Y : α → δ} {Y' : β → δ}

/-- If `(f, Y)` and `(g, Y')` are identically distributed, then so are the restrictions of `f` to
`{Y ∈ B}` and of `g` to `{Y' ∈ B}`, extended by zero. -/
theorem indicator_preimage [Zero γ]
    (h : IdentDistrib (fun x ↦ (f x, Y x)) (fun x ↦ (g x, Y' x)) μ ν) {B : Set δ}
    (hB : MeasurableSet B) :
    IdentDistrib ((Y ⁻¹' B).indicator f) ((Y' ⁻¹' B).indicator g) μ ν :=
  h.comp (u := (Prod.snd ⁻¹' B).indicator Prod.fst)
    (measurable_fst.indicator (measurable_snd hB))

/-- If `(f, Y)` and `(g, Y')` are identically distributed, then `f` is integrable on `{Y ∈ B}`
exactly when `g` is integrable on `{Y' ∈ B}`. -/
theorem integrableOn_preimage_iff [NormedAddCommGroup γ] [BorelSpace γ]
    (h : IdentDistrib (fun x ↦ (f x, Y x)) (fun x ↦ (g x, Y' x)) μ ν) {B : Set δ}
    (hB : MeasurableSet B) :
    IntegrableOn f (Y ⁻¹' B) μ ↔ IntegrableOn g (Y' ⁻¹' B) ν := by
  rw [← integrable_indicator_iff₀ (h.aemeasurable_fst.snd.nullMeasurable hB),
    ← integrable_indicator_iff₀ (h.aemeasurable_snd.snd.nullMeasurable hB)]
  exact (h.indicator_preimage hB).integrable_iff

/-- If `(f, Y)` and `(g, Y')` are identically distributed, then the integral of `f` over
`{Y ∈ B}` equals the integral of `g` over `{Y' ∈ B}`. -/
theorem setIntegral_preimage_eq [NormedAddCommGroup γ] [NormedSpace ℝ γ] [BorelSpace γ]
    (h : IdentDistrib (fun x ↦ (f x, Y x)) (fun x ↦ (g x, Y' x)) μ ν) {B : Set δ}
    (hB : MeasurableSet B) :
    ∫ x in Y ⁻¹' B, f x ∂μ = ∫ x in Y' ⁻¹' B, g x ∂ν := by
  rw [← integral_indicator₀ (h.aemeasurable_fst.snd.nullMeasurable hB),
    ← integral_indicator₀ (h.aemeasurable_snd.snd.nullMeasurable hB)]
  exact (h.indicator_preimage hB).integral_eq

/-- Identically distributed functions have the same average, for measures of any total mass. -/
theorem average_eq {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {f : X → F} {g : Y → F} (h : IdentDistrib f g μ ν) : ⨍ x, f x ∂μ = ⨍ y, g y ∂ν := by
  have huniv : μ Set.univ = ν Set.univ := by simpa using h.measure_mem_eq MeasurableSet.univ
  rw [MeasureTheory.average_eq, MeasureTheory.average_eq, h.integral_eq, measureReal_def,
    measureReal_def, huniv]

end ProbabilityTheory.IdentDistrib

/-! ### Symmetric random variables -/

namespace ProbabilityTheory.IdentDistrib

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The law of a random variable with the law of its negative is invariant under negation. -/
theorem isNegInvariant_map {E : Type*} [MeasurableSpace E] [Neg E] [MeasurableNeg E] {f : α → E}
    (h : IdentDistrib (fun x ↦ -f x) f μ μ) : (μ.map f).IsNegInvariant := ⟨by
  rw [Measure.neg_def, measurable_neg.aemeasurable.map_map_of_aemeasurable h.aemeasurable_snd]
  exact h.map_eq⟩

/-- A real random variable with the law of its negative is nonnegative with probability at least
`1 / 2`. This is the `Set.Ici 0` half of `0` being a median of its law; the other half,
`2⁻¹ ≤ μ.real {x | f x ≤ 0}`, follows by applying it to `-f`. -/
theorem inv_two_le_measureReal_nonneg [IsProbabilityMeasure μ] {f : α → ℝ}
    (h : IdentDistrib (fun x ↦ -f x) f μ μ) : 2⁻¹ ≤ μ.real {x | 0 ≤ f x} := by
  have := h.isNegInvariant_map
  have key := ENNReal.toReal_mono (measure_ne_top _ _) (μ.map f).inv_two_le_measure_Ici_zero
  rwa [← measureReal_def,
    map_measureReal_apply_of_aemeasurable h.aemeasurable_snd measurableSet_Ici, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at key

end ProbabilityTheory.IdentDistrib
