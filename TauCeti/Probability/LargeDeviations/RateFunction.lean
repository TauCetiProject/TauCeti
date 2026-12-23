/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.LargeDeviations.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Topology.Instances.EReal

/-!
# The rate function of a large deviation principle

Along a nontrivial filter, a large deviation principle at a given inverse speed determines its rate
function: in a regular space two lower semicontinuous rate functions for the same family of
measures at the same inverse speed coincide. For measures that eventually have total mass `1`,
along a nontrivial filter, the rate function has infimum `0`, and a good rate function vanishes
somewhere. On a set whose interior and closure carry the same infimum of the rate function, the
two bounds of the principle meet, so the normalized logarithms of its measures converge.

If the infimum of the rate function over a closed set `F` exceeds a real number `c`, the measure
of `F` is eventually at most `exp (-c / ε i)`. If that infimum is positive and the inverse speed
tends to `0`, the measures of `F` tend to `0`. Neither statement needs a good rate function. A
good rate function is bounded away from `0` on the complement of any open set containing all of
its zeros, so that complement has measure eventually at most `exp (-c / ε i)` for some `c > 0`, and
measure tending to `0` if the inverse speed tends to `0`: the measures concentrate on the zero
set. This is how a large deviation principle with a rate function having a unique zero yields a law
of large numbers, for example convergence of empirical spectral measures to an equilibrium measure.
If moreover `exp (-c / ε n)` is summable for every `c > 0`, the Borel–Cantelli lemma upgrades this
to almost sure convergence, for random elements with these laws on one probability space and any
joint law.

At `s = univ` the two bounds always meet, so the normalized logarithms of the total masses tend
to `-inf I`. If masses `c i` have normalized logarithms tending to a real `κ`, the rescaled
measures `c i • μ i` satisfy the principle with the rate function `I - κ`. When `I` is finite
somewhere this applies to the inverse total masses, with `κ = inf I`: the normalized measures
`(μ i univ)⁻¹ • μ i`, eventually probability measures, satisfy the principle with the rate
function `I - inf I`. This is how a principle for unnormalized measures, such as Gibbs measures
before division by their partition functions, gives one for the normalized laws.

In a pseudo-emetric space, the infimum of a good rate function over the closed `δ`-thickening of a
closed set `F` increases to its infimum over `F` as `δ` decreases to `0`. This lets an upper bound
on a thickening of `F`, as produced by exponentially equivalent families, pass to `F` itself.

## Main results

* `TauCeti.Probability.HasLDP.unique`: in a regular space, along a nontrivial filter, the rate
  function at a fixed inverse speed is unique.
* `TauCeti.Probability.HasLDP.iInf_eq_zero`: for measures that eventually have total mass `1`,
  along a nontrivial filter, the rate function has infimum `0`.
* `TauCeti.Probability.HasLDP.exists_eq_zero`: for measures that eventually have total mass `1`,
  along a nontrivial filter, a good rate function has a zero.
* `TauCeti.Probability.HasLDP.tendsto_log_measure`: on a set whose interior and closure carry the
  same infimum of the rate function, `ε i * log (μ i s)` converges to `-inf_s I`.
* `TauCeti.Probability.HasLDP.eventually_measure_le_of_lt_biInf`: if a real `c` is below the
  infimum of the rate function over a closed set `F`, then `μ i F` is eventually at most
  `exp (-c / ε i)`.
* `TauCeti.Probability.HasLDP.tendsto_measure_of_biInf_pos`: if that infimum is positive and the
  inverse speed tends to `0`, the measures of `F` tend to `0`.
* `TauCeti.Probability.HasLDP.exists_eventually_measure_compl_le`: for a good rate function, the
  measure off an open neighbourhood of the zero set is eventually at most `exp (-c / ε i)` for
  some `c > 0`.
* `TauCeti.Probability.HasLDP.tendsto_measure_compl`: if moreover the inverse speed tends to `0`,
  the measures of the complement of such a neighbourhood tend to `0`.
* `TauCeti.Probability.HasLDP.ae_tendsto_of_hasLaw`: if the good rate function has a unique zero
  and `exp (-c / ε n)` is summable for every `c > 0`, random elements with the laws `μ n`
  converge almost surely to that zero.
* `TauCeti.Probability.HasLDP.tendsto_log_measure_univ`: the normalized logarithms of the total
  masses tend to `-inf I`.
* `TauCeti.Probability.HasLDP.eventually_measure_univ_lt_top`,
  `TauCeti.Probability.HasLDP.eventually_measure_univ_pos`: the measures are eventually finite,
  and eventually nonzero when `I` is finite somewhere.
* `TauCeti.Probability.HasLDP.eventually_isProbabilityMeasure_inv_smul`: when `I` is finite
  somewhere, the normalized measures are eventually probability measures.
* `TauCeti.Probability.HasLDP.smul`: rescaling the measures by masses whose normalized logarithms
  tend to `κ` shifts the rate function by `-κ`.
* `TauCeti.Probability.HasLDP.normalize`: the normalized measures satisfy the principle with the
  rate function `I - inf I`.
* `TauCeti.Probability.IsGoodRateFunction.biSup_biInf_cthickening`: the infima of a good rate
  function over the closed thickenings of a closed set increase to its infimum over the set.
* `TauCeti.Probability.IsGoodRateFunction.exists_neg_coe_biInf_cthickening_lt`: every strict upper
  bound for `-inf_F I` is still a strict upper bound for `-inf I` over some closed thickening
  of `F`.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), §1.2 (including (1.2.5)–(1.2.6)), (2.2.8), Lemma 4.1.4 and Lemma 4.1.6.
-/

public section

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι X : Type*}

section LDP

variable [TopologicalSpace X] [MeasurableSpace X]
  {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I J : X → ℝ≥0∞}

/-- In a regular space, a rate function of one large deviation principle bounds that of another
for the same family from below. -/
private theorem HasLDP.le_of_hasLDP [RegularSpace X] [l.NeBot] (hI : HasLDP l ε μ I)
    (hJ : HasLDP l ε μ J) (x : X) : J x ≤ I x := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  -- A closed neighbourhood of `x` on which `J > a`.
  obtain ⟨C, hCx, hCc, hCJ⟩ := exists_mem_nhds_isClosed_subset
    ((hJ.lowerSemicontinuous.isOpen_preimage a).mem_nhds ha)
  have hrate : -(I x : EReal) ≤ -((⨅ y ∈ C, J y : ℝ≥0∞) : EReal) :=
    calc -(I x : EReal)
        ≤ -((⨅ y ∈ interior C, I y : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.2 <| EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
            biInf_le _ (mem_interior_iff_mem_nhds.2 hCx)
      _ ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i (interior C))) l :=
          hI.lower_bound _ isOpen_interior
      _ ≤ limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i C)) l :=
          (ENNReal.liminf_coe_mul_log_mono (.of_forall fun i => measure_mono interior_subset)).trans
            liminf_le_limsup
      _ ≤ _ := hJ.upper_bound _ hCc
  exact (le_iInf₂ fun y hy => (Set.mem_Ioi.1 (Set.mem_preimage.1 (hCJ hy))).le).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.1 (EReal.neg_le_neg_iff.1 hrate))

/-- **Uniqueness of the rate function.** In a regular space, a family of measures along a
nontrivial filter satisfies a large deviation principle at a given inverse speed with at most one
rate function. -/
theorem HasLDP.unique [RegularSpace X] [l.NeBot] (hI : HasLDP l ε μ I) (hJ : HasLDP l ε μ J) :
    I = J :=
  funext fun x => le_antisymm (hJ.le_of_hasLDP hI x) (hI.le_of_hasLDP hJ x)

/-- **Normalization of the rate function.** For measures that eventually have total mass `1`
along a nontrivial filter, the rate function of a large deviation principle has infimum `0`. -/
theorem HasLDP.iInf_eq_zero [l.NeBot] (h : HasLDP l ε μ I) (hμ : ∀ᶠ i in l, μ i univ = 1) :
    ⨅ x, I x = 0 := by
  -- The whole space has rate `0`.
  have hlim : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i univ)) l = 0 := by
    refine (limsup_congr ?_).trans (limsup_const (0 : EReal))
    filter_upwards [hμ] with i hi
    simp [hi]
  have hinf : ((⨅ x ∈ (univ : Set X), I x : ℝ≥0∞) : EReal) ≤ 0 := by
    simpa [hlim] using h.upper_bound univ isClosed_univ
  simpa using le_antisymm hinf (EReal.coe_ennreal_nonneg _)

/-- For measures that eventually have total mass `1` along a nontrivial filter, a good rate
function of a large deviation principle has a zero. -/
theorem HasLDP.exists_eq_zero [l.NeBot] (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I)
    (hμ : ∀ᶠ i in l, μ i univ = 1) : ∃ x, I x = 0 := by
  have hzero : ⨅ x ∈ (univ : Set X), I x = 0 := by simpa using h.iInf_eq_zero hμ
  have hne : (univ : Set X).Nonempty := Set.ne_empty_iff_nonempty.1 fun he =>
    ENNReal.zero_ne_top (by simpa only [he, iInf_emptyset] using hzero.symm)
  obtain ⟨x, -, hx⟩ := hI.exists_eq_biInf isClosed_univ hne
  exact ⟨x, hx.trans hzero⟩

/-- **The limit on continuity sets.** If the infima of the rate function over the interior and
over the closure of a set `s` agree, then `ε i * log (μ i s)` tends to `-inf_s I`. The set `s`
need not be measurable: `μ i s` is then its outer measure. -/
theorem HasLDP.tendsto_log_measure (h : HasLDP l ε μ I) {s : Set X}
    (hs : ⨅ x ∈ interior s, I x = ⨅ x ∈ closure s, I x) :
    Tendsto (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i s)) l
      (𝓝 (-((⨅ x ∈ s, I x : ℝ≥0∞) : EReal))) := by
  -- The infimum over `s` lies between the infima over the closure and over the interior.
  have hint : ⨅ x ∈ interior s, I x = ⨅ x ∈ s, I x :=
    le_antisymm (hs.trans_le (biInf_mono subset_closure)) (biInf_mono interior_subset)
  have hcl : ⨅ x ∈ closure s, I x = ⨅ x ∈ s, I x := hs.symm.trans hint
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [← hint]
    exact (h.lower_bound _ isOpen_interior).trans
      (ENNReal.liminf_coe_mul_log_mono (.of_forall fun i => measure_mono interior_subset))
  · rw [← hcl]
    exact (ENNReal.limsup_coe_mul_log_mono
      (.of_forall fun i => measure_mono subset_closure)).trans (h.upper_bound _ isClosed_closure)

/-- **Exponential decay on a closed set.** If a real number `c` is below the infimum of the rate
function over a closed set `F`, the measure of `F` is eventually at most `exp (-c / ε i)`. The
threshold `c` may be negative. No goodness of the rate function is needed. -/
theorem HasLDP.eventually_measure_le_of_lt_biInf (h : HasLDP l ε μ I) {F : Set X}
    (hF : IsClosed F) {c : ℝ} (hc : (c : EReal) < ((⨅ x ∈ F, I x : ℝ≥0∞) : EReal)) :
    ∀ᶠ i in l, μ i F ≤ ENNReal.ofReal (Real.exp (-c / ε i)) :=
  ENNReal.eventually_le_ofReal_exp_div_of_limsup_lt
    ((h.upper_bound _ hF).trans_lt (by rwa [EReal.coe_neg, EReal.neg_lt_neg_iff]))
    h.eventually_pos

/-- At an inverse speed tending to `0`, the measures of a closed set over which the rate function
has a positive infimum tend to `0`. No goodness of the rate function is needed. -/
theorem HasLDP.tendsto_measure_of_biInf_pos (h : HasLDP l ε μ I) (hε : Tendsto ε l (𝓝 0))
    {F : Set X} (hF : IsClosed F) (hpos : 0 < ⨅ x ∈ F, I x) :
    Tendsto (fun i => μ i F) l (𝓝 0) :=
  ENNReal.tendsto_zero_of_limsup_coe_mul_log_lt_zero hε <| (h.upper_bound F hF).trans_lt <| by
    rw [EReal.neg_lt_comm, neg_zero]
    exact EReal.coe_ennreal_pos.2 hpos

/-- **Exponential concentration on the zeros of the rate function.** For a large deviation
principle with a good rate function, the measure of the complement of an open set containing
every zero of the rate function is eventually at most `exp (-c / ε i)`, for some `c > 0`. -/
theorem HasLDP.exists_eventually_measure_compl_le (h : HasLDP l ε μ I)
    (hI : IsGoodRateFunction I) {U : Set X} (hU : IsOpen U) (hzero : ∀ x, I x = 0 → x ∈ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, μ i Uᶜ ≤ ENNReal.ofReal (Real.exp (-c / ε i)) := by
  -- The rate is bounded away from `0` on the closed set `Uᶜ`.
  obtain ⟨c, hc0, hc⟩ := EReal.exists_between_coe_real <| EReal.coe_ennreal_pos.2 <|
    hI.biInf_pos hU.isClosed_compl fun x hx h0 => (Set.mem_compl_iff U x).1 hx (hzero x h0)
  exact ⟨c, EReal.coe_pos.1 hc0, h.eventually_measure_le_of_lt_biInf hU.isClosed_compl hc⟩

/-- For a large deviation principle with a good rate function at an inverse speed tending to `0`,
the measures of the complement of an open set containing every zero of the rate function tend
to `0`. -/
theorem HasLDP.tendsto_measure_compl (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I)
    (hε : Tendsto ε l (𝓝 0)) {U : Set X} (hU : IsOpen U) (hzero : ∀ x, I x = 0 → x ∈ U) :
    Tendsto (fun i => μ i Uᶜ) l (𝓝 0) :=
  h.tendsto_measure_of_biInf_pos hε hU.isClosed_compl
    (hI.biInf_pos hU.isClosed_compl fun x hx h0 => (Set.mem_compl_iff U x).1 hx (hzero x h0))

/-- **Almost sure convergence from a large deviation principle.** Let the laws `μ n` of random
elements `Y n` satisfy a large deviation principle with a good rate function whose only zero is
`x₀`, at an inverse speed `ε` for which `exp (-c / ε n)` is summable for every `c > 0`. If `x₀` has
a countable neighbourhood basis, then `Y n → x₀` almost surely, whatever the joint law of the
`Y n`: each basic neighbourhood is eventually left with probability at most `exp (-c / ε n)`, so the
Borel–Cantelli lemma applies to each of them. -/
theorem HasLDP.ae_tendsto_of_hasLaw {ε : ℕ → ℝ≥0} {μ : ℕ → Measure X}
    (h : HasLDP atTop ε μ I) (hI : IsGoodRateFunction I) {x₀ : X} [(𝓝 x₀).IsCountablyGenerated]
    (hzero : ∀ x, I x = 0 → x = x₀)
    (hε : ∀ c : ℝ, 0 < c → Summable fun n => Real.exp (-c / ε n)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → X}
    (hY : ∀ n, ProbabilityTheory.HasLaw (Y n) (μ n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 x₀) := by
  obtain ⟨u, hu⟩ := (𝓝 x₀).exists_antitone_basis
  -- Each basic neighbourhood is eventually never left, by the Borel–Cantelli lemma.
  have hk (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y n ω ∉ (interior (u k))ᶜ := by
    obtain ⟨c, hc, hle⟩ := h.exists_eventually_measure_compl_le hI isOpen_interior
      fun x hx => by rw [hzero x hx]; exact mem_interior_iff_mem_nhds.2 (hu.mem k)
    refine TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
      (s := fun n => Y n ⁻¹' (interior (u k))ᶜ) (hε c hc).tsum_ofReal_lt_top
      (hle.mono fun n hn => le_trans ?_ hn)
    rw [← (hY n).map_eq]
    exact Measure.le_map_apply (hY n).aemeasurable _
  filter_upwards [ae_all_iff.2 hk] with ω hω
  exact hu.tendsto_right_iff.2 fun k _ => (hω k).mono fun n hn => interior_subset (not_not.1 hn)

/-- **Total mass.** Under a large deviation principle the normalized logarithms of the total
masses converge to `-inf I`. This is the limit on the continuity set `univ`, which needs neither
an inverse speed tending to `0` nor a good rate function. -/
theorem HasLDP.tendsto_log_measure_univ (h : HasLDP l ε μ I) :
    Tendsto (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i univ)) l
      (𝓝 (-((⨅ x, I x : ℝ≥0∞) : EReal))) := by
  simpa using h.tendsto_log_measure (s := univ) (by simp)

/-- Under a large deviation principle the measures are eventually finite: by the upper bound on
`univ`, their total masses are eventually at most `exp (1 / ε i)`. -/
theorem HasLDP.eventually_measure_univ_lt_top (h : HasLDP l ε μ I) :
    ∀ᶠ i in l, μ i univ < ∞ :=
  (h.eventually_measure_le_of_lt_biInf isClosed_univ (c := -1)
    ((EReal.coe_lt_coe_iff.2 neg_one_lt_zero).trans_le (EReal.coe_ennreal_nonneg _))).mono
    fun _ hi => hi.trans_lt ENNReal.ofReal_lt_top

/-- Under a large deviation principle whose rate function is finite somewhere, the measures are
eventually nonzero: by the lower bound on `univ`, the normalized logarithms of their total masses
have `liminf` at least `-inf I > ⊥`. -/
theorem HasLDP.eventually_measure_univ_pos (h : HasLDP l ε μ I) (hI : ⨅ x, I x ≠ ∞) :
    ∀ᶠ i in l, 0 < μ i univ :=
  ENNReal.eventually_pos_of_bot_lt_liminf_coe_mul_log
    ((by rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_neg]; exact EReal.bot_lt_coe _ :
      ⊥ < -((⨅ x, I x : ℝ≥0∞) : EReal)).trans_le (by simpa using h.lower_bound univ isOpen_univ))
    h.eventually_pos

/-- Under a large deviation principle whose rate function is finite somewhere, the normalized
measures `(μ i univ)⁻¹ • μ i` are eventually probability measures. -/
theorem HasLDP.eventually_isProbabilityMeasure_inv_smul (h : HasLDP l ε μ I)
    (hI : ⨅ x, I x ≠ ∞) : ∀ᶠ i in l, IsProbabilityMeasure ((μ i univ)⁻¹ • μ i) := by
  filter_upwards [h.eventually_measure_univ_lt_top, h.eventually_measure_univ_pos hI]
    with i htop hpos
  have : IsFiniteMeasure (μ i) := ⟨htop⟩
  have : NeZero (μ i) := ⟨Measure.measure_univ_pos.1 hpos⟩
  infer_instance

/-- **Scaling a large deviation principle.** Let `μ` satisfy a large deviation principle with rate
function `I`, and let the masses `c i` have normalized logarithms `ε i * log (c i)` converging to a
real number `κ`. Then the measures `c i • μ i` satisfy the principle with the rate function `J`
given by `J = I - κ` in `EReal`. With `κ = -k` this is the shift `I + k`, and with `c i` the
inverse total masses it is the normalization `TauCeti.Probability.HasLDP.normalize`.

The masses need not be assumed finite or nonzero: the limit `κ` forces both eventually. A rate
function `J` as required exists exactly when `κ ≤ I`. -/
theorem HasLDP.smul (h : HasLDP l ε μ I) {c : ι → ℝ≥0∞} {κ : ℝ}
    (hc : Tendsto (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (c i)) l (𝓝 κ))
    (hJ : ∀ x, (J x : EReal) = I x - κ) :
    HasLDP l ε (fun i => c i • μ i) J := by
  -- The normalized logarithm of `c i • μ i` is that of `μ i` plus that of `c i`.
  have hlog (s : Set X) : (fun i => ((ε i : ℝ) : EReal) * ENNReal.log ((c i • μ i) s)) =
      (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i s)) +
        fun i => ((ε i : ℝ) : EReal) * ENNReal.log (c i) := by
    ext i
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.log_mul_add, Pi.add_apply,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (ε i).coe_nonneg)
        (EReal.coe_ne_top _), add_comm]
  -- Shifting the rate function by `-κ` shifts the negated infima by `κ`.
  have hinf (s : Set X) :
      -((⨅ x ∈ s, J x : ℝ≥0∞) : EReal) = -((⨅ x ∈ s, I x : ℝ≥0∞) : EReal) + κ := by
    simp only [EReal.coe_ennreal_iInf, hJ, EReal.iInf_sub_coe]
    exact EReal.neg_sub (.inr (EReal.coe_ne_bot κ)) (.inr (EReal.coe_ne_top κ))
  -- `J` is the positive part of the lower semicontinuous function `I + (-κ)` in `EReal`.
  have hJeq : J = fun x => ((I x : EReal) + ((-κ : ℝ) : EReal)).toENNReal := by
    ext x
    rw [EReal.coe_neg, ← sub_eq_add_neg, ← hJ, EReal.toENNReal_coe]
  refine ⟨hJeq ▸ EReal.continuous_toENNReal.comp_lowerSemicontinuous
    ((continuous_coe_ennreal_ereal.comp_lowerSemicontinuous h.lowerSemicontinuous
      fun _ _ => EReal.coe_ennreal_le_coe_ennreal_iff.2).add' lowerSemicontinuous_const
      fun x => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
    fun _ _ => EReal.toENNReal_le_toENNReal, fun G hG => ?_, fun F hF => ?_⟩
  · rw [hlog, EReal.liminf_add_of_right_tendsto hc (.inr (EReal.coe_ne_top κ))
      (.inr (EReal.coe_ne_bot κ)), hinf]
    exact add_le_add (h.lower_bound G hG) le_rfl
  · rw [hlog, EReal.limsup_add_of_right_tendsto hc (.inr (EReal.coe_ne_top κ))
      (.inr (EReal.coe_ne_bot κ)), hinf]
    exact add_le_add (h.upper_bound F hF) le_rfl

/-- **Normalization of a large deviation principle.** If the rate function `I` of a large
deviation principle is finite somewhere, the normalized measures `(μ i univ)⁻¹ • μ i` satisfy the
principle with the rate function `I - inf I`. The normalized measures are eventually probability
measures by `TauCeti.Probability.HasLDP.eventually_isProbabilityMeasure_inv_smul`. -/
theorem HasLDP.normalize (h : HasLDP l ε μ I) (hI : ⨅ x, I x ≠ ∞) :
    HasLDP l ε (fun i => (μ i univ)⁻¹ • μ i) fun x => I x - ⨅ y, I y := by
  refine h.smul (κ := (⨅ x, I x).toReal) ?_ fun x => ?_
  · -- The normalized logarithm of `(μ i univ)⁻¹` is minus that of `μ i univ`.
    simpa only [Function.comp_def, ENNReal.log_inv, mul_neg, neg_neg,
      EReal.coe_ennreal_toReal hI] using
      (continuous_neg.tendsto _).comp h.tendsto_log_measure_univ
  · rw [EReal.coe_ennreal_toReal hI]
    exact ENNReal.toEReal_sub hI (iInf_le _ x)

end LDP

section Thickening

open Metric

variable [PseudoEMetricSpace X] {I : X → ℝ≥0∞}

/-- For a good rate function `I` and a closed set `F`, the infimum of `I` over the closed
`δ`-thickening of `F` increases to the infimum of `I` over `F` as `δ` decreases to `0`. -/
theorem IsGoodRateFunction.biSup_biInf_cthickening (hI : IsGoodRateFunction I)
    {F : Set X} (hF : IsClosed F) :
    ⨆ δ > (0 : ℝ), ⨅ x ∈ cthickening δ F, I x = ⨅ x ∈ F, I x := by
  refine le_antisymm (iSup₂_le fun δ _ => biInf_mono fun x hx => self_subset_cthickening F hx)
    (le_of_forall_lt fun c hc => ?_)
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  -- The compact sublevel set `{I ≤ c'}` misses `F`, so it misses a thickening of `F`.
  have hdisj : Disjoint {x | I x ≤ c'} F :=
    Set.disjoint_left.2 fun x hx hxF => (hc'.trans_le (biInf_le _ hxF)).not_ge (Set.mem_ofPred.1 hx)
  obtain ⟨δ, hδ, hδdisj⟩ :=
    hdisj.exists_cthickenings (hI.isCompact_sublevel c' (ne_top_of_lt hc')) hF
  refine hcc'.trans_le (le_iSup₂_of_le δ hδ (le_iInf₂ fun x hx => ?_))
  by_contra! hlt
  exact Set.disjoint_left.1 hδdisj (self_subset_cthickening _ (Set.mem_ofPred.2 hlt.le)) hx

/-- For a good rate function `I` and a closed set `F`, every `c > -inf_F I` also satisfies
`c > -inf I` over some closed thickening `cthickening δ F` with `δ > 0`. -/
theorem IsGoodRateFunction.exists_neg_coe_biInf_cthickening_lt (hI : IsGoodRateFunction I)
    {F : Set X} (hF : IsClosed F) {c : EReal} (hc : -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) < c) :
    ∃ δ > (0 : ℝ), -((⨅ x ∈ cthickening δ F, I x : ℝ≥0∞) : EReal) < c := by
  rw [← hI.biSup_biInf_cthickening hF, EReal.neg_lt_comm] at hc
  rcases lt_or_ge (-c) 0 with hc0 | hc0
  · exact ⟨1, one_pos, EReal.neg_lt_comm.1 (hc0.trans_le (EReal.coe_ennreal_nonneg _))⟩
  rw [← EReal.coe_toENNReal hc0, EReal.coe_ennreal_lt_coe_ennreal_iff] at hc
  obtain ⟨δ, hδ⟩ := lt_iSup_iff.1 hc
  obtain ⟨hδ0, hδ⟩ := lt_iSup_iff.1 hδ
  refine ⟨δ, hδ0, EReal.neg_lt_comm.1 ?_⟩
  rw [← EReal.coe_toENNReal hc0]
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hδ

end Thickening

end TauCeti.Probability
