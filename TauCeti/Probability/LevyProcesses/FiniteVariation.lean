/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.LevyProcesses.Triplet
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Slope
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.ExpNegBounds
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Continuity
import TauCeti.Probability.InfinitelyDivisible.FiniteVariation
import TauCeti.Probability.LevyProcesses.SmallTime
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Lévy processes with paths of finite variation

Let `X` be a Lévy process whose law at time `1` has the triplet `(b, σ², ν)`. Almost every path of
`X` has bounded variation on every bounded time interval if and only if `σ² = 0` and
`∫ min (1, |x|) dν < ∞` (`TauCeti.IsLevyProcess.ae_boundedVariationOn_iff`).

The proof reads the variation `V` of the path on `[0, t]` off the uniform grids. The paths are
right-continuous, so the sums of the absolute increments along the grid of mesh `t / n` tend to `V`,
finite or not. The increments are independent with the law of `X (t / n)`, hence for `0 ≤ c < ∞`

`E e^{-c V} = lim (E e^{-c |X_{t/n}|})ⁿ`,  with `e^{-c ∞} = 0` for `c > 0`

(`TauCeti.IsLevyProcess.tendsto_lintegral_expNeg_pow`). Neither direction uses the Lévy–Itô
decomposition.

* If `V < ∞` with positive probability, the limit is positive, so `E min (|X_s|, 1) = O(s)` along
  `s = t / n`. The small-time behaviour of `X` away from the origin then bounds `∫ min (1, |x|) dν`,
  and the characteristic function of `X_s` shows that the exponent `ψ` grows at most linearly, while
  `σ² u² / 2 ≤ -Re ψ(u)`; so `σ² = 0`.
* If `σ² = 0` and `∫ min (1, |x|) dν < ∞`, the law of `X_s` is that of a drift plus the sum of the
  points of a Poisson random measure of intensity `s ν`, which bounds `E e^{-c |X_s|}` from below
  (`TauCeti.HasLevyTriplet.expNeg_le_lintegral_expNeg`). With `d = b - ∫ x 1_{|x| ≤ 1} dν` this
  gives `E e^{-c V} ≥ exp (-t (c |d| + ∫ (1 - e^{-c |x|}) dν))`, which tends to `1` as `c → 0`.

In particular the paths have bounded variation on `[0, t]` either almost surely or almost never.
Both conditions are needed: Brownian motion has the triplet `(0, 1, 0)`, and the Cauchy process,
with `ν(dx) = dx / (π x²)`, has `σ² = 0` and `∫ min (1, |x|) dν = ∞`.

## Main results

* `TauCeti.IsLevyProcess.tendsto_lintegral_expNeg_pow`: the Laplace transform of the variation.
* `TauCeti.IsLevyProcess.expNeg_le_lintegral_expNeg_eVariationOn`: its lower bound.
* `TauCeti.IsLevyProcessInLaw.lintegral_min_one_abs_le_of_frequently` and
  `TauCeti.IsLevyProcessInLaw.gaussVar_eq_zero_of_frequently`: the consequences of
  `E min (|X_s|, 1) ≤ K s` for the triplet.
* `TauCeti.IsLevyProcess.ae_boundedVariationOn` and
  `TauCeti.IsLevyProcess.gaussVar_eq_zero_and_lintegral_lt_top_of_frequently_boundedVariationOn`:
  the two directions of the criterion.
* `TauCeti.IsLevyProcess.ae_boundedVariationOn_iff`: the criterion.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 21.9.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : TauCeti.LevyTriplet}

namespace TauCeti

/-! ### The Laplace transform of the variation -/

/-- The increments of `X` over the first `n` cells of the grid of mesh `h` are independent with the
law of `X h`, so the Laplace transform of the sum of their absolute values is an `n`-th power. -/
private theorem IsLevyProcessInLaw.lintegral_expNeg_mul_sum_edist (hX : IsLevyProcessInLaw X P)
    (c : ℝ≥0∞) (h : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, (ENNReal.expNeg
        (c * ∑ i ∈ Finset.range n, edist (X (i * h) ω) (X ((i + 1) * h) ω)) : ℝ≥0∞) ∂P =
      (∫⁻ ω, (ENNReal.expNeg (c * ‖X h ω‖ₑ) : ℝ≥0∞) ∂P) ^ n := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.expNeg (c * ‖x‖ₑ)
  have hg : Measurable g := by fun_prop
  have hind := (hX.hasIndepIncrements n (fun k ↦ (k : ℕ) * h)
    fun i j hij ↦ by dsimp only; gcongr; exact hij).comp (fun _ ↦ g) fun _ ↦ hg
  have hprod (ω : Ω) : (ENNReal.expNeg
      (c * ∑ i ∈ Finset.range n, edist (X (i * h) ω) (X ((i + 1) * h) ω)) : ℝ≥0∞) =
        ∏ i : Fin n, g (X ((i.succ : ℕ) * h) ω - X ((i.castSucc : ℕ) * h) ω) := by
    rw [Finset.mul_sum, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd,
      ← Fin.prod_univ_eq_prod_range (fun i ↦
        (ENNReal.expNeg (c * edist (X (i * h) ω) (X ((i + 1) * h) ω)) : ℝ≥0∞))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [edist_comm, eDist_eq_eNorm_sub]
    simp [g]
  simp_rw [hprod]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind fun i ↦
    hg.comp ((hX.measurable _).sub (hX.measurable _))).trans ?_
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hid := (hX.identDistrib_eval_add_sub ((i : ℕ) * h) h).comp hg
  simpa [g, Function.comp_def, add_mul] using hid.lintegral_eq

/-- **The Laplace transform of the variation of a Lévy process.** For `0 ≤ c < ∞`, the powers
`(E e^{-c |X_{t/n}|})ⁿ` tend to `E e^{-c V}`, where `V` is the variation of the path of `X` on
`[0, t]` and `e^{-c ∞} = 0` for `c > 0`: the sums of the absolute increments along the uniform grids
tend to `V`, as the paths are right-continuous. -/
theorem IsLevyProcess.tendsto_lintegral_expNeg_pow (hX : IsLevyProcess X P) (t : ℝ≥0) {c : ℝ≥0∞}
    (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (∫⁻ ω, (ENNReal.expNeg (c * ‖X (t / n) ω‖ₑ) : ℝ≥0∞) ∂P) ^ n) atTop
      (𝓝 (∫⁻ ω, (ENNReal.expNeg (c * eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞) ∂P)) := by
  have := hX.isProbabilityMeasure
  simp_rw [← hX.lintegral_expNeg_mul_sum_edist]
  refine tendsto_lintegral_of_dominated_convergence 1 (fun n ↦ ?_)
    (fun n ↦ ae_of_all _ fun ω ↦ ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)) (by simp) ?_
  · have hm := hX.measurable
    fun_prop
  · filter_upwards [hX.ae_isCadlag] with ω hω
    have h := (hω.isRightContinuous.isRightContinuousOn (s := Icc 0 t)).tendsto_sum_edist_grid
    simp only [zero_add, tsub_zero] at h
    exact ENNReal.tendsto_coe.2 ((ENNReal.continuous_expNeg.tendsto _).comp
      (ENNReal.Tendsto.const_mul h (Or.inr hc)))

/-- The variation of a Lévy process on `[0, t]` is almost everywhere measurable. -/
theorem IsLevyProcess.aemeasurable_eVariationOn (hX : IsLevyProcess X P) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ eVariationOn (X · ω) (Icc 0 t)) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun (n : ℕ) ω ↦
    ∑ i ∈ Finset.range n, edist (X (i * (t / n)) ω) (X ((i + 1) * (t / n)) ω)) (fun n ↦ ?_) ?_
  · have hm := hX.measurable
    fun_prop
  · filter_upwards [hX.ae_isCadlag] with ω hω
    simpa using (hω.isRightContinuous.isRightContinuousOn (s := Icc 0 t)).tendsto_sum_edist_grid

/-! ### Finite variation of the triplet from finite variation of the paths -/

/-- If powers `p nⁿ` of numbers `p n ≤ 1` have a nonzero limit, then `1 - p n = O(1 / n)`. -/
private theorem exists_eventually_one_sub_le_div {p : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hp : ∀ n, p n ≤ 1)
    (h : Tendsto (fun n ↦ p n ^ n) atTop (𝓝 L)) (hL : L ≠ 0) :
    ∃ K : ℝ≥0, ∀ᶠ n : ℕ in atTop, 1 - p n ≤ K / n := by
  obtain ⟨ε, hε0, hεL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hL)
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hε0
  refine ⟨(-Real.log ε).toNNReal, ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds hεL), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  lift p n to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hp n) with q
  -- `ε < qⁿ ≤ exp (-n (1 - q))`
  have hq : (ε : ℝ) < q ^ n := by exact_mod_cast hn
  have hexp : (q : ℝ) ^ n ≤ Real.exp (-(n * (1 - q))) := by
    calc (q : ℝ) ^ n ≤ Real.exp (-(1 - q)) ^ n := by
          gcongr
          linarith [Real.one_sub_le_exp_neg (1 - (q : ℝ))]
      _ = Real.exp (-(n * (1 - q))) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hlog : (n : ℝ) * (1 - q) ≤ -Real.log ε := by
    have := (Real.log_lt_iff_lt_exp hε).2 (hq.trans_le hexp)
    linarith
  rw [← ENNReal.ofReal_coe_nnreal (p := q), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ q.coe_nonneg, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal.eq_1, ← ENNReal.ofReal_div_of_pos hn0']
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hn0').2 hlog)

/-- If `E min (|X_s|, 1) ≤ K s` for arbitrarily small times `s > 0`, then `∫ g dν ≤ K` for every
continuous `g` with `0 ≤ g ≤ min (1, |x|)` which vanishes near the origin. -/
private theorem IsLevyProcessInLaw.lintegral_ofReal_le_of_frequently
    (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T) {K : ℝ≥0}
    (hK : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0, ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ K * s) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hgle : ∀ x, g x ≤ min 1 |x|) {ε : ℝ} (hε : 0 < ε)
    (hgε : ∀ x, |x| < ε → g x = 0) : ∫⁻ x, ENNReal.ofReal (g x) ∂T.levyMeasure ≤ K := by
  have := hX.isProbabilityMeasure
  have hg1 (x : ℝ) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg0 x)]
    exact (hgle x).trans (min_le_left _ _)
  have hi : Integrable g T.levyMeasure := by
    refine (Measure.integrableOn_of_bounded (M := 1) (T.measure_abs_ge_lt_top hε).ne
      hg.aestronglyMeasurable (ae_of_all _ hg1)).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ hgε x (not_le.1 hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg0), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto_of_frequently (hX.tendsto_integral_div hT
    (.ofNormedAddCommGroup g hg 1 hg1) ⟨ε, hε, hgε⟩) ?_)
  refine (hK.and_eventually self_mem_nhdsWithin).mono fun s ⟨hs, hs0⟩ ↦ ?_
  rw [div_le_iff₀ (NNReal.coe_pos.2 hs0)]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  refine (ofReal_integral_eq_lintegral_ofReal (.of_bound
    (hg.measurable.comp (hX.measurable s)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ hg1 _)) (ae_of_all _ fun ω ↦ hg0 _)).trans_le ?_
  refine (lintegral_mono fun ω ↦ ?_).trans (hs.trans_eq ?_)
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, min_comm]
    exact ENNReal.ofReal_le_ofReal (hgle _)
  · rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Lévy measure of a process with small increments.** If `E min (|X_s|, 1) ≤ K s` for arbitrarily
small times `s > 0`, then the Lévy measure `ν` of `X` satisfies `∫ min (1, |x|) dν ≤ K`. -/
theorem IsLevyProcessInLaw.lintegral_min_one_abs_le_of_frequently (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {K : ℝ≥0}
    (hK : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0, ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ K * s) :
    ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure ≤ K := by
  -- The test functions `g k ↑ min (1, |x|)`, which vanish near the origin.
  let g (k : ℕ) (x : ℝ) : ℝ := max (min 1 |x| - 1 / (k + 1)) 0
  have hgc (k : ℕ) : Continuous (g k) := by fun_prop
  have hint (k : ℕ) : ∫⁻ x, ENNReal.ofReal (g k x) ∂T.levyMeasure ≤ K :=
    hX.lintegral_ofReal_le_of_frequently hT hK (hgc k) (fun x ↦ le_max_right _ _)
      (fun x ↦ max_le (sub_le_self _ (by positivity)) (by positivity))
      (by positivity : (0 : ℝ) < 1 / (k + 1))
      fun x hx ↦ max_eq_right (sub_nonpos.2 ((min_le_right _ _).trans hx.le))
  have hlim (x : ℝ) : Tendsto (fun k ↦ ENNReal.ofReal (g k x)) atTop
      (𝓝 (ENNReal.ofReal (min 1 |x|))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h := ((tendsto_const_nhds (x := min 1 |x|)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [sub_zero, max_eq_left (by positivity)] at h
  calc ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure
      = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (g k x)) atTop ∂T.levyMeasure :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (g k x) ∂T.levyMeasure) atTop :=
        lintegral_liminf_le fun k ↦ (hgc k).measurable.ennreal_ofReal
    _ ≤ K := liminf_le_of_frequently_le' (Frequently.of_forall hint)

/-- **Gaussian variance of a process with small increments.** If `E min (|X_s|, 1) ≤ K s` for
arbitrarily small times `s > 0`, then `X` has no Gaussian part: its exponent `ψ` satisfies
`‖ψ(u)‖ ≤ (2 + |u|) K`, while `σ² u² / 2 ≤ -Re ψ(u)`. -/
theorem IsLevyProcessInLaw.gaussVar_eq_zero_of_frequently (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {K : ℝ≥0}
    (hK : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0, ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ K * s) : T.gaussVar = 0 := by
  have := hX.isProbabilityMeasure
  have hψ (u : ℝ) : ‖T.exponent u‖ ≤ (2 + |u|) * K := by
    have hcoe : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 (tendsto_id'.2 nhdsWithin_le_nhds),
        eventually_nhdsWithin_of_forall fun s hs ↦ (NNReal.coe_pos.2 hs).ne'⟩
    refine le_of_tendsto_of_frequently
      ((tendsto_inv_smul_exp_mul_ofReal_sub_one (T.exponent u)).comp hcoe).norm ?_
    refine (hK.and_eventually self_mem_nhdsWithin).mono fun s ⟨hs, hs0⟩ ↦ ?_
    have hs0' : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
    have : IsProbabilityMeasure (P.map (X s)) :=
      (Measure.isProbabilityMeasure_map_iff (hX.aemeasurable s)).2 ‹_›
    have h := (P.map (X s)).eNorm_one_sub_charFun_le u
    rw [hX.charFun_map hT, lintegral_map (by fun_prop) (hX.measurable s)] at h
    replace h : ‖1 - Complex.exp (s * T.exponent u)‖ₑ ≤
        ENNReal.ofReal ((2 + |u|) * (K * s)) := by
      refine (h.trans (mul_le_mul_right hs _)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul K.coe_nonneg,
        ENNReal.ofReal_add zero_le_two (abs_nonneg u), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [Function.comp_apply, norm_smul, norm_inv, Real.norm_of_nonneg hs0'.le, norm_sub_rev,
      inv_mul_le_iff₀ hs0', mul_comm (T.exponent u)]
    exact h.trans_eq (by ring)
  by_contra hσ
  have hv : (0 : ℝ) < T.gaussVar := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  -- The quadratic growth of `σ² u² / 2` contradicts the linear bound at `u = 1 + 6 K / σ²`.
  set u : ℝ := 1 + 6 * K / T.gaussVar with hu
  have hu1 : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hvu : T.gaussVar * u = T.gaussVar + 6 * K := by rw [hu]; field_simp
  have h := (T.gaussVar_mul_sq_div_two_le_neg_re_exponent u).trans
    ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hψ u)))
  rw [abs_of_pos (by linarith)] at h
  have h1 : T.gaussVar * u ^ 2 = (T.gaussVar + 6 * K) * u := by rw [← hvu]; ring
  nlinarith [mul_nonneg K.coe_nonneg (sub_nonneg.2 hu1), mul_pos hv (by linarith : 0 < u)]

/-- **Finite variation of the paths forces finite variation of the triplet.** Let `X` be a Lévy
process and `(b, σ², ν)` the triplet of the law of `X 1`. If with positive probability the path of
`X` has bounded variation on `[0, t]`, for some `t > 0`, then `σ² = 0` and
`∫ min (1, |x|) dν < ∞`. -/
theorem IsLevyProcess.gaussVar_eq_zero_and_lintegral_lt_top_of_frequently_boundedVariationOn
    (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T) {t : ℝ≥0} (ht : 0 < t)
    (h : ∃ᶠ ω in ae P, BoundedVariationOn (X · ω) (Icc 0 t)) :
    T.gaussVar = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞ := by
  have := hX.isProbabilityMeasure
  have hlim := hX.tendsto_lintegral_expNeg_pow t ENNReal.one_ne_top
  simp only [one_mul] at hlim
  -- The Laplace transform of the variation is nonzero, as the variation is not a.s. infinite.
  have hL : ∫⁻ ω, (ENNReal.expNeg (eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞) ∂P ≠ 0 := by
    have hm : AEMeasurable (fun ω ↦
        (ENNReal.expNeg (eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞)) P :=
      ENNReal.measurable_expNeg.coe_nnreal_ennreal.comp_aemeasurable
        (hX.aemeasurable_eVariationOn t)
    exact fun h0 ↦ h (((lintegral_eq_zero_iff' hm).1 h0).mono fun ω hω ↦ by
      simpa [BoundedVariationOn] using hω)
  obtain ⟨K, hK⟩ := exists_eventually_one_sub_le_div (fun n ↦ lintegral_coe_expNeg_le_one _) hlim hL
  have hmesh : Tendsto (fun n : ℕ ↦ t / (n : ℝ≥0)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat t,
      (eventually_gt_atTop 0).mono fun n hn ↦ div_pos ht (Nat.cast_pos.2 hn)⟩
  have hsmall : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0,
      ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ (2 * K / t : ℝ≥0) * s := by
    refine hmesh.frequently ((hK.and (eventually_gt_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ ?_).frequently
    have hm : Measurable fun ω ↦ (ENNReal.expNeg ‖X (t / n) ω‖ₑ : ℝ≥0∞) := by
      have := hX.measurable (t / n)
      fun_prop
    calc ∫⁻ ω, min ‖X (t / n) ω‖ₑ 1 ∂P
        ≤ ∫⁻ ω, 2 * (1 - (ENNReal.expNeg ‖X (t / n) ω‖ₑ : ℝ≥0∞)) ∂P :=
          lintegral_mono fun ω ↦ ENNReal.min_le_two_mul_one_sub_expNeg _
      _ = 2 * (1 - ∫⁻ ω, (ENNReal.expNeg ‖X (t / n) ω‖ₑ : ℝ≥0∞) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_sub hm
            (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_coe_expNeg_le_one _))
            (ae_of_all _ fun ω ↦ ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _))]
          simp
      _ ≤ 2 * (K / n) := by gcongr
      _ = (2 * K / t : ℝ≥0) * (t / n : ℝ≥0) := by
          have hn0' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
          rw [← ENNReal.coe_natCast, ← ENNReal.coe_div hn0', ← ENNReal.coe_ofNat,
            ← ENNReal.coe_mul, ← ENNReal.coe_mul]
          congr 1
          field_simp
  exact ⟨hX.gaussVar_eq_zero_of_frequently hT hsmall,
    (hX.lintegral_min_one_abs_le_of_frequently hT hsmall).trans_lt ENNReal.coe_lt_top⟩

/-! ### Finite variation of the paths from finite variation of the triplet -/

/-- **The Laplace transform of the variation, from below.** Let `X` be a Lévy process such that the
law of `X 1` has a triplet `(b, 0, ν)` with `∫ min (1, |x|) dν < ∞`, let
`d = b - ∫ x 1_{|x| ≤ 1} dν`, and let `V` be the variation of the path of `X` on `[0, t]`. Then
`exp (-t (c |d| + ∫ (1 - e^{-c |x|}) dν)) ≤ E e^{-c V}` for `0 ≤ c < ∞`. -/
theorem IsLevyProcess.expNeg_le_lintegral_expNeg_eVariationOn (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) (t : ℝ≥0) {c : ℝ≥0∞}
    (hc : c ≠ ∞) :
    (ENNReal.expNeg (t * (c * ‖T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure‖ₑ +
        ∫⁻ x, 1 - (ENNReal.expNeg (c * ‖x‖ₑ) : ℝ≥0∞) ∂T.levyMeasure)) : ℝ≥0∞) ≤
      ∫⁻ ω, (ENNReal.expNeg (c * eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞) ∂P := by
  refine ge_of_tendsto (hX.tendsto_lintegral_expNeg_pow t hc) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  -- The law of `X (t / n)` has the triplet `(t / n) • T`.
  have h := (hX.hasLevyTriplet_map hT (t / n)).expNeg_le_lintegral_expNeg (by simp [hσ])
    (by
      rw [LevyTriplet.smul_levyMeasure, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hν) c
  rw [lintegral_map (by fun_prop) (hX.measurable _), LevyTriplet.smul_drift,
    LevyTriplet.smul_levyMeasure, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    ← mul_sub, eNorm_mul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, NNReal.eNorm_eq,
    mul_left_comm, ← mul_add] at h
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ zero_le h n)
  rw [← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast, mul_right_comm, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

/-- **Lévy processes of finite variation.** If the law of `X 1` has a triplet `(b, 0, ν)` with
`∫ min (1, |x|) dν < ∞`, then almost every path of the Lévy process `X` has bounded variation on
`[0, t]`. -/
theorem IsLevyProcess.ae_boundedVariationOn (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Icc 0 t) := by
  have := hX.isProbabilityMeasure
  have hκ : Tendsto (fun c : ℝ≥0∞ ↦
      t * (c * ‖T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure‖ₑ +
        ∫⁻ x, 1 - (ENNReal.expNeg (c * ‖x‖ₑ) : ℝ≥0∞) ∂T.levyMeasure)) (𝓝 0) (𝓝 0) := by
    have hν' : ∫⁻ x, min ‖x‖ₑ 1 ∂T.levyMeasure ≠ ∞ := by
      simpa only [min_comm (1 : ℝ), ENNReal.ofReal_min, ENNReal.ofReal_one,
        ← Real.eNorm_eq_ofReal_abs] using hν.ne
    have h := (ENNReal.Tendsto.mul_const (tendsto_id (x := 𝓝 0)) (Or.inr
      (eNorm_ne_top (x := T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure)))).add
      (tendsto_lintegral_one_sub_expNeg_mul (by fun_prop) (ae_of_all _ fun x ↦ eNorm_ne_top) hν')
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := t)))
  refine ae_lt_top_of_eventually_expNeg_le_lintegral (hX.aemeasurable_eVariationOn t)
    (hκ.mono_left nhdsWithin_le_nhds) ?_ |>.mono fun ω hω ↦ hω.ne
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ENNReal.zero_lt_top)] with c hc
  exact hX.expNeg_le_lintegral_expNeg_eVariationOn hT hσ hν t hc.ne

/-- **Lévy processes with paths of finite variation.** Let `X` be a Lévy process and `(b, σ², ν)`
the triplet of the law of `X 1`. Almost every path of `X` has bounded variation on every `[0, t]` if
and only if `σ² = 0` and `∫ min (1, |x|) dν < ∞`. -/
theorem IsLevyProcess.ae_boundedVariationOn_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, BoundedVariationOn (X · ω) (Icc 0 t)) ↔
      T.gaussVar = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞ := by
  have := hX.isProbabilityMeasure
  refine ⟨fun h ↦ hX.gaussVar_eq_zero_and_lintegral_lt_top_of_frequently_boundedVariationOn hT
    one_pos (h.mono fun ω hω ↦ hω 1).frequently, fun ⟨hσ, hν⟩ ↦ ?_⟩
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hX.ae_boundedVariationOn hT hσ hν n] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (hω n).mono (Icc_subset_Icc_right hn)

end TauCeti
