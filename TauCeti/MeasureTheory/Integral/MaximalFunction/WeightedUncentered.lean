/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
-- `TauCeti.MeasureTheory.Covering.FiniteVitali` is imported privately: it supplies the selection
-- `TauCeti.exists_disjoint_subfamily_covering_enlargement_ball_finset`, used only in a proof.
import TauCeti.MeasureTheory.Covering.FiniteVitali
-- `TauCeti.MeasureTheory.Integral.Marcinkiewicz.Quantitative` is imported privately: it supplies
-- the interpolation theorem `TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`,
-- used only in a proof.
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Quantitative

/-!
# Weighted estimates for the uncentred maximal function

This file proves the weighted maximal inequality of Fefferman and Stein for the uncentred
Hardy–Littlewood maximal function `M_u` (`TauCeti.uncenteredMaximalFunction`), with explicit
constants. A weight is any function `w` with values in `ℝ≥0∞`, and the weighted measure of a set
`S` is `∫⁻ x in S, w x ∂μ`, that is, `(μ.withDensity w) S`. The two endpoint estimates below are
combined by Marcinkiewicz interpolation into the weighted strong-type `(p, p)` bounds for
`1 < p < ∞`.

* **Weak type `(1, 1)`** (`TauCeti.mul_setLIntegral_lt_uncenteredMaximalFunction_le`): for an
  additive Haar measure `μ` on a real normed space of dimension `n`, every weight `w`, every `f`
  and every `t`,

  `t * ∫⁻ x in {x | t < M_u f x}, w x ∂μ ≤ 3 ^ n * ∫⁻ x, ‖f x‖ₑ * M_u w x ∂μ`.

  The weight `w = 1` gives the unweighted bound `t * μ {t < M_u f} ≤ 3 ^ n * ∫⁻ ‖f‖ₑ`
  (`TauCeti.mul_measure_lt_uncenteredMaximalFunction_le`).
* **Type `(∞, ∞)`** (`TauCeti.eLpNormEssSup_uncenteredMaximalFunction_withDensity_le`): for a
  measure `μ` on a proper metric space that is finite on compact sets, the essential supremum of
  `M_u f` for `μ.withDensity w` is at most that of `f` for `μ.withDensity (M_u w)`, with
  constant `1`.
* **Strong type `(p, p)`** (`TauCeti.eLpNorm_uncenteredMaximalFunction_withDensity_le`): for an
  additive Haar measure `μ` in dimension `n`, `1 < p < ∞`, every weight `w` and every `f`,

  `‖M_u f‖_{Lᵖ(w)} ≤ 3 ^ (n / p) p' ‖f‖_{Lᵖ(M_u w)}`, where `p' = p / (p - 1)`.

  The weight `w = 1` gives the unweighted bound `‖M_u f‖_p ≤ 3 ^ (n / p) p' ‖f‖_p`
  (`TauCeti.eLpNorm_uncenteredMaximalFunction_le`).

The weak-type constant `3 ^ n` comes from the exact Vitali selection for finite families of balls
(`TauCeti.exists_disjoint_subfamily_covering_enlargement_ball_finset`). The superlevel set
`{t < M_u f}` is open, and every compact subset of it is covered by finitely many balls on which
the average of `‖f‖ₑ` exceeds `t`. Choose a disjoint subfamily whose triples cover the compact set.
On a chosen ball `B`, the `w`-mass of its triple `3B` is `3 ^ n μ(B)` times the average of `w`
over `3B`, which is at most `M_u w` at every point of `B`. The centred estimate
`TauCeti.mul_setLIntegral_lt_maximalFunction_le` uses the Vitali selection for arbitrary families
instead, at the cost of the constant `5 ^ n`.

The `L^∞` bound rests on the dichotomy that `M_u w` either vanishes nowhere or `w` has integral
zero (`TauCeti.lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero`). In the first case
`μ.withDensity (M_u w)` has the same null sets as `μ`; in the second the weighted measure vanishes.

The strong-type bound applies the Marcinkiewicz theorem with an `L^∞` endpoint and explicit
constant, `TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`, to the sublinear
operator `M_u` from `Lᵖ(M_u w)` to `Lᵖ(w)`, with the weak-type `(1, 1)` constant `3 ^ n`, the
`L^∞` constant `1` and the splitting weights `1 / p` and `1 - 1 / p`. The `p`-th power of its
constant is `3 ^ n (p / (p - 1)) ^ p`.

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), Lemma 1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Theorem 2.3.2.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Set
open scoped ENNReal

section PseudoMetricSpace

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] {μ : Measure X}

/-- The dichotomy behind the weighted estimates: either `M_u w` vanishes at some point, and then the
weighted measure `μ.withDensity w` vanishes, or `M_u w` vanishes nowhere, and then `μ` is absolutely
continuous with respect to `μ.withDensity (M_u w)`. -/
private theorem withDensity_eq_zero_or_absolutelyContinuous [OpensMeasurableSpace X]
    [ProperSpace X] [IsFiniteMeasureOnCompacts μ] (w : X → ℝ≥0∞) :
    μ.withDensity w = 0 ∨ μ ≪ μ.withDensity (uncenteredMaximalFunction μ w) := by
  by_cases hzero : ∃ x₀, uncenteredMaximalFunction μ w x₀ = 0
  · -- The weight has integral zero, so the weighted measure vanishes.
    obtain ⟨x₀, hx₀⟩ := hzero
    have hw : ∫⁻ x, w x ∂μ = 0 := by
      simpa only [eNorm_eq_self] using
        lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero hx₀
    left
    rw [← Measure.measure_univ_eq_zero, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, hw]
  · push Not at hzero
    right
    intro s hs
    rw [withDensity_apply_eq_zero' (measurable_uncenteredMaximalFunction μ w).aemeasurable] at hs
    simpa [hzero] using hs

/-- **The weighted `L^∞` bound for the uncentred maximal function**, with constant `1`: for every
weight `w`, the essential supremum of `M_u f` with respect to `μ.withDensity w` is at most that of
`f` with respect to `μ.withDensity (M_u w)`. No hypothesis is needed on `f` or on `w`. -/
theorem eLpNormEssSup_uncenteredMaximalFunction_withDensity_le [OpensMeasurableSpace X]
    [ProperSpace X] [IsFiniteMeasureOnCompacts μ] (f : X → F) (w : X → ℝ≥0∞) :
    eLpNormEssSup (uncenteredMaximalFunction μ f) (μ.withDensity w) ≤
      eLpNormEssSup f (μ.withDensity (uncenteredMaximalFunction μ w)) := by
  obtain hμw | hac := withDensity_eq_zero_or_absolutelyContinuous (μ := μ) w
  · rw [hμw, eLpNormEssSup_measure_zero]
    exact zero_le
  -- Otherwise `μ` and `μ.withDensity (M_u w)` have the same null sets, and the unweighted bound
  -- applies.
  calc eLpNormEssSup (uncenteredMaximalFunction μ f) (μ.withDensity w)
      ≤ eLpNormEssSup f μ := by
        rw [eLpNormEssSup_eq_essSup_eNorm]
        exact essSup_le_of_ae_le _ (.of_forall fun x => by
          simpa only [eNorm_eq_self] using uncenteredMaximalFunction_le_eLpNormEssSup μ f x)
    _ ≤ eLpNormEssSup f (μ.withDensity (uncenteredMaximalFunction μ w)) :=
        eLpNormEssSup_mono_measure f hac

end PseudoMetricSpace

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On a ball `B = B(y, r)` over which the average of `‖f‖ₑ` exceeds `t`, `t` times the `w`-mass
of the threefold enlargement `3B` is at most `3 ^ n` times the integral of `‖f‖ₑ * M_u w` over
`B`: the average of `w` over `3B` is at most `M_u w` at every point of `B`. -/
private theorem mul_setLIntegral_ball_three_mul_le (f : E → F) (w : E → ℝ≥0∞) {t : ℝ≥0∞} {y : E}
    {r : ℝ} (hr : 0 < r) (ht : t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ) :
    t * ∫⁻ z in ball y (3 * r), w z ∂μ ≤
      3 ^ finrank ℝ E * ∫⁻ z in ball y r, ‖f z‖ₑ * uncenteredMaximalFunction μ w z ∂μ := by
  have hμ : μ (ball y (3 * r)) = 3 ^ finrank ℝ E * μ (ball y r) := by
    rw [Measure.addHaar_ball_mul_of_pos μ y three_pos, Measure.addHaar_ball_center μ y,
      ENNReal.ofReal_pow zero_le_three, ENNReal.ofReal_ofNat]
  have htB : t * μ (ball y r) ≤ ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ := by
    rw [setLAverage_eq] at ht
    exact (ENNReal.mul_lt_of_lt_div ht).le
  set a := ⨍⁻ z in ball y (3 * r), w z ∂μ
  calc t * ∫⁻ z in ball y (3 * r), w z ∂μ = t * (μ (ball y (3 * r)) * a) := by
        rw [measure_mul_setLAverage _ measure_ball_lt_top.ne]
    _ = 3 ^ finrank ℝ E * (t * μ (ball y r) * a) := by rw [hμ]; ring
    _ ≤ 3 ^ finrank ℝ E * ((∫⁻ z in ball y r, ‖f z‖ₑ ∂μ) * a) := by gcongr
    _ ≤ 3 ^ finrank ℝ E * ∫⁻ z in ball y r, ‖f z‖ₑ * a ∂μ := by
        gcongr
        exact lintegral_mul_const_le _ _
    _ ≤ 3 ^ finrank ℝ E * ∫⁻ z in ball y r, ‖f z‖ₑ * uncenteredMaximalFunction μ w z ∂μ := by
        gcongr 3 ^ finrank ℝ E * ?_
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        gcongr
        simpa only [eNorm_eq_self, a] using setLAverage_le_uncenteredMaximalFunction μ w
          (ball_subset_ball (by linarith) hz)

/-- The weighted weak-type estimate on a compact subset `K` of the superlevel set
`{t < M_u f}`: finitely many balls with average of `‖f‖ₑ` above `t` cover `K`, and a disjoint
subfamily of them has threefold enlargements covering `K`. -/
private theorem mul_setLIntegral_le_of_isCompact (f : E → F) (w : E → ℝ≥0∞) {t : ℝ≥0∞}
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ {x | t < uncenteredMaximalFunction μ f x}) :
    t * ∫⁻ x in K, w x ∂μ ≤
      3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ * uncenteredMaximalFunction μ w x ∂μ := by
  have hex : ∀ x ∈ K, ∃ p : E × ℝ, x ∈ ball p.1 p.2 ∧ t < ⨍⁻ z in ball p.1 p.2, ‖f z‖ₑ ∂μ :=
    fun x hx => by
      obtain ⟨y, r, hxy, hlt⟩ := lt_uncenteredMaximalFunction_iff.1 (hKt hx)
      exact ⟨(y, r), hxy, hlt⟩
  choose! p hpx hpt using hex
  obtain ⟨T, hTK, hKT⟩ := hK.elim_nhds_subcover (fun x => ball (p x).1 (p x).2)
    fun x hx => isOpen_ball.mem_nhds (hpx x hx)
  obtain ⟨J, hJT, hJd, hJc⟩ :=
    exists_disjoint_subfamily_covering_enlargement_ball_finset T (fun x => (p x).1)
      (fun x => (p x).2)
  have hKJ : K ⊆ ⋃ j ∈ J, ball (p j).1 (3 * (p j).2) := by
    refine hKT.trans (iUnion₂_subset fun x hx => ?_)
    obtain ⟨j, hj, hsub⟩ := hJc x hx
    exact hsub.trans (subset_biUnion_of_mem (u := fun j => ball (p j).1 (3 * (p j).2)) hj)
  have hball (j) (hj : j ∈ J) := mul_setLIntegral_ball_three_mul_le (μ := μ) f w
    (pos_of_mem_ball (hpx j (hTK j (hJT hj)))) (hpt j (hTK j (hJT hj)))
  -- Pass to the weighted measure to use subadditivity over the finitely many enlarged balls.
  calc t * ∫⁻ x in K, w x ∂μ
      ≤ t * (μ.withDensity w) (⋃ j ∈ J, ball (p j).1 (3 * (p j).2)) := by
        rw [withDensity_apply' w]
        gcongr
    _ ≤ ∑ j ∈ J, t * ∫⁻ z in ball (p j).1 (3 * (p j).2), w z ∂μ := by
        rw [← Finset.mul_sum]
        gcongr
        refine (measure_biUnion_finset_le J _).trans_eq ?_
        simp only [withDensity_apply' w]
    _ ≤ ∑ j ∈ J, 3 ^ finrank ℝ E *
          ∫⁻ z in ball (p j).1 (p j).2, ‖f z‖ₑ * uncenteredMaximalFunction μ w z ∂μ :=
        Finset.sum_le_sum hball
    _ = 3 ^ finrank ℝ E * ∫⁻ z in ⋃ j ∈ J, ball (p j).1 (p j).2,
          ‖f z‖ₑ * uncenteredMaximalFunction μ w z ∂μ := by
        rw [lintegral_biUnion_finset hJd (fun _ _ => measurableSet_ball), Finset.mul_sum]
    _ ≤ 3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ * uncenteredMaximalFunction μ w x ∂μ := by
        gcongr 3 ^ finrank ℝ E * ?_
        exact setLIntegral_le_lintegral _ _

variable (μ) in
/-- **The weighted weak-type `(1, 1)` inequality for the uncentred maximal function**, with the
constant `3 ^ n` of the finite Vitali selection: for every weight `w`, the `w`-mass of the set
where the uncentred maximal function of `f` exceeds `t`, multiplied by `t`, is at most `3 ^ n`
times the integral of `‖f‖` against the uncentred maximal function of `w`:

`t * ∫⁻ x in {x | t < M_u f x}, w x ∂μ ≤ 3 ^ n * ∫⁻ x, ‖f x‖ₑ * M_u w x ∂μ`.

No hypothesis is needed on `f` or on `w`. -/
theorem mul_setLIntegral_lt_uncenteredMaximalFunction_le (f : E → F) (w : E → ℝ≥0∞)
    (t : ℝ≥0∞) :
    t * ∫⁻ x in {x | t < uncenteredMaximalFunction μ f x}, w x ∂μ ≤
      3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ * uncenteredMaximalFunction μ w x ∂μ := by
  -- Exhaust the open superlevel set `U` by the increasing compact sets `F n ∩ closedBall 0 n`.
  set U := {x | t < uncenteredMaximalFunction μ f x}
  have hU : IsOpen U := (lowerSemicontinuous_uncenteredMaximalFunction μ f).isOpen_preimage t
  obtain ⟨C, hCc, hCU, hCun, hCmono⟩ := hU.exists_iUnion_isClosed
  set K : ℕ → Set E := fun n => C n ∩ closedBall 0 n
  have hKmono : Monotone K := fun m n hmn =>
    inter_subset_inter (hCmono hmn) (closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hKun : ⋃ n, K n = U := by
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_left.trans (hCU n)) fun x hx => ?_
    rw [← hCun, mem_iUnion] at hx
    obtain ⟨m, hm⟩ := hx
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨max m N, hCmono (le_max_left m N) hm, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hN.trans (by exact_mod_cast le_max_right m N)
  rw [← withDensity_apply' w, ← hKun, hKmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  rw [withDensity_apply' w]
  exact mul_setLIntegral_le_of_isCompact f w ((isCompact_closedBall 0 n).inter_left (hCc n))
    ((inter_subset_left.trans (hCU n)))

variable (μ) in
/-- **The weak-type `(1, 1)` inequality for the uncentred maximal function**, with constant
`3 ^ n` in dimension `n`: the measure of the set where the uncentred maximal function of `f`
exceeds `t`, multiplied by `t`, is at most `3 ^ n` times the integral of `‖f‖`. This is the
weight `w = 1` in `TauCeti.mul_setLIntegral_lt_uncenteredMaximalFunction_le`, whose maximal
function is at most `1`. -/
theorem mul_measure_lt_uncenteredMaximalFunction_le (f : E → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredMaximalFunction μ f x} ≤ 3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  calc t * μ {x | t < uncenteredMaximalFunction μ f x}
      = t * ∫⁻ _ in {x | t < uncenteredMaximalFunction μ f x}, 1 ∂μ := by
        rw [setLIntegral_one]
    _ ≤ 3 ^ finrank ℝ E *
          ∫⁻ x, ‖f x‖ₑ * uncenteredMaximalFunction μ (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
        mul_setLIntegral_lt_uncenteredMaximalFunction_le μ f (fun _ => 1) t
    _ ≤ 3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
        gcongr
        exact mul_le_of_le_one_right' (by
          simpa only [eNorm_eq_self] using uncenteredMaximalFunction_const_le μ (1 : ℝ≥0∞) _)

end Haar

/-! ### The weighted strong-type `(p, p)` bound -/

section StrongType

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The constant of the weighted strong-type bound before taking `q`-th roots:
`Γ(2) Γ(q - 1) / Γ(q) (1 / (1 - 1 / q)) ^ (q - 1) (1 / q) ^ (-1) = (q / (q - 1)) ^ q`. -/
private theorem gamma_mul_rpow_mul_inv_rpow_neg_one {q : ℝ} (hq : 1 < q) :
    Real.Gamma (1 + 1) * Real.Gamma (q - 1) / Real.Gamma q * (1 / (1 - q⁻¹)) ^ (q - 1) *
      q⁻¹ ^ (-1 : ℝ) = (q / (q - 1)) ^ q := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
  have hΓ : Real.Gamma q = (q - 1) * Real.Gamma (q - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one hq1
  have hΓpos : 0 < Real.Gamma (q - 1) := Real.Gamma_pos_of_pos (sub_pos.2 hq)
  have hr : 1 / (1 - q⁻¹) = q / (q - 1) := by
    field_simp
  rw [one_add_one_eq_two, Real.Gamma_two, hΓ, hr, Real.rpow_neg_one, inv_inv,
    Real.rpow_sub_one (div_pos (by linarith) (sub_pos.2 hq)).ne']
  field_simp [hΓpos.ne']

/-- The weighted strong-type bound for `q`-th powers,
`∫⁻ (M_u f) ^ q d(μ.withDensity w) ≤ 3 ^ n (q / (q - 1)) ^ q ∫⁻ ‖f‖ₑ ^ q d(μ.withDensity (M_u w))`,
for `f ∈ L^q(M_u w)` when `μ` is absolutely continuous with respect to `μ.withDensity (M_u w)`. -/
private theorem lintegral_rpow_uncenteredMaximalFunction_withDensity_le (f : E → F)
    (w : E → ℝ≥0∞) {q : ℝ} (hq : 1 < q) (hac : μ ≪ μ.withDensity (uncenteredMaximalFunction μ w))
    (hf : MemLp f (ENNReal.ofReal q) (μ.withDensity (uncenteredMaximalFunction μ w))) :
    ∫⁻ x, uncenteredMaximalFunction μ f x ^ q ∂μ.withDensity w ≤
      ENNReal.ofReal (3 ^ finrank ℝ E * (q / (q - 1)) ^ q) *
        ∫⁻ x, ‖f x‖ₑ ^ q ∂μ.withDensity (uncenteredMaximalFunction μ w) := by
  set μ' := μ.withDensity (uncenteredMaximalFunction μ w)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  -- The Marcinkiewicz theorem applies to the real-valued `v = ‖f‖ₑ.toReal`, which agrees with `f`
  -- in norm `μ'`-almost everywhere, hence `μ`-almost everywhere.
  set v : E → ℝ := fun x => (‖f x‖ₑ).toReal
  have hfin : ∀ᵐ x ∂μ', ‖f x‖ₑ ^ q < ∞ := by
    refine ae_lt_top' (hf.aestronglyMeasurable.eNorm.pow_const q) ?_
    simpa only [ENNReal.toReal_ofReal hq₀.le] using
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hq₀).ne'
        ENNReal.ofReal_ne_top hf.eLpNorm_lt_top).ne
  have hfv : ∀ᵐ x ∂μ', ‖v x‖ₑ = ‖f x‖ₑ := hfin.mono fun x hx => by
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact fun h => hx.ne (by rw [h, ENNReal.top_rpow_of_pos hq₀])
  have hv : MemLp v (ENNReal.ofReal q) μ' :=
    hf.congr_eNorm hf.aestronglyMeasurable.eNorm.ennreal_toReal.aestronglyMeasurable
      (hfv.mono fun _ hx => hx.symm)
  have hT : uncenteredMaximalFunction μ v = uncenteredMaximalFunction μ f :=
    funext fun _ => uncenteredMaximalFunction_congr_ae (hac.ae_le hfv)
  have hq' : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have key := lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp
    (T := fun g : E → ℝ => uncenteredMaximalFunction μ g) (ν := μ.withDensity w)
    (A₀ := 3 ^ finrank ℝ E) (B := 1) (d := q⁻¹) (e := 1 - q⁻¹)
    (fun g h hg _ => .of_forall fun y =>
      uncenteredMaximalFunction_add_le (hg.aestronglyMeasurable.mono_ac hac).eNorm y)
    (fun g hg c => by
      simp only [ENNReal.rpow_one]
      rw [withDensity_apply' w, lintegral_withDensity_eq_lintegral_mul₀'
        (measurable_uncenteredMaximalFunction μ w).aemeasurable hg.aestronglyMeasurable.eNorm]
      refine (mul_setLIntegral_lt_uncenteredMaximalFunction_le μ g w c).trans_eq ?_
      exact congrArg _ (lintegral_congr fun x => mul_comm _ _))
    (fun g _ => by
      filter_upwards [ae_le_eLpNormEssSup (f := uncenteredMaximalFunction μ g)
        (μ := μ.withDensity w)] with y hy
      rw [ENNReal.ofReal_one, one_mul]
      exact (eNorm_eq_self (uncenteredMaximalFunction μ g y) ▸ hy).trans
        (eLpNormEssSup_uncenteredMaximalFunction_withDensity_le g w))
    hv one_pos hq zero_le_one (inv_pos.2 hq₀) hq' (by linarith)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [hT, lintegral_congr_ae (hfv.mono fun x hx => by rw [hx])] at key
  refine key.trans_eq ?_
  congr 1
  rw [mul_left_comm, ← ENNReal.ofReal_mul' (by positivity), gamma_mul_rpow_mul_inv_rpow_neg_one hq,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_three,
    ← ENNReal.ofReal_mul (by positivity)]

variable (μ) in
/-- **The weighted strong-type `(p, p)` inequality for the uncentred maximal function**, with
constant `3 ^ (n / p) p'` in dimension `n`: for `1 < p < ∞` and every weight `w`,

`‖M_u f‖_{Lᵖ(w)} ≤ 3 ^ (n / p) p / (p - 1) ‖f‖_{Lᵖ(M_u w)}`.

No hypothesis is needed on `f` or on `w`. -/
theorem eLpNorm_uncenteredMaximalFunction_withDensity_le (f : E → F) (w : E → ℝ≥0∞)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredMaximalFunction μ f) p (μ.withDensity w) ≤
      ENNReal.ofReal (3 ^ ((finrank ℝ E : ℝ) / p.toReal) * (p.toReal / (p.toReal - 1))) *
        eLpNorm f p (μ.withDensity (uncenteredMaximalFunction μ w)) := by
  obtain hμw | hac := withDensity_eq_zero_or_absolutelyContinuous (μ := μ) w
  · rw [hμw, eLpNorm_measure_zero]
    exact zero_le
  set μ' := μ.withDensity (uncenteredMaximalFunction μ w)
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr : 0 < p.toReal / (p.toReal - 1) := div_pos (by linarith) (sub_pos.2 hq)
  -- If `f ∉ Lᵖ(M_u w)`, the right-hand side is infinite.
  by_cases hfin : eLpNorm f p μ' = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hf : MemLp f (ENNReal.ofReal p.toReal) μ' := by
    rw [ENNReal.ofReal_toReal hp_top]
    exact lt_top_iff_ne_top.2 hfin
  have hroot : ((p.toReal / (p.toReal - 1)) ^ p.toReal) ^ (1 / p.toReal) =
      p.toReal / (p.toReal - 1) := by
    rw [one_div, Real.rpow_rpow_inv hr.le (by positivity)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, uncenteredMaximalFunction μ f x ^ p.toReal ∂μ.withDensity w) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (3 ^ finrank ℝ E * (p.toReal / (p.toReal - 1)) ^ p.toReal) *
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ') ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_rpow_uncenteredMaximalFunction_withDensity_le f w hq hac hf)
          (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_three, hroot, mul_one_div]

variable (μ) in
/-- **The strong-type `(p, p)` inequality for the uncentred maximal function**, with constant
`3 ^ (n / p) p'` in dimension `n`: for `1 < p < ∞`,

`‖M_u f‖_p ≤ 3 ^ (n / p) p / (p - 1) ‖f‖_p`.

This is the weight `w = 1` in `TauCeti.eLpNorm_uncenteredMaximalFunction_withDensity_le`, whose
maximal function is at most `1`. -/
theorem eLpNorm_uncenteredMaximalFunction_le (f : E → F) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredMaximalFunction μ f) p μ ≤
      ENNReal.ofReal (3 ^ ((finrank ℝ E : ℝ) / p.toReal) * (p.toReal / (p.toReal - 1))) *
        eLpNorm f p μ := by
  have h := eLpNorm_uncenteredMaximalFunction_withDensity_le μ f 1 hp hp_top
  rw [withDensity_one] at h
  refine h.trans ?_
  gcongr
  refine (withDensity_mono (.of_forall fun x => ?_)).trans_eq withDensity_one
  exact (uncenteredMaximalFunction_const_le μ (1 : ℝ≥0∞) x).trans_eq (eNorm_eq_self 1)

end StrongType

end TauCeti
