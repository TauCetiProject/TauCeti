/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
-- `TauCeti.MeasureTheory.Covering.FiniteVitali` is imported privately: it supplies the selection
-- `TauCeti.exists_disjoint_subfamily_covering_enlargement_ball_finset`, used only in a proof.
import TauCeti.MeasureTheory.Covering.FiniteVitali
-- `TauCeti.MeasureTheory.Integral.Average` is imported privately: it supplies
-- `TauCeti.mul_measure_le_setLIntegral_of_le_setLAverage`, used only in a proof.
import TauCeti.MeasureTheory.Integral.Average
-- `TauCeti.MeasureTheory.Integral.MaximalFunction.Uncentered.StrongType` is imported privately: it
-- supplies the interpolation step `TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_weakType`, used
-- only in a proof.
import TauCeti.MeasureTheory.Integral.MaximalFunction.Uncentered.StrongType

/-!
# Weighted estimates for the uncentred maximal function

This file proves the weighted maximal inequality of Fefferman and Stein for the uncentred
Hardy–Littlewood maximal function `M_u` (`TauCeti.uncenteredMaximalFunction`), with explicit
constants. A weight is any function `w` with values in `ℝ≥0∞`, and the weighted measure of a set
`S` is `∫⁻ x in S, w x ∂μ`, that is, `(μ.withDensity w) S`. Besides the two endpoint estimates
below, it proves the weighted strong-type `(p, p)` bounds for `1 < p < ∞`, by Marcinkiewicz
interpolation.

* **Weak type `(1, 1)`** (`TauCeti.mul_withDensity_lt_uncenteredMaximalFunction_le`): for an
  additive Haar measure `μ` on a real normed space of dimension `n`, every weight `w`, every `f`
  and every `t`,

  `t * (μ.withDensity w) {x | t < M_u f x} ≤ 3 ^ n * ∫⁻ x, ‖f x‖ₑ ∂(μ.withDensity (M_u w))`.

  The weight `w = 1` gives the unweighted bound `t * μ {t < M_u f} ≤ 3 ^ n * ∫⁻ ‖f‖ₑ`
  (`TauCeti.mul_measure_lt_uncenteredMaximalFunction_le`). In norm form
  (`TauCeti.eLorentzNorm_uncenteredMaximalFunction_withDensity_le`,
  `TauCeti.eLorentzNorm_uncenteredMaximalFunction_le`), the weak `L¹` norm
  `TauCeti.eLorentzNorm · 1 ∞` satisfies `‖M_u f‖_{L^{1,∞}(w)} ≤ 3 ^ n ‖f‖_{L¹(M_u w)}`.
* **Type `(∞, ∞)`** (`TauCeti.eLpNormEssSup_uncenteredMaximalFunction_withDensity_le`): for a
  measure `μ` on a proper metric space that is finite on compact sets, the essential supremum of
  `M_u f` for `μ.withDensity w` is at most that of `f` for `μ.withDensity (M_u w)`, with
  constant `1`.
* **Strong type `(p, p)`** (`TauCeti.eLpNorm_uncenteredMaximalFunction_withDensity_le`): for an
  additive Haar measure `μ` in dimension `n`, `1 < p < ∞`, every weight `w` and every `f`,

  `‖M_u f‖_{Lᵖ(w)} ≤ 3 ^ (n / p) p' ‖f‖_{Lᵖ(M_u w)}`, where `p' = p / (p - 1)`.

  The weight `w = 1` gives the unweighted bound `‖M_u f‖_p ≤ 3 ^ (n / p) p' ‖f‖_p`
  (`TauCeti.eLpNorm_uncenteredMaximalFunction_le`).
* **Convergence** (`TauCeti.tendstoInMeasure_toReal_uncenteredMaximalFunction`,
  `TauCeti.exists_seq_tendsto_ae_uncenteredMaximalFunction`): if `h n → 0` in `Lᵖ`, `1 ≤ p < ∞`,
  then `M_u (h n) → 0` in measure, and almost everywhere along a subsequence.

The weak-type constant `3 ^ n` comes from the exact Vitali selection for finite families of balls
(`TauCeti.exists_disjoint_subfamily_covering_enlargement_ball_finset`). The superlevel set
`{t < M_u f}` is open, and every compact subset of it is covered by finitely many balls on which
the average of `‖f‖ₑ` exceeds `t`. Choose a disjoint subfamily whose triples cover the compact set.
On a chosen ball `B`, the `w`-mass of its triple `3B` is `3 ^ n μ(B)` times the average `a` of
`w` over `3B`, which is at most `M_u w` at every point of `B`; so `a • μ` is at most
`μ.withDensity (M_u w)` on `B`, and no measurability of `f` is needed. The centred estimate
`TauCeti.mul_setLIntegral_lt_maximalFunction_le` uses the Vitali selection for arbitrary families
instead, at the cost of the constant `5 ^ n`.

The `L^∞` bound rests on the dichotomy that `M_u w` either vanishes nowhere or `w` has integral
zero (`TauCeti.lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero`). In the first case
`μ.withDensity (M_u w)` has the same null sets as `μ`; in the second the weighted measure vanishes.

If `μ.withDensity w = 0`, the strong-type bound is immediate. Otherwise
`μ ≪ μ.withDensity (M_u w)`, so the weak-type bound with constant `3 ^ n` gives the strong-type
bound by Marcinkiewicz
interpolation with the `L^∞` bound
(`TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_weakType`). The `p`-th power of its constant is
`3 ^ n (p / (p - 1)) ^ p`.

On `Fin d → ℝ` with its sup norm and Lebesgue measure, balls are open axis-parallel cubes and
the dimension is `d`, so `M_u` is the uncentred cube maximal function. The three estimates above
are then the weighted cube maximal inequalities of Fefferman and Stein, with constants `3 ^ d`
(weak type), `3 ^ (d / p) p'` (strong type) and `1` (type `(∞, ∞)`).

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), Lemma 1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Theorem 2.3.2.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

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
        lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero
          (fun _ ↦ measure_ball_lt_top.ne) hx₀
    left
    rw [← Measure.measure_univ_eq_zero, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, hw]
  · push Not at hzero
    right
    exact withDensity_absolutelyContinuous' (measurable_uncenteredMaximalFunction μ w).aemeasurable
      (.of_forall hzero)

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

/-- The input measure of the weighted estimates for the constant weight `1` is at most `μ`, since
the uncentred maximal function of `1` is at most `1`. -/
private theorem withDensity_uncenteredMaximalFunction_one_le :
    μ.withDensity (uncenteredMaximalFunction μ (1 : X → ℝ≥0∞)) ≤ μ := by
  refine (withDensity_mono (.of_forall fun x => ?_)).trans_eq withDensity_one
  exact (uncenteredMaximalFunction_const_le μ (1 : ℝ≥0∞) x).trans_eq (eNorm_eq_self 1)

end PseudoMetricSpace

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On a ball `B = B(y, r)` over which the average of `‖f‖ₑ` exceeds `t`, `t` times the `w`-mass
of the threefold enlargement `3B` is at most `3 ^ n` times the integral of `‖f‖ₑ` over `B` for the
input measure `μ.withDensity (M_u w)`: the average `a` of `w` over `3B` is at most `M_u w` at every
point of `B`, so `a • μ` is at most `μ.withDensity (M_u w)` on `B`. -/
private theorem mul_withDensity_ball_three_mul_le (f : E → F) (w : E → ℝ≥0∞) {t : ℝ≥0∞} {y : E}
    {r : ℝ} (hr : 0 < r) (ht : t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ) :
    t * μ.withDensity w (ball y (3 * r)) ≤
      3 ^ finrank ℝ E *
        ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ.withDensity (uncenteredMaximalFunction μ w) := by
  have hμ : μ (ball y (3 * r)) = 3 ^ finrank ℝ E * μ (ball y r) := by
    rw [Measure.addHaar_ball_mul_of_pos μ y three_pos, Measure.addHaar_ball_center μ y,
      ENNReal.ofReal_pow zero_le_three, ENNReal.ofReal_ofNat]
  have htB : t * μ (ball y r) ≤ ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ :=
    mul_measure_le_setLIntegral_of_le_setLAverage ht.le
  set a := ⨍⁻ z in ball y (3 * r), w z ∂μ
  -- On `B`, the constant density `a` is dominated by the density `M_u w`.
  have hle : a • μ.restrict (ball y r) ≤
      (μ.withDensity (uncenteredMaximalFunction μ w)).restrict (ball y r) := by
    rw [restrict_withDensity measurableSet_ball, ← withDensity_const]
    refine withDensity_mono ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz => ?_))
    simpa only [eNorm_eq_self, a] using setLAverage_le_uncenteredMaximalFunction μ w
      (ball_subset_ball (by linarith) hz)
  calc t * μ.withDensity w (ball y (3 * r)) = t * (μ (ball y (3 * r)) * a) := by
        rw [withDensity_apply _ measurableSet_ball,
          measure_mul_setLAverage _ measure_ball_lt_top.ne]
    _ = 3 ^ finrank ℝ E * (t * μ (ball y r) * a) := by rw [hμ]; ring
    _ ≤ 3 ^ finrank ℝ E * ((∫⁻ z in ball y r, ‖f z‖ₑ ∂μ) * a) := by gcongr
    _ = 3 ^ finrank ℝ E * ∫⁻ z, ‖f z‖ₑ ∂(a • μ.restrict (ball y r)) := by
        rw [lintegral_smul_measure, smul_eq_mul, mul_comm a]
    _ ≤ 3 ^ finrank ℝ E *
          ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ.withDensity (uncenteredMaximalFunction μ w) := by
        gcongr 3 ^ finrank ℝ E * ?_
        exact lintegral_mono' hle le_rfl

/-- The weighted weak-type estimate on a compact subset `K` of the superlevel set
`{t < M_u f}`: finitely many balls with average of `‖f‖ₑ` above `t` cover `K`, and a disjoint
subfamily of them has threefold enlargements covering `K`. -/
private theorem mul_withDensity_le_of_isCompact (f : E → F) (w : E → ℝ≥0∞) {t : ℝ≥0∞}
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ {x | t < uncenteredMaximalFunction μ f x}) :
    t * μ.withDensity w K ≤
      3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ.withDensity (uncenteredMaximalFunction μ w) := by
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
  have hball (j) (hj : j ∈ J) := mul_withDensity_ball_three_mul_le (μ := μ) f w
    (pos_of_mem_ball (hpx j (hTK j (hJT hj)))) (hpt j (hTK j (hJT hj)))
  set ν := μ.withDensity (uncenteredMaximalFunction μ w)
  calc t * μ.withDensity w K
      ≤ t * μ.withDensity w (⋃ j ∈ J, ball (p j).1 (3 * (p j).2)) := by gcongr
    _ ≤ ∑ j ∈ J, t * μ.withDensity w (ball (p j).1 (3 * (p j).2)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact measure_biUnion_finset_le J _
    _ ≤ ∑ j ∈ J, 3 ^ finrank ℝ E * ∫⁻ z in ball (p j).1 (p j).2, ‖f z‖ₑ ∂ν :=
        Finset.sum_le_sum hball
    _ = 3 ^ finrank ℝ E * ∫⁻ z in ⋃ j ∈ J, ball (p j).1 (p j).2, ‖f z‖ₑ ∂ν := by
        rw [lintegral_biUnion_finset hJd (fun _ _ => measurableSet_ball), Finset.mul_sum]
    _ ≤ 3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂ν := by
        gcongr 3 ^ finrank ℝ E * ?_
        exact setLIntegral_le_lintegral _ _

variable (μ) in
/-- **The weighted weak-type `(1, 1)` inequality for the uncentred maximal function**, with the
constant `3 ^ n` of the finite Vitali selection: for every weight `w`, `t` times the
`μ.withDensity w`-measure of the set where the uncentred maximal function of `f` exceeds `t` is at
most `3 ^ n` times the integral of `‖f‖ₑ` for the measure `μ.withDensity (M_u w)`:

`t * (μ.withDensity w) {x | t < M_u f x} ≤ 3 ^ n * ∫⁻ x, ‖f x‖ₑ ∂(μ.withDensity (M_u w))`.

No hypothesis is needed on `f` or on `w`. The right-hand integral is at most
`∫⁻ x, ‖f x‖ₑ * M_u w x ∂μ` (`MeasureTheory.lintegral_withDensity_le_lintegral_mul`), with
equality when `‖f‖ₑ` is measurable (`MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀'`). -/
theorem mul_withDensity_lt_uncenteredMaximalFunction_le (f : E → F) (w : E → ℝ≥0∞)
    (t : ℝ≥0∞) :
    t * μ.withDensity w {x | t < uncenteredMaximalFunction μ f x} ≤
      3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ.withDensity (uncenteredMaximalFunction μ w) := by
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
  rw [← hKun, hKmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => mul_withDensity_le_of_isCompact f w
    ((isCompact_closedBall 0 n).inter_left (hCc n)) (inter_subset_left.trans (hCU n))

variable (μ) in
/-- **The weak-type `(1, 1)` inequality for the uncentred maximal function**, with constant
`3 ^ n` in dimension `n`: the measure of the set where the uncentred maximal function of `f`
exceeds `t`, multiplied by `t`, is at most `3 ^ n` times the integral of `‖f‖`. This is the
weight `w = 1` in `TauCeti.mul_withDensity_lt_uncenteredMaximalFunction_le`, whose maximal
function is at most `1`. -/
theorem mul_measure_lt_uncenteredMaximalFunction_le (f : E → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredMaximalFunction μ f x} ≤ 3 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have h := mul_withDensity_lt_uncenteredMaximalFunction_le μ f 1 t
  rw [withDensity_one] at h
  exact h.trans (by gcongr; exact withDensity_uncenteredMaximalFunction_one_le)

variable [TopologicalSpace F]

variable (μ) in
/-- **The weighted weak `L¹` bound for the uncentred maximal function**, with constant `3 ^ n` in
dimension `n`: for every weight `w`, the weak `L¹` norm of `M_u f` for `μ.withDensity w` is at most
`3 ^ n` times the `L¹` norm of `f` for `μ.withDensity (M_u w)`:

`‖M_u f‖_{L^{1,∞}(w)} ≤ 3 ^ n ‖f‖_{L¹(M_u w)}`.

The weak `L¹` norm is `TauCeti.eLorentzNorm · 1 ∞`, which is the supremum of
`c * (μ.withDensity w) {c < M_u f}` over all heights `c`
(`TauCeti.eLorentzNorm_top_eq_iSup_mul_measure_rpow`). No hypothesis is needed on `f` or on `w`. -/
theorem eLorentzNorm_uncenteredMaximalFunction_withDensity_le (f : E → F) (w : E → ℝ≥0∞) :
    eLorentzNorm (uncenteredMaximalFunction μ f) 1 ∞ (μ.withDensity w) ≤
      3 ^ finrank ℝ E * eLpNorm f 1 (μ.withDensity (uncenteredMaximalFunction μ w)) := by
  have h := eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le one_pos
    (measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable fun t _ => by
      simpa only [ENNReal.rpow_one, eNorm_eq_self] using
        mul_withDensity_lt_uncenteredMaximalFunction_le μ f w (ENNReal.ofReal t)
  rw [ENNReal.ofReal_one, ENNReal.rpow_one] at h
  exact h.trans (by gcongr; exact lintegral_eNorm_le_eLpNorm_one)

variable (μ) in
/-- **The weak `L¹` bound for the uncentred maximal function**, with constant `3 ^ n` in
dimension `n`: `‖M_u f‖_{L^{1,∞}} ≤ 3 ^ n ‖f‖_{L¹}`. This is the weight `w = 1` in
`TauCeti.eLorentzNorm_uncenteredMaximalFunction_withDensity_le`, whose maximal function is at
most `1`. -/
theorem eLorentzNorm_uncenteredMaximalFunction_le (f : E → F) :
    eLorentzNorm (uncenteredMaximalFunction μ f) 1 ∞ μ ≤ 3 ^ finrank ℝ E * eLpNorm f 1 μ := by
  have h := eLorentzNorm_uncenteredMaximalFunction_withDensity_le μ f 1
  rw [withDensity_one] at h
  exact h.trans (by gcongr; exact withDensity_uncenteredMaximalFunction_one_le)

end Haar

/-! ### The weighted strong-type `(p, p)` bound -/

section StrongType

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E}
  [μ.IsAddHaarMeasure]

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
  convert eLpNorm_uncenteredMaximalFunction_le_of_weakType (A := 3 ^ finrank ℝ E) hac
    (pow_ne_zero _ three_ne_zero)
    (fun g _ c => by
      simpa only [ENNReal.coe_pow, ENNReal.coe_ofNat] using
        mul_withDensity_lt_uncenteredMaximalFunction_le μ g w c) f hp hp_top using 4
  rw [NNReal.coe_pow, NNReal.coe_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_three,
    mul_one_div]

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
  exact h.trans (by gcongr; exact withDensity_uncenteredMaximalFunction_one_le)

/-! ### Maximal functions of `Lᵖ`-convergent sequences -/

/-- If `h n → 0` in `Lᵖ` for some `1 ≤ p < ∞`, then the uncentred maximal functions of `h n`,
as real functions, tend to `0` in measure. This uses the strong-type `(p, p)` bound for `p > 1` and
the weak-type `(1, 1)` bound for `p = 1`. -/
theorem tendstoInMeasure_toReal_uncenteredMaximalFunction {h : ℕ → E → F} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hh : Tendsto (fun n ↦ eLpNorm (h n) p μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n x ↦ (uncenteredMaximalFunction μ (h n) x).toReal) atTop 0 := by
  have hle (n : ℕ) (x : E) :
      ‖(uncenteredMaximalFunction μ (h n) x).toReal‖ₑ ≤ uncenteredMaximalFunction μ (h n) x := by
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  rcases hp.eq_or_lt with rfl | hp₁
  · -- The weak-type `(1, 1)` bound.
    refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
    have hε₂ : ε / 2 ≠ 0 := by simpa using hε.ne'
    have hbd (n : ℕ) : μ {x | ε ≤ edist (uncenteredMaximalFunction μ (h n) x).toReal 0} ≤
        3 ^ finrank ℝ E * eLpNorm (h n) 1 μ / (ε / 2) := by
      calc μ {x | ε ≤ edist (uncenteredMaximalFunction μ (h n) x).toReal 0}
          ≤ μ {x | ε / 2 < uncenteredMaximalFunction μ (h n) x} := measure_mono fun x hx ↦ by
            have hx' : ε ≤ ‖(uncenteredMaximalFunction μ (h n) x).toReal‖ₑ := by
              simpa [eDist_eq_eNorm_sub] using hx
            exact (ENNReal.half_lt_self hε.ne' hε_top).trans_le (hx'.trans (hle n x))
        _ ≤ 3 ^ finrank ℝ E * eLpNorm (h n) 1 μ / (ε / 2) := by
          rw [ENNReal.le_div_iff_mul_le (.inl hε₂) (.inl (by simpa using hε_top)), mul_comm]
          exact (mul_measure_lt_uncenteredMaximalFunction_le μ (h n) (ε / 2)).trans
            (mul_le_mul_right lintegral_eNorm_le_eLpNorm_one _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      hbd
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul hh (.inr (by simp))) (.inr (ENNReal.inv_ne_top.2 hε₂))
  · -- The strong-type `(p, p)` bound.
    have hC := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal
      (3 ^ ((finrank ℝ E : ℝ) / p.toReal) * (p.toReal / (p.toReal - 1)))) hh
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hC
    refine tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp₁).ne' ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [sub_zero]
    exact (eLpNorm_mono_eNorm
      (measurable_uncenteredMaximalFunction μ (h n)).ennreal_toReal.aestronglyMeasurable
      fun x ↦ (hle n x).trans_eq (eNorm_eq_self _).symm).trans
      (eLpNorm_uncenteredMaximalFunction_le μ (h n) hp₁ hp_top)

/-- If `h n → 0` in `Lᵖ` for some `1 ≤ p < ∞`, then along a subsequence the uncentred maximal
functions of `h n` tend to `0` almost everywhere. -/
theorem exists_seq_tendsto_ae_uncenteredMaximalFunction {h : ℕ → E → F} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hh : Tendsto (fun n ↦ eLpNorm (h n) p μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ uncenteredMaximalFunction μ (h (ns k)) x) atTop (𝓝 0) := by
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_toReal_uncenteredMaximalFunction hp hp_top hh).exists_seq_tendsto_ae
  -- The maximal function of an `Lᵖ` function is finite almost everywhere.
  have hfin : ∀ᵐ x ∂μ, ∀ n, eLpNorm (h n) p μ ≠ ∞ → uncenteredMaximalFunction μ (h n) x < ∞ := by
    refine ae_all_iff.2 fun n ↦ ?_
    by_cases hn : eLpNorm (h n) p μ = ∞
    · exact .of_forall fun _ hn' ↦ absurd hn hn'
    · filter_upwards [ae_uncenteredMaximalFunction_lt_top_of_eLpNorm_ne_top μ (h n) hn hp]
        with x hx _ using hx
  have hev : ∀ᶠ k in atTop, eLpNorm (h (ns k)) p μ ≠ ∞ :=
    ((hh.comp hns.tendsto_atTop).eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono
      fun _ hk ↦ hk.ne
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hfin] with x hx hxfin
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact .of_forall fun _ ↦ le_top
  filter_upwards [hx.eventually (gt_mem_nhds (ENNReal.toReal_pos hε.ne' hε_top)), hev]
    with k hk hk'
  exact (ENNReal.toReal_le_toReal (hxfin _ hk').ne hε_top).1 hk.le

end StrongType

end TauCeti
