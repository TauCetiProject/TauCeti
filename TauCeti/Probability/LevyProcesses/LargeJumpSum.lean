/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# The large-jump sum of a Poisson random measure

For a random measure `N` on `ℝ≥0 × ℝ`, the large-jump sum is
`L_t = ∫_{(0,t] × {|r| > 1}} r N(ds, dr)`, the sum of the marks `r` with `|r| > 1` of the points
`(s, r)` of `N` with `s ∈ (0, t]` (`TauCeti.Probability.largeJumpSum`). It is the process `L` of
the Lévy–Itô decomposition `X = G + M + L`.

When `N` is a Poisson random measure of intensity `ds ⊗ ν(dr)`, with `ν` s-finite and
`ν {r | 1 < |r|} < ∞` (as for every Lévy measure, by
`TauCeti.LevyTriplet.measure_abs_gt_lt_top`), `L` is a Lévy process
(`TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_largeJumpSum`):

* almost surely the marks are integrable on every `(0, t] × {|r| > 1}`, by the integrability
  dichotomy for Poisson integrals, and then every path is càdlàg by dominated convergence;
* the increment over `(s, t]` is almost surely the integral against `N` restricted to
  `(s, t] × {|r| > 1}`, so increments over disjoint intervals are independent;
* restricting `N` to times `u ≥ s` and shifting them by `-s` gives a Poisson random measure of the
  same intensity, so the increments are stationary;
* `L_t ≠ L_u` forces a point of `N` in a strip of intensity `|t - u| ν {r | 1 < |r|}`, which gives
  continuity in probability.

The pathwise step is `MeasureTheory.isCadlag_setIntegral_Ioc_prod`: for any measure `μ` on
`ℝ≥0 × E` and `g` integrable on every `(0, t] × B`, the function `t ↦ ∫_{(0,t] × B} g dμ` is
càdlàg, with left limit `∫_{(0,t) × B} g dμ` at `t`.

## Main results

* `TauCeti.Probability.largeJumpSum`: the large-jump sum.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_integrableOn_snd_Ioc_prod`: the marks in
  a set `B` with `ν B < ∞` are almost surely integrable on every bounded time window.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_isCadlag_largeJumpSum`: almost every path is
  càdlàg.
* `TauCeti.Probability.IsPoissonRandomMeasure.hasIndepIncrements_largeJumpSum` and
  `TauCeti.Probability.IsPoissonRandomMeasure.identDistrib_largeJumpSum_add_sub`: independent and
  stationary increments.
* `TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_largeJumpSum`: `L` is a Lévy process.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, the proof
  of Theorem 7.5 and Theorem 9.12.
* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by
  P. Ouwehand as *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 3.12.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)}
  {ν : Measure ℝ}

/-- The **large-jump sum** of a random measure `N` on `ℝ≥0 × ℝ`: the sum
`L_t = ∫_{(0,t] × {|r| > 1}} r N(ds, dr)` of the marks `r` with `|r| > 1` of the points `(s, r)`
of `N ω` with `s ∈ (0, t]`. With Mathlib's convention it is `0` when the marks are not integrable
on that window. -/
def largeJumpSum (N : Ω → Measure (ℝ≥0 × ℝ)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ p in Ioc 0 t ×ˢ {r : ℝ | 1 < |r|}, p.2 ∂N ω

theorem largeJumpSum_def (t : ℝ≥0) (ω : Ω) :
    largeJumpSum N t ω = ∫ p in Ioc 0 t ×ˢ {r : ℝ | 1 < |r|}, p.2 ∂N ω :=
  (rfl)

/-- The large-jump sum vanishes at time `0`. -/
@[simp]
theorem largeJumpSum_zero : largeJumpSum N 0 = 0 := by
  ext ω
  simp [largeJumpSum]

private theorem measurableSet_one_lt_abs : MeasurableSet {r : ℝ | 1 < |r|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

/-- Each value of the large-jump sum of a measurable random measure is measurable. -/
theorem measurable_largeJumpSum (hN : Measurable N) (t : ℝ≥0) :
    Measurable (largeJumpSum N t) :=
  measurable_snd.stronglyMeasurable.integral_measure.measurable.comp
    ((Measure.measurable_restrict (measurableSet_Ioc.prod measurableSet_one_lt_abs)).comp hN)

/-- When the large marks of `N ω` are integrable on `(0, t] × {|r| > 1}`, the increment of the
large-jump sum over `(s, t]` is the integral of the mark over `(s, t] × {|r| > 1}`. -/
theorem largeJumpSum_sub_largeJumpSum {s t : ℝ≥0} (hst : s ≤ t) {ω : Ω}
    (hω : IntegrableOn (fun p : ℝ≥0 × ℝ ↦ p.2) (Ioc 0 t ×ˢ {r : ℝ | 1 < |r|}) (N ω)) :
    largeJumpSum N t ω - largeJumpSum N s ω =
      ∫ p in Ioc s t ×ˢ {r : ℝ | 1 < |r|}, p.2 ∂N ω := by
  have hU : Ioc 0 t ×ˢ {r : ℝ | 1 < |r|} =
      Ioc 0 s ×ˢ {r : ℝ | 1 < |r|} ∪ Ioc s t ×ˢ {r : ℝ | 1 < |r|} := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc zero_le hst]
  rw [hU] at hω
  rw [largeJumpSum_def, largeJumpSum_def, hU,
    setIntegral_union ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_left _ _)
      (measurableSet_Ioc.prod measurableSet_one_lt_abs) (hω.mono_set subset_union_left)
      (hω.mono_set subset_union_right), add_sub_cancel_left]

variable [SFinite ν]

/-- Almost surely, the marks of a Poisson random measure of intensity `ds ⊗ ν` are integrable on
every window `(0, t] × B`, for a measurable set `B` with `ν B < ∞`. -/
theorem IsPoissonRandomMeasure.ae_forall_integrableOn_snd_Ioc_prod
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {B : Set ℝ} (hB : MeasurableSet B)
    (hν : ν B < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × ℝ ↦ p.2) (Ioc 0 t ×ˢ B) (N ω) := by
  have hT (T : ℕ) : ∀ᵐ ω ∂P,
      IntegrableOn (fun p : ℝ≥0 × ℝ ↦ p.2) (Ioc 0 (T : ℝ≥0) ×ˢ B) (N ω) := by
    have hs : MeasurableSet (Ioc 0 (T : ℝ≥0) ×ˢ B) := measurableSet_Ioc.prod hB
    -- The truncated integrand `min (|r| 1_{(0,T] × B}, 1)` is at most `1_{(0,T] × B}`.
    have hfin : ∫⁻ p, min ‖(Ioc 0 (T : ℝ≥0) ×ˢ B).indicator (fun p : ℝ≥0 × ℝ ↦ p.2) p‖ₑ 1
        ∂(nnvolume.prod ν) < ∞ := by
      calc _ ≤ ∫⁻ p, (Ioc 0 (T : ℝ≥0) ×ˢ B).indicator 1 p ∂(nnvolume.prod ν) :=
            lintegral_mono fun p ↦ by
              by_cases hp : p ∈ Ioc 0 (T : ℝ≥0) ×ˢ B <;> simp [hp]
        _ = (T : ℝ≥0∞) * ν B := by
            rw [lintegral_indicator_one hs, Measure.nnvolume_prod_Ioc, tsub_zero,
              ENNReal.coe_natCast]
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top T) hν
    filter_upwards [(hN.integrable_dichotomy
      (measurable_snd.indicator hs).aestronglyMeasurable).1 hfin] with ω hω
    exact (integrable_indicator_iff hs).1 hω
  filter_upwards [ae_all_iff.2 hT] with ω hω t
  obtain ⟨T, hT⟩ := exists_nat_ge t
  exact (hω T).mono_set (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)

/-- Almost every path of the large-jump sum of a Poisson random measure of intensity `ds ⊗ ν` is
càdlàg, when `ν {r | 1 < |r|} < ∞`. -/
theorem IsPoissonRandomMeasure.ae_isCadlag_largeJumpSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : ν {r : ℝ | 1 < |r|} < ∞) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ largeJumpSum N t ω := by
  filter_upwards [hN.ae_forall_integrableOn_snd_Ioc_prod measurableSet_one_lt_abs hν] with ω hω
  exact isCadlag_setIntegral_Ioc_prod measurableSet_one_lt_abs hω

/-- The large-jump sum of a Poisson random measure of intensity `ds ⊗ ν` has independent
increments, when `ν {r | 1 < |r|} < ∞`: increments over disjoint intervals are almost surely
integrals against the restrictions of `N` to disjoint strips. -/
theorem IsPoissonRandomMeasure.hasIndepIncrements_largeJumpSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : ν {r : ℝ | 1 < |r|} < ∞) :
    HasIndepIncrements (largeJumpSum N) P := by
  intro n t ht
  have hd : Pairwise (Disjoint on
      fun i : Fin n ↦ Ioc (t i.castSucc) (t i.succ) ×ˢ {r : ℝ | 1 < |r|}) := by
    intro i j hij
    wlog h : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
    exact (Ioc_disjoint_Ioc_of_le (ht (Fin.succ_le_castSucc_iff.2 h))).set_prod_left _ _
  have hind := (hN.iIndepFun_restrict (fun i ↦ measurableSet_Ioc.prod measurableSet_one_lt_abs)
    hd).comp (fun _ μ ↦ ∫ p, p.2 ∂μ)
      fun _ ↦ measurable_snd.stronglyMeasurable.integral_measure.measurable
  refine hind.congr fun i ↦ ?_
  filter_upwards [hN.ae_forall_integrableOn_snd_Ioc_prod measurableSet_one_lt_abs hν] with ω hω
  exact (largeJumpSum_sub_largeJumpSum (ht (Fin.castSucc_le_succ i)) (hω _)).symm

/-- The large-jump sum of a Poisson random measure of intensity `ds ⊗ ν` has stationary
increments, when `ν {r | 1 < |r|} < ∞`: `L (s + t) - L s` has the law of `L t`. -/
theorem IsPoissonRandomMeasure.identDistrib_largeJumpSum_add_sub
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : ν {r : ℝ | 1 < |r|} < ∞)
    (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ largeJumpSum N (s + t) ω - largeJumpSum N s ω) (largeJumpSum N t)
      P P := by
  have hσ : Measurable (Prod.map (· - s) id : ℝ≥0 × ℝ → ℝ≥0 × ℝ) :=
    (by fun_prop : Measurable fun u : ℝ≥0 ↦ u - s).prodMap measurable_id
  have hC : MeasurableSet (Ici s ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have hS : MeasurableSet (Ioc 0 t ×ˢ {r : ℝ | 1 < |r|}) :=
    measurableSet_Ioc.prod measurableSet_one_lt_abs
  -- `N` restricted to times `u ≥ s` and shifted by `-s` is Poisson with the same intensity.
  have hNs := (hN.restrict hC).map hσ
  rw [Measure.map_prodMap_sub_restrict_Ici_nnvolume_prod] at hNs
  have hid := (hNs.identDistrib hN).comp
    (measurable_snd.stronglyMeasurable.integral_measure.measurable.comp
      (Measure.measurable_restrict hS))
  refine (IdentDistrib.of_ae_eq ((measurable_largeJumpSum hN.measurable _).sub
    (measurable_largeJumpSum hN.measurable _)).aemeasurable ?_).trans hid
  filter_upwards [hN.ae_forall_integrableOn_snd_Ioc_prod measurableSet_one_lt_abs hν] with ω hω
  have hpre : Prod.map (· - s) id ⁻¹' (Ioc 0 t ×ˢ {r : ℝ | 1 < |r|}) ∩ Ici s ×ˢ univ =
      Ioc s (s + t) ×ˢ {r : ℝ | 1 < |r|} := by
    ext ⟨u, r⟩
    simp only [mem_inter_iff, mem_preimage, Prod.map_fst, Prod.map_snd, mem_prod, mem_Ioc,
      mem_Ici, mem_univ, and_true, id_eq, tsub_pos_iff_lt, tsub_le_iff_left, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.1, h.1.2⟩, fun h ↦ ⟨h, h.1.1.le⟩⟩
  rw [Pi.sub_apply, largeJumpSum_sub_largeJumpSum le_self_add (hω _), Function.comp_apply,
    Function.comp_apply,
    setIntegral_map hS measurable_snd.aestronglyMeasurable hσ.aemeasurable,
    Measure.restrict_restrict (hσ hS), hpre]
  simp only [Prod.map_snd, id_eq]

/-- The large-jump sum of a Poisson random measure of intensity `ds ⊗ ν` is continuous in
probability, when `ν {r | 1 < |r|} < ∞`: `L t ≠ L u` forces a point of `N` in the strip between
`u` and `t`, of intensity `|t - u| ν {r | 1 < |r|}`. -/
theorem IsPoissonRandomMeasure.tendstoInMeasure_largeJumpSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : ν {r : ℝ | 1 < |r|} < ∞)
    (t : ℝ≥0) : TendstoInMeasure P (largeJumpSum N) (𝓝 t) (largeJumpSum N t) := by
  refine (tendstoInMeasure_const (largeJumpSum N t)).congr_of_tendsto_measure_ne ?_
  -- A jump between `a` and `b` happens with probability at most `(b - a) ν {r | 1 < |r|}`.
  have hle {a b : ℝ≥0} (hab : a ≤ b) :
      P {ω | largeJumpSum N b ω ≠ largeJumpSum N a ω} ≤
        ((b - a : ℝ≥0) : ℝ≥0∞) * ν {r : ℝ | 1 < |r|} := by
    have hS : MeasurableSet (Ioc a b ×ˢ {r : ℝ | 1 < |r|}) :=
      measurableSet_Ioc.prod measurableSet_one_lt_abs
    calc P {ω | largeJumpSum N b ω ≠ largeJumpSum N a ω}
        ≤ P {ω | 1 ≤ N ω (Ioc a b ×ˢ {r : ℝ | 1 < |r|})} := by
          refine measure_mono_ae ?_
          filter_upwards [hN.ae_forall_integrableOn_snd_Ioc_prod measurableSet_one_lt_abs hν,
            hN.ae_exists_eq_natCast hS (by
              rw [Measure.nnvolume_prod_Ioc]
              exact ENNReal.mul_lt_top ENNReal.coe_lt_top hν)] with ω hω ⟨k, hk⟩ hne
          simp only [hk, Nat.one_le_cast]
          refine Nat.one_le_iff_ne_zero.2 fun hk0 ↦ hne (sub_eq_zero.1 ?_)
          rw [largeJumpSum_sub_largeJumpSum hab (hω b)]
          exact setIntegral_measure_zero _ (by rw [hk, hk0, Nat.cast_zero])
      _ ≤ ∫⁻ ω, N ω (Ioc a b ×ˢ {r : ℝ | 1 < |r|}) ∂P := by
          simpa using mul_meas_ge_le_lintegral₀
            ((Measure.measurable_coe hS).comp hN.measurable).aemeasurable 1
      _ = ((b - a : ℝ≥0) : ℝ≥0∞) * ν {r : ℝ | 1 < |r|} := by
          rw [hN.lintegral_apply hS, Measure.nnvolume_prod_Ioc]
  have hle' (u : ℝ≥0) : P {ω | largeJumpSum N t ω ≠ largeJumpSum N u ω} ≤
      edist u t * ν {r : ℝ | 1 < |r|} := by
    rw [eDist_nnDist, NNReal.nnDist_eq]
    rcases le_total u t with hut | htu
    · refine (hle hut).trans ?_
      gcongr
      exact le_max_right _ _
    · simp_rw [ne_comm (a := largeJumpSum N t _)]
      refine (hle htu).trans ?_
      gcongr
      exact le_max_left _ _
  have hlim : Tendsto (fun u : ℝ≥0 ↦ edist u t * ν {r : ℝ | 1 < |r|}) (𝓝 t) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (tendsto_id.edist (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 ↦ t) (𝓝 t) (𝓝 t)))
      (Or.inr hν.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle'

/-- **The large-jump sum is a Lévy process.** For a Poisson random measure `N` on `ℝ≥0 × ℝ` of
intensity `ds ⊗ ν`, with `ν` s-finite and `ν {r | 1 < |r|} < ∞`, the process
`L_t = ∫_{(0,t] × {|r| > 1}} r N(ds, dr)` is a Lévy process. -/
theorem IsPoissonRandomMeasure.isLevyProcess_largeJumpSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : ν {r : ℝ | 1 < |r|} < ∞) :
    IsLevyProcess (largeJumpSum N) P where
  measurable := measurable_largeJumpSum hN.measurable
  ae_eval_zero := .of_forall fun ω ↦ by simp
  hasIndepIncrements := hN.hasIndepIncrements_largeJumpSum hν
  identDistrib_eval_add_sub := hN.identDistrib_largeJumpSum_add_sub hν
  tendstoInMeasure := hN.tendstoInMeasure_largeJumpSum hν
  ae_isCadlag := hN.ae_isCadlag_largeJumpSum hν

end TauCeti.Probability
