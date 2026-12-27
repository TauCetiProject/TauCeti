/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.PointProcess.Poisson.CharacteristicFunctional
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

More generally, for a random measure `N` on `ℝ≥0 × M`, a measurable set `B` of marks and a
measurable `f : M → ℝ`, consider the sum `t ↦ ∫_{(0,t] × B} f(z) N(ds, dz)` of `f` over the
marks in `B`. When `N` is a Poisson random measure of intensity `ds ⊗ ν(dz)`, with `ν` s-finite
and `ν B < ∞`, this is a Lévy process
(`TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_setIntegral_Ioc_prod`):

* almost surely `f` of the marks is integrable on every `(0, t] × B`, by the integrability
  dichotomy for Poisson integrals, and then every path is càdlàg by dominated convergence
  (`MeasureTheory.isCadlag_setIntegral_Ioc_prod`);
* the increment over `(s, t]` is almost surely the integral against `N` restricted to
  `(s, t] × B`, so increments over disjoint intervals are independent;
* restricting `N` to times `u ≥ s` and shifting them by `-s` gives a Poisson random measure of the
  same intensity, so the increments are stationary;
* a change between times `u` and `t` forces a point of `N` in a strip of intensity
  `|t - u| ν B`, which gives continuity in probability.

Since every Lévy measure gives finite mass to `{r | 1 < |r|}`
(`TauCeti.LevyTriplet.measure_abs_gt_lt_top`), the large-jump sum is a Lévy process
(`TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_largeJumpSum`), the case `M = ℝ`,
`f = id`.

## Main results

* `TauCeti.Probability.largeJumpSum`: the large-jump sum.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_isCadlag_setIntegral_Ioc_prod`: almost every
  path is càdlàg.
* `TauCeti.Probability.IsPoissonRandomMeasure.hasIndepIncrements_setIntegral_Ioc_prod` and
  `TauCeti.Probability.IsPoissonRandomMeasure.identDistrib_setIntegral_Ioc_prod_add_sub`:
  independent and stationary increments.
* `TauCeti.Probability.IsPoissonRandomMeasure.hasIndepIncrements_real_Ioc_prod`: the numbers of
  points with marks in finitely many sets have jointly independent increments.
* `TauCeti.Probability.IsPoissonRandomMeasure.tendstoInMeasure_setIntegral_Ioc_prod`: continuity
  in probability.
* `TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_setIntegral_Ioc_prod`: the sum of `f`
  over the marks in `B` is a Lévy process.
* `TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_largeJumpSum`: `L` is a Lévy process.
* `TauCeti.Probability.IsPoissonRandomMeasure.hasLevyTriplet_map_setIntegral_Ioc_prod` and
  `TauCeti.Probability.IsPoissonRandomMeasure.hasLevyTriplet_map_largeJumpSum`: the laws of these
  processes at time `t` are compound Poisson, with their Lévy–Khintchine triplets.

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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LargeJumpSum

variable {N : Ω → Measure (ℝ≥0 × ℝ)}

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
  (measurable_snd.stronglyMeasurable.setIntegral_measure hN
    (measurableSet_Ioc.prod measurableSet_one_lt_abs)).measurable

end LargeJumpSum

section Marks

variable {M : Type*} [MeasurableSpace M] {N : Ω → Measure (ℝ≥0 × M)} {ν : Measure M} [SFinite ν]
  {B : Set M} {f : M → ℝ}

/-- Almost every path of the sum of `f` over the marks in `B` of a Poisson random measure of
intensity `ds ⊗ ν` is càdlàg, when `ν B < ∞`. -/
theorem IsPoissonRandomMeasure.ae_isCadlag_setIntegral_Ioc_prod
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hf : Measurable f) (hB : MeasurableSet B)
    (hν : ν B < ∞) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ ∫ p in Ioc 0 t ×ˢ B, f p.2 ∂N ω := by
  filter_upwards [hN.ae_forall_integrableOn_Ioc_prod hf.aestronglyMeasurable hB hν] with ω hω
  exact isCadlag_setIntegral_Ioc_prod hB hω

/-- The sum of a vector-valued function `f` over the marks in `B` of a Poisson random measure of
intensity `ds ⊗ ν` has independent increments, when `ν B < ∞`. -/
theorem IsPoissonRandomMeasure.hasIndepIncrements_setIntegral_Ioc_prod {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {f : M → E} (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hf : Measurable f) (hB : MeasurableSet B) (hν : ν B < ∞) :
    HasIndepIncrements (fun t ω ↦ ∫ p in Ioc 0 t ×ˢ B, f p.2 ∂N ω) P := by
  intro n t ht
  -- The increments are almost surely integrals against `N` restricted to disjoint strips.
  have hd : Pairwise (Disjoint on fun i : Fin n ↦ Ioc (t i.castSucc) (t i.succ) ×ˢ B) := by
    intro i j hij
    have h := (Monotone.pairwise_disjoint_on_Ioc_succ ht).comp_of_injective
      (Fin.castSucc_injective n) hij
    simp only [onFun, Fin.orderSucc_castSucc] at h
    exact h.set_prod_left _ _
  have hind := (hN.iIndepFun_restrict (fun i ↦ measurableSet_Ioc.prod hB) hd).comp
    (fun _ μ ↦ ∫ p, f p.2 ∂μ) fun _ ↦
      (hf.comp measurable_snd).stronglyMeasurable.integral_measure.measurable
  refine hind.congr fun i ↦ ?_
  filter_upwards [hN.ae_forall_integrableOn_Ioc_prod hf.aestronglyMeasurable hB hν] with ω hω
  exact (setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod hB (ht (Fin.castSucc_le_succ i))
    (hω _)).symm

/-- The number of points in `(0, t] × B` of a Poisson random measure of intensity `ds ⊗ ν` has
independent increments, jointly for finitely many sets `B` of marks with `ν B < ∞`. -/
theorem IsPoissonRandomMeasure.hasIndepIncrements_real_Ioc_prod {ι : Type*} [Finite ι]
    {B : ι → Set M} (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hB : ∀ i, MeasurableSet (B i)) (hν : ∀ i, ν (B i) < ∞) :
    HasIndepIncrements (fun t ω i ↦ (N ω).real (Ioc 0 t ×ˢ B i)) P := by
  cases nonempty_fintype ι
  have hU : MeasurableSet (⋃ i, B i) := .iUnion hB
  have hνU : ν (⋃ i, B i) < ∞ :=
    (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ hν i)
  have hf : Measurable fun (r : M) i ↦ (B i).indicator (1 : M → ℝ) r :=
    Measurable.of_eval fun i ↦ measurable_one.indicator (hB i)
  -- The counts are the integrals of the vector of the indicators of the sets `B i`.
  refine (hN.hasIndepIncrements_setIntegral_Ioc_prod hf hU hνU).congr fun t ↦ ?_
  filter_upwards [hN.ae_forall_integrableOn_Ioc_prod hf.aestronglyMeasurable hU hνU] with ω hω
  funext i
  have hi (p : ℝ≥0 × M) : (B i).indicator (1 : M → ℝ) p.2 =
      (univ ×ˢ B i).indicator (1 : ℝ≥0 × M → ℝ) p := by
    by_cases hp : p.2 ∈ B i <;> simp [indicator, hp]
  rw [eval_integral fun j ↦ (hω t).eval j]
  simp only [hi]
  rw [integral_indicator_one (MeasurableSet.univ.prod (hB i)),
    measureReal_restrict_apply (MeasurableSet.univ.prod (hB i)), prod_inter_prod, univ_inter,
    inter_eq_left.2 (subset_iUnion B i)]

/-- The sum of `f` over the marks in `B` of a Poisson random measure of intensity `ds ⊗ ν` has
stationary increments, when `ν B < ∞`: its increment over `(s, s + t]` has the law of its value
at `t`. -/
theorem IsPoissonRandomMeasure.identDistrib_setIntegral_Ioc_prod_add_sub
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hf : Measurable f) (hB : MeasurableSet B)
    (hν : ν B < ∞) (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ ∫ p in Ioc 0 (s + t) ×ˢ B, f p.2 ∂N ω - ∫ p in Ioc 0 s ×ˢ B, f p.2 ∂N ω)
      (fun ω ↦ ∫ p in Ioc 0 t ×ˢ B, f p.2 ∂N ω) P P := by
  have hσ : Measurable (Prod.map (· - s) id : ℝ≥0 × M → ℝ≥0 × M) :=
    (by fun_prop : Measurable fun u : ℝ≥0 ↦ u - s).prodMap measurable_id
  have hC : MeasurableSet (Ici s ×ˢ (univ : Set M)) := measurableSet_Ici.prod .univ
  have hS : MeasurableSet (Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
  -- `N` restricted to times `u ≥ s` and shifted by `-s` is Poisson with the same intensity.
  have hNs := (hN.restrict hC).map hσ
  rw [Measure.map_prodMap_sub_restrict_Ici_nnvolume_prod] at hNs
  have hid := (hNs.identDistrib hN).comp
    ((hf.comp measurable_snd).stronglyMeasurable.integral_measure.measurable.comp
      (Measure.measurable_restrict hS))
  have hm (u : ℝ≥0) : Measurable fun ω ↦ ∫ p in Ioc 0 u ×ˢ B, f p.2 ∂N ω :=
    ((hf.comp measurable_snd).stronglyMeasurable.setIntegral_measure hN.measurable
      (measurableSet_Ioc.prod hB)).measurable
  refine (IdentDistrib.of_ae_eq ((hm _).sub (hm _)).aemeasurable ?_).trans hid
  filter_upwards [hN.ae_forall_integrableOn_Ioc_prod hf.aestronglyMeasurable hB hν] with ω hω
  have hpre : Prod.map (· - s) id ⁻¹' (Ioc 0 t ×ˢ B) ∩ Ici s ×ˢ univ = Ioc s (s + t) ×ˢ B := by
    ext ⟨u, r⟩
    simp only [mem_inter_iff, mem_preimage, Prod.map_fst, Prod.map_snd, mem_prod, mem_Ioc,
      mem_Ici, mem_univ, and_true, id_eq, tsub_pos_iff_lt, tsub_le_iff_left]
    exact ⟨fun h ↦ ⟨h.1.1, h.1.2⟩, fun h ↦ ⟨h, h.1.1.le⟩⟩
  rw [Pi.sub_apply, setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod hB le_self_add (hω _), comp_apply,
    comp_apply, setIntegral_map hS (hf.comp measurable_snd).aestronglyMeasurable hσ.aemeasurable,
    Measure.restrict_restrict (hσ hS), hpre]
  simp only [comp_apply, Prod.map_snd, id_eq]

/-- The sum of `f` over the marks in `B` of a Poisson random measure of intensity `ds ⊗ ν` is
continuous in probability, when `ν B < ∞`. -/
theorem IsPoissonRandomMeasure.tendstoInMeasure_setIntegral_Ioc_prod
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hf : Measurable f) (hB : MeasurableSet B)
    (hν : ν B < ∞) (t : ℝ≥0) :
    TendstoInMeasure P (fun t ω ↦ ∫ p in Ioc 0 t ×ˢ B, f p.2 ∂N ω) (𝓝 t)
      (fun ω ↦ ∫ p in Ioc 0 t ×ˢ B, f p.2 ∂N ω) := by
  refine tendstoInMeasure_of_measure_ne_le_mul hν.ne (fun a b hab ↦ ?_) t
  -- A change between `a` and `b` forces a point of `N` in the strip `(a, b] × B`, of intensity
  -- `(b - a) ν B`.
  have hS : MeasurableSet (Ioc a b ×ˢ B) := measurableSet_Ioc.prod hB
  calc P {ω | ∫ p in Ioc 0 b ×ˢ B, f p.2 ∂N ω ≠ ∫ p in Ioc 0 a ×ˢ B, f p.2 ∂N ω}
      ≤ P {ω | 1 ≤ N ω (Ioc a b ×ˢ B)} := by
        refine measure_mono_ae ?_
        filter_upwards [hN.ae_forall_integrableOn_Ioc_prod hf.aestronglyMeasurable hB hν,
          hN.ae_exists_eq_natCast hS (by
            rw [Measure.nnvolume_prod_Ioc]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top hν)] with ω hω ⟨k, hk⟩ hne
        simp only [hk, Nat.one_le_cast]
        refine Nat.one_le_iff_ne_zero.2 fun hk0 ↦ hne (sub_eq_zero.1 ?_)
        rw [setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod hB hab (hω b)]
        exact setIntegral_measure_zero _ (by rw [hk, hk0, Nat.cast_zero])
    _ ≤ ∫⁻ ω, N ω (Ioc a b ×ˢ B) ∂P := by
        simpa using mul_meas_ge_le_lintegral₀
          ((Measure.measurable_coe hS).comp hN.measurable).aemeasurable 1
    _ = ((b - a : ℝ≥0) : ℝ≥0∞) * ν B := by
        rw [hN.lintegral_apply hS, Measure.nnvolume_prod_Ioc]

/-- **The sum of a function of the marks in a set of finite intensity is a Lévy process.** For a
Poisson random measure `N` on `ℝ≥0 × M` of intensity `ds ⊗ ν`, with `ν` s-finite, a measurable
set `B` with `ν B < ∞` and a measurable `f : M → ℝ`, the process
`t ↦ ∫_{(0,t] × B} f(z) N(ds, dz)` is a Lévy process. -/
theorem IsPoissonRandomMeasure.isLevyProcess_setIntegral_Ioc_prod
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hf : Measurable f) (hB : MeasurableSet B)
    (hν : ν B < ∞) :
    IsLevyProcess (fun t ω ↦ ∫ p in Ioc 0 t ×ˢ B, f p.2 ∂N ω) P where
  measurable t := ((hf.comp measurable_snd).stronglyMeasurable.setIntegral_measure
    hN.measurable (measurableSet_Ioc.prod hB)).measurable
  ae_eval_zero := .of_forall fun ω ↦ by simp
  hasIndepIncrements := hN.hasIndepIncrements_setIntegral_Ioc_prod hf hB hν
  identDistrib_eval_add_sub := hN.identDistrib_setIntegral_Ioc_prod_add_sub hf hB hν
  tendstoInMeasure := hN.tendstoInMeasure_setIntegral_Ioc_prod hf hB hν
  ae_isCadlag := hN.ae_isCadlag_setIntegral_Ioc_prod hf hB hν

/-- **The law of the sum of a function of the marks is compound Poisson.** For a Poisson random
measure `N` on `ℝ≥0 × M` of intensity `ds ⊗ ν`, a measurable set `B` with `ν B < ∞` and a
measurable `f : M → ℝ`, the law of `∫_{(0,t] × B} f(z) N(ds, dz)` has `t` times the compound Poisson
triplet whose jump measure is the image of `ν|_B` under `f`. -/
theorem IsPoissonRandomMeasure.hasLevyTriplet_map_setIntegral_Ioc_prod
    [IsFiniteMeasure (ν.restrict B)] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hf : Measurable f) (hB : MeasurableSet B) (t : ℝ≥0) :
    HasLevyTriplet (P.map fun ω ↦ ∫ p in Ioc 0 t ×ˢ B, f p.2 ∂N ω)
      (t • LevyTriplet.compoundPoisson ((ν.restrict B).map f)) := hasLevyTriplet_iff.2 fun u ↦ by
  have hν : nnvolume.prod ν (Ioc 0 t ×ˢ B) < ∞ := by
    rw [Measure.nnvolume_prod_Ioc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (isFiniteMeasure_restrict.1 ‹_›).lt_top
  rw [hN.charFun_map_setIntegral (f := fun p ↦ f p.2)
      (hf.comp measurable_snd).aestronglyMeasurable (measurableSet_Ioc.prod hB) hν,
    LevyTriplet.exponent_smul, LevyTriplet.exponent_compoundPoisson,
    integral_map hf.aemeasurable (by fun_prop), Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν
    (fun z ↦ Complex.exp ((u * f z : ℝ) * Complex.I) - 1), tsub_zero, Complex.real_smul]
  push_cast
  rfl

end Marks

/-- **The large-jump sum is a Lévy process.** For a Poisson random measure `N` on `ℝ≥0 × ℝ` of
intensity `ds ⊗ ν`, with `ν` s-finite and `ν {r | 1 < |r|} < ∞`, the process
`L_t = ∫_{(0,t] × {|r| > 1}} r N(ds, dr)` is a Lévy process. -/
theorem IsPoissonRandomMeasure.isLevyProcess_largeJumpSum {N : Ω → Measure (ℝ≥0 × ℝ)}
    {ν : Measure ℝ} [SFinite ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ν {r : ℝ | 1 < |r|} < ∞) :
    IsLevyProcess (largeJumpSum N) P :=
  hN.isLevyProcess_setIntegral_Ioc_prod measurable_id measurableSet_one_lt_abs hν

/-- **The law of the large-jump sum is compound Poisson.** For a Poisson random measure `N` on
`ℝ≥0 × ℝ` of intensity `ds ⊗ ν` with `ν {r | 1 < |r|} < ∞`, the law of `L_t` has `t` times the
compound Poisson triplet with jump measure the restriction of `ν` to `{r | 1 < |r|}`. -/
theorem IsPoissonRandomMeasure.hasLevyTriplet_map_largeJumpSum {N : Ω → Measure (ℝ≥0 × ℝ)}
    {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasure (ν.restrict {r : ℝ | 1 < |r|})]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (t : ℝ≥0) :
    HasLevyTriplet (P.map (largeJumpSum N t))
      (t • LevyTriplet.compoundPoisson (ν.restrict {r : ℝ | 1 < |r|})) := by
  simpa only [Measure.map_id, id_eq, ← largeJumpSum_def] using
    hN.hasLevyTriplet_map_setIntegral_Ioc_prod measurable_id measurableSet_one_lt_abs t

end TauCeti.Probability
