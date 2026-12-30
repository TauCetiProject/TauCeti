/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Survival.LaplaceDefect
public import TauCeti.Probability.Independence.IdenticallyDistributed
/-!
# The generating-function defect and its Laplace limit
This module defines the generating-function defect `D u = f (1 - u) - (1 - u)` of an offspring
law and proves the fixed-scale limit `n D (y / B n) → y ^ α` under the stable central limit
assumption on the Łukasiewicz walk. It also records the positivity criterion used to rule out the
point mass at one.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- The defect `D u = f (1 - u) - (1 - u)` of the offspring generating function `f = pgf id ν`
at `1 - u`. -/
@[expose] def pgfDefect (ν : Measure ℕ) (u : ℝ) : ℝ :=
  pgf id ν (1 - u) - (1 - u)
/-- The defect vanishes at `u = 0`. -/
theorem pgfDefect_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] : pgfDefect ν 0 = 0 := by
  simp [pgfDefect]
/-- The defect is continuous on `[0, 1]`. -/
theorem pgfDefect_continuousOn (ν : Measure ℕ) [IsProbabilityMeasure ν] : ContinuousOn (pgfDefect ν)
  (Icc (0 : ℝ) 1) := by
  have hcomp : ContinuousOn (fun u : ℝ => 1 - u) (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro u hu; constructor <;> linarith [hu.1, hu.2]
  exact ((continuousOn_pgf ν).comp hcomp hmaps).sub hcomp
/-- The defect is convex on `[0, 1]`. -/
theorem pgfDefect_convexOn (ν : Measure ℕ) [IsProbabilityMeasure ν] : ConvexOn ℝ (Icc (0 : ℝ) 1)
  (pgfDefect ν) := by
  refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab => ?_⟩
  have h1 : 1 - (a * u + b * v) = a * (1 - u) + b * (1 - v) := by
    calc 1 - (a * u + b * v) = (a + b) - (a * u + b * v) := by rw [hab]
      _ = a * (1 - u) + b * (1 - v) := by ring
  have hmemu : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hmemv : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hconv := (convexOn_pgf ν).2 hmemu hmemv ha hb hab
  simp only [smul_eq_mul] at hconv; simp only [pgfDefect, smul_eq_mul]; rw [h1]; nlinarith [hconv,
    hab]
/-- For a critical offspring law, the defect is nondecreasing on `[0, 1]`. -/
theorem pgfDefect_monotoneOn (ν : Measure ℕ) [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1)
  : MonotoneOn (pgfDefect ν) (Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  have hDnonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ pgfDefect ν x := by
    have hle := self_le_pgf_of_offspringMean_eq_one hcrit (s := 1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [pgfDefect]; linarith
  rcases eq_or_lt_of_le huv with hEq | hlt
  · subst hEq; exact le_rfl
  · rcases eq_or_lt_of_le hu.1 with hu0 | hu0
    · subst u; simpa only [pgfDefect_zero] using hDnonneg hv
    · have hsec := (pgfDefect_convexOn ν).secant_mono_aux3
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hv hu0 hlt
      simp only [pgfDefect_zero, sub_zero] at hsec
      have hpos : 0 < v := lt_trans hu0 hlt
      have hdiv_nonneg : 0 ≤ (pgfDefect ν v - pgfDefect ν u) / (v - u) :=
        (div_nonneg (hDnonneg hv) hpos.le).trans hsec
      have hdiff : 0 ≤ pgfDefect ν v - pgfDefect ν u := by
        have h := mul_nonneg (sub_pos.mpr hlt).le hdiv_nonneg
        rwa [mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at h
      linarith
/-- For a critical offspring law other than the point mass at `1`, the defect is positive on `(0,
  1]`. -/
theorem pgfDefect_pos (ν : Measure ℕ) [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1) (h1 : ν
  {1} ≠ 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < pgfDefect ν u := by
  have hs0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hs1 : 1 - u < 1 := sub_lt_self 1 hu.1
  have hle : 1 - u ≤ pgf id ν (1 - u) :=
    self_le_pgf_of_offspringMean_eq_one hcrit
      ⟨by linarith, hs1.le⟩
  rcases hle.lt_or_eq with hlt | heq
  · simpa only [pgfDefect] using sub_pos.mpr hlt
  · have hfix := Measure.eq_extinctionProb_of_pgf_eq_self (ν := ν) h1 hs0 hs1 heq.symm
    have hext : ν.extinctionProb = 1 :=
      Measure.extinctionProb_eq_one_iff.2 ⟨hcrit.le, h1⟩
    rw [hext] at hfix; linarith
/-! ### The stable limit law -/
/-- The Laplace kernel is convex in its first argument on positive reals. -/
private theorem convexOn_phiKernel (r : ℝ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ => phiKernel z r) := by
  refine ⟨convex_Ioi 0, fun z _ w _ a b ha hb hab => ?_⟩
  have harg : -(a * z + b * w) * r = a * ((-z) * r) + b * ((-w) * r) := by ring
  have hlin : (a * z + b * w) * r = a * (z * r) + b * (w * r) := by ring
  simp only [phiKernel, smul_eq_mul, harg]
  have hexp := convexOn_exp.2 (Set.mem_univ ((-z) * r)) (Set.mem_univ ((-w) * r)) ha hb hab
  simp only [smul_eq_mul] at hexp
  have h' : a * (Real.exp ((-z) * r) - 1 + z * r) + b * (Real.exp ((-w) * r) - 1 + w * r) -
      (Real.exp (a * ((-z) * r) + b * ((-w) * r)) - 1 + (a * z + b * w) * r)
      = (a * Real.exp ((-z) * r) + b * Real.exp ((-w) * r) -
          Real.exp (a * ((-z) * r) + b * ((-w) * r))) + (1 - a - b) := by
    rw [hlin]; ring
  nlinarith [hexp, h', hab]
private theorem convexOn_abs_sub_le_mul_max {f : ℝ → ℝ} {a y b z : ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 :
  ℝ)) f) (ha : 0 < a) (hy : 0 < y) (hb : 0 < b) (hay : a < y) (hyb : y < b) (hz0 : 0 < z) (haz : a ≤
  z) (hzb : z ≤ b) : |f z - f y| ≤ max |slope f a y| |slope f y b| * |z - y| := by
  by_cases hzy : z = y
  · simp [hzy]
  have ha_mem : a ∈ Set.Ioi (0 : ℝ) \ {y} := ⟨ha, by simpa using hay.ne⟩
  have hb_mem : b ∈ Set.Ioi (0 : ℝ) \ {y} := ⟨hb, by simpa using hyb.ne'⟩
  have hz_mem : z ∈ Set.Ioi (0 : ℝ) \ {y} := ⟨hz0, by simpa using hzy⟩
  have hmono := hf.slope_mono (x := y) (show y ∈ Set.Ioi (0 : ℝ) from hy)
  have h1 : slope f y a ≤ slope f y z := hmono ha_mem hz_mem haz
  have h2 : slope f y z ≤ slope f y b := hmono hz_mem hb_mem hzb
  have h1' : slope f a y ≤ slope f y z := by rwa [slope_comm f y a] at h1
  have hkey : |slope f y z| ≤ max |slope f a y| |slope f y b| :=
    abs_le_max_abs_abs h1' h2
  have hsub : (z - y) * slope f y z = f z - f y := sub_smul_slope f y z
  calc |f z - f y| = |z - y| * |slope f y z| := by
        rw [← hsub, abs_mul]
    _ ≤ |z - y| * max |slope f a y| |slope f y b| :=
        mul_le_mul_of_nonneg_left hkey (abs_nonneg _)
    _ = max |slope f a y| |slope f y b| * |z - y| := mul_comm _ _
private theorem tendsto_of_convexOn_pointwise {f : ℕ → ℝ → ℝ} {z : ℕ → ℝ} {a y b A Y B : ℝ} (ha : 0
  < a) (hy : 0 < y) (hb : 0 < b) (hay : a < y) (hyb : y < b) (hfa : Tendsto (fun n => f n a) atTop
  (𝓝 A)) (hfy : Tendsto (fun n => f n y) atTop (𝓝 Y)) (hfb : Tendsto (fun n => f n b) atTop (𝓝 B))
  (hz : Tendsto z atTop (𝓝 y)) (hconv : ∀ᶠ n in atTop, ConvexOn ℝ (Set.Ioi (0 : ℝ)) (f n)) : Tendsto
  (fun n => f n (z n)) atTop (𝓝 Y) := by
  have hsa : Tendsto (fun n => slope (f n) a y) atTop (𝓝 ((Y - A) / (y - a))) := by
    have h := (hfy.sub hfa).div_const (y - a)
    refine h.congr fun n => ?_
    rw [slope_def_field]
  have hsb : Tendsto (fun n => slope (f n) y b) atTop (𝓝 ((B - Y) / (b - y))) := by
    have h := (hfb.sub hfy).div_const (b - y)
    refine h.congr fun n => ?_
    rw [slope_def_field]
  let M : ℕ → ℝ := fun n => max |slope (f n) a y| |slope (f n) y b|
  have hM : Tendsto M atTop (𝓝 (max |(Y - A) / (y - a)| |(B - Y) / (b - y)|)) :=
    hsa.abs.max hsb.abs
  have hzsub : Tendsto (fun n => z n - y) atTop (𝓝 0) := by
    simpa using hz.sub (tendsto_const_nhds (x := y))
  have hprod : Tendsto (fun n => M n * |z n - y|) atTop (𝓝 0) := by simpa using hM.mul hzsub.abs
  have hdiff : Tendsto (fun n => |f n (z n) - f n y|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hprod
    filter_upwards [hconv, hz.eventually (Ioo_mem_nhds hay hyb)] with n hcn hzn
    have hz0 : 0 < z n := ha.trans hzn.1
    exact convexOn_abs_sub_le_mul_max hcn ha hy hb hay hyb hz0 hzn.1.le hzn.2.le
  have hfy0 : Tendsto (fun n => |f n y - Y|) atTop (𝓝 0) := by
    simpa using ((hfy.sub (tendsto_const_nhds (x := Y))).abs)
  have htarget : Tendsto (fun n => |f n (z n) - Y|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (by simpa using hdiff.add hfy0)
    filter_upwards with n
    calc |f n (z n) - Y| = |(f n (z n) - f n y) + (f n y - Y)| := by ring_nf
      _ ≤ |f n (z n) - f n y| + |f n y - Y| := abs_add_le _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [Real.norm_eq_abs] using htarget
private theorem pgfDefect_eq_mul_integral {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit :
  ν.offspringMean = 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : pgfDefect ν u = (1 - u) * ∫ k : ℕ,
  phiKernel (-Real.log (1 - u)) ((k : ℝ) - 1) ∂ν := by
  set t : ℝ := -Real.log (1 - u) with ht_def
  have h1u : 0 < 1 - u := by linarith
  have htu : Real.exp (-t) = 1 - u := by rw [ht_def, neg_neg, Real.exp_log h1u]
  have hintk : Integrable (fun k : ℕ => (k : ℝ)) ν :=
    MeasureTheory.Measure.integrable_natCast_of_offspringMean_eq_one hcrit
  have hint_lin : Integrable (fun k : ℕ => (k : ℝ) - 1) ν :=
    hintk.sub (integrable_const (1 : ℝ))
  have hlin0 : ∫ k : ℕ, t * ((k : ℝ) - 1) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hintk (integrable_const (1 : ℝ))]
    rw [MeasureTheory.Measure.integral_natCast_eq_one_of_offspringMean_eq_one hcrit]
    rw [integral_const, probReal_univ, one_smul]; norm_num
  have hpow_int : Integrable (fun k : ℕ => (1 - u) ^ k) ν :=
    integrable_pow_of_abs_le_one (μ := ν) (X := id) aemeasurable_id
      (by rw [abs_of_pos h1u]; linarith)
  have hpow : ∀ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) = Real.exp t * (1 - u) ^ k := by
    intro k
    rw [← htu, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  have hint_exp : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1))) ν :=
    (hpow_int.const_mul (Real.exp t)).congr (Eventually.of_forall fun k => (hpow k).symm)
  have hmgf_exp : ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν =
      Real.exp t * pgf id ν (1 - u) := by
    have hsub := ProbabilityTheory.mgf_sub_const (μ := ν) (X := fun k : ℕ => (k : ℝ))
      (t := -t) 1
    calc ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν
        = mgf (fun k : ℕ => (k : ℝ) - 1) ν (-t) := by simp [mgf]
      _ = Real.exp t * mgf (fun k : ℕ => (k : ℝ)) ν (-t) := by
            rw [hsub]; simp [mul_one]
      _ = Real.exp t * pgf id ν (1 - u) := by
            rw [← htu]
            congr 1
            simpa only [id_eq] using (pgf_exp id ν (-t)).symm
  have hdef : pgfDefect ν u = (1 - u) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1) := by
    unfold pgfDefect
    calc pgf id ν (1 - u) - (1 - u)
        = Real.exp (-t) * (Real.exp t * pgf id ν (1 - u)) - (1 - u) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-t) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν) - Real.exp (-t) := by
            rw [hmgf_exp, ← htu]
      _ = (1 - u) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1) := by
            rw [← htu]; ring
  have hint_exp1 : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1)) - 1) ν :=
    hint_exp.sub (integrable_const (1 : ℝ))
  have hint_tlin : Integrable (fun k : ℕ => t * ((k : ℝ) - 1)) ν := hint_lin.const_mul t
  have hleft : ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1 =
      ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) - 1 ∂ν := by
    rw [integral_sub hint_exp (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  have hright : ∫ k : ℕ, (Real.exp ((-t) * ((k : ℝ) - 1)) - 1 + t * ((k : ℝ) - 1)) ∂ν =
      ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) - 1 ∂ν := by
    rw [integral_add hint_exp1 hint_tlin, hlin0, add_zero]
  rw [hdef]
  congr 1
  change (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν) - 1 =
    ∫ k : ℕ, (Real.exp ((-t) * ((k : ℝ) - 1)) - 1 + t * ((k : ℝ) - 1)) ∂ν
  rw [hleft, hright]
/-- An offspring law with a positive-scale stable limit is not the point mass at `1`. -/
theorem offspring_singleton_one_ne_one {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
  (hα : α ∈ Ioo 1 2) (hconv : ∀ F : ℝ →ᵇ ℝ,
  Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) : ν
  {1} ≠ 1 := by
  intro h1eq
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hstep : Measurable (fun k : ℕ => (k : ℝ) - 1) := by
    have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    exact hc.sub measurable_const
  have hhiid : IsIndependentIdenticallyDistributed P (fun i (ω : ℕ → ℕ) => ω i) ν :=
    Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν
  have hhiidX : IsIndependentIdenticallyDistributed P X (ν.map fun k : ℕ => (k : ℝ) - 1) := by
    simpa only [X, Function.comp_def] using hhiid.comp hstep
  have hXmap : ∀ i : ℕ, P.map (X i) = ν.map (fun k : ℕ => (k : ℝ) - 1) := hhiidX.map_eq
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => hhiidX.identDistrib i 0
  have hQprob : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self (show α ∈ Ioo (0 : ℝ) 2 from ⟨by
      linarith [hα.1], hα.2⟩)) (by simp) _ _
  let : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
    refine tendstoInDistribution_of_forall_integral_boundedContinuous (X := X) (B := B)
      hident hα ?_
    intro F; simpa only [P, X] using hconv F
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hndegQ : ¬ IsDegenerate (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    not_isDegenerate_stableMeasure (α := α) (β := 1) (stableScale_pos hαIoc) (stableLocation α)
  have hconvQ0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
    simpa only [sub_zero] using hconvQ
  have hndegMap := hconvQ0.not_isDegenerate_map (b := fun _ : ℕ => (0 : ℝ)) hident hndegQ
  have hdeg : IsDegenerate (P.map (X 0)) := by
    rw [hXmap 0, Measure.eq_dirac_of_measure_singleton_eq_one h1eq]
    exact (isDegenerate_dirac (1 : ℕ)).map (f := fun k : ℕ => (k : ℝ) - 1) hstep.aemeasurable
  exact hndegMap hdeg
private theorem convexOn_phiKernel_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZint : Integrable Z P) (hZmeas : AEMeasurable Z P) (hlower
  : ∀ᵐ ω ∂P, -1 ≤ Z ω) {Bval : ℝ} (hBpos : 0 < Bval) (n : ℕ) : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z :
  ℝ => (n : ℝ) * ∫ ω, phiKernel z (Z ω / Bval) ∂P) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ => ∫ ω, phiKernel z (Z ω / Bval) ∂P) :=
    integral_convexOn_of_integrand_ae (f := fun ω z => phiKernel z (Z ω / Bval))
      (convex_Ioi 0) (ae_of_all _ fun ω => convexOn_phiKernel (Z ω / Bval))
      (fun z hz => integrable_phiKernel_comp hZint hZmeas hlower hBpos (by simpa using hz))
  have hsmul := hconv.smul (c := (n : ℝ)) (Nat.cast_nonneg n)
  simpa only [smul_eq_mul] using hsmul
/-- **Fixed-scale defect limit.** For a critical offspring law `ν` whose Łukasiewicz walk has the
spectrally positive `α`-stable limit along the positive norming `B`, `n D (y / B n) → y ^ α` for
every fixed `y > 0`. -/
theorem tendsto_natCast_mul_pgfDefect_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ →
  ℝ} (hα : α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (hB : ∀ n : ℕ, 0 < B n) (hconv : ∀ F : ℝ →ᵇ ℝ,
  Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y :
  ℝ} (hy : 0 < y) : Tendsto (fun n : ℕ => (n : ℝ) * pgfDefect ν (y / B n)) atTop (𝓝 (y ^ α)) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hstep : Measurable (fun k : ℕ => (k : ℝ) - 1) := by
    have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    exact hc.sub measurable_const
  have hhiid : IsIndependentIdenticallyDistributed P (fun i (ω : ℕ → ℕ) => ω i) ν :=
    Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν
  have hhiidX : IsIndependentIdenticallyDistributed P X (ν.map fun k : ℕ => (k : ℝ) - 1) := by
    simpa only [X, Function.comp_def] using hhiid.comp hstep
  have hindep : iIndepFun X P := hhiidX.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => hhiidX.identDistrib i 0
  have hIIDeval : HasLaw (fun ω : ℕ → ℕ => ω 0) ν P := hhiid.hasLaw 0
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self (show α ∈ Ioo (0 : ℝ) 2 from ⟨by
      linarith [hα.1], hα.2⟩)) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id (fun
    _ : ℕ => P) Q := by
    refine tendstoInDistribution_of_forall_integral_boundedContinuous (X := X) (B := B) hident hα ?_
    intro F; simpa only [P, X, Q] using hconv F
  have hint_cast : Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ)) P := by
    have h := hIIDeval.integrable_comp
      (f := fun k : ℕ => (k : ℝ))
      (MeasureTheory.Measure.integrable_natCast_of_offspringMean_eq_one hcrit)
    simpa only [Function.comp_def, P] using h
  have hX0int : Integrable (X 0) P := by
    have h : Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) P :=
      hint_cast.sub (integrable_const (1 : ℝ))
    exact h
  have hX0meas : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hmean : (∫ ω, X 0 ω ∂P) = 0 := by
    have hcastmean : (∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂P) = 1 := by
      rw [MeasureTheory.Measure.integral_natCast_eval_infinitePi ν 0,
        MeasureTheory.Measure.integral_natCast_eq_one_of_offspringMean_eq_one hcrit]
    have hc : Integrable (fun _ : ℕ → ℕ => (1 : ℝ)) P := integrable_const _
    have hsub := integral_sub hint_cast hc
    have hconst : (∫ _ : ℕ → ℕ, (1 : ℝ) ∂P) = 1 := by rw [integral_const, probReal_univ, one_smul]
    have hXeq : (fun ω : ℕ → ℕ => X 0 ω) = fun ω => (ω 0 : ℝ) - 1 := rfl
    rw [hXeq, hsub, hcastmean, hconst, sub_self]
  have hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω :=
    ae_of_all _ fun ω => by
      simp only [X]; have : (0 : ℝ) ≤ (ω 0 : ℝ) := Nat.cast_nonneg _; linarith
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hndegQ : ¬ IsDegenerate Q := by
    dsimp only [Q]; exact not_isDegenerate_stableMeasure (α := α) (β := 1)
      (stableScale_pos hαIoc) (stableLocation α)
  have hBtop : Tendsto B atTop atTop := by
    refine hindep.tendsto_norming_atTop (ν := Q) (b := fun _ : ℕ => (0 : ℝ)) hident
      (Eventually.of_forall hB) hndegQ ?_
    simpa only [sub_zero, X] using hconvQ
  have hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P)
    atTop (𝓝 (∫ y, F y ∂Q)) := by
    intro F; simpa only [P, X, Q] using hconv F
  let T : ℕ → ℝ → ℝ := fun n z =>
    (n : ℝ) * ∫ ω, phiKernel z (X 0 ω / B n) ∂P
  have hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α)) := by
    intro z hz; have h := tendsto_natCast_mul_integral_phi hindep hident hX0int hmean hlower
      hα hB hBtop hconvF hz
    simpa only [T, phiKernel, Q] using h
  have hconvT : ∀ n : ℕ, ConvexOn ℝ (Set.Ioi (0 : ℝ)) (T n) := by
    intro n; exact convexOn_phiKernel_integral hX0int hX0meas hlower (hB n) n
  have hu_event : ∀ᶠ n : ℕ in atTop, 0 < y / B n ∧ y / B n < 1 := by
    filter_upwards [hBtop.eventually_gt_atTop y] with n hn; exact ⟨div_pos hy (hB n), (div_lt_one
      (hB n)).2 hn⟩
  have hu0 : Tendsto (fun n : ℕ => y / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hBtop
  let z : ℕ → ℝ := fun n => -B n * Real.log (1 - y / B n)
  have hratio : Tendsto (fun n : ℕ => -Real.log (1 - y / B n) / (y / B n)) atTop (𝓝 1) := by
    have h := (((Real.tendsto_mul_log_one_add_div_atTop (-y)).comp hBtop).neg).div_const y
    have hlim : Tendsto (fun n : ℕ => -(B n * Real.log (1 + (-y) / B n)) / y) atTop (𝓝 1) := by
      have hval : (-(-y)) / y = 1 := by field_simp [hy.ne']
      simpa only [Function.comp_apply, hval] using h
    refine hlim.congr' ?_
    filter_upwards with n
    have hBn : (B n) ≠ 0 := (hB n).ne'
    field_simp [hy.ne', hBn]
    ring_nf
  have hzlim : Tendsto z atTop (𝓝 y) := by
    have h := hratio.const_mul y
    rw [mul_one] at h; refine h.congr' ?_; filter_upwards [hu_event] with n _hn; dsimp only
      [z]; field_simp [hy.ne', (hB n).ne']
  have hTz : Tendsto (fun n : ℕ => T n (z n)) atTop (𝓝 (y ^ α)) := by
    refine tendsto_of_convexOn_pointwise (f := T) (z := z)
      (a := y / 2) (b := 2 * y) (A := (y / 2) ^ α) (Y := y ^ α) (B := (2 * y) ^ α)
      (by positivity) hy (by positivity) (by linarith) (by linarith)
      (hphi (y / 2) (by positivity)) (hphi y hy) (hphi (2 * y) (by positivity))
      hzlim (Eventually.of_forall hconvT)
  have hDeq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * pgfDefect ν (y / B n) = (1 - y / B n) * T n (z n) := by
    filter_upwards [hu_event] with n hn
    have hBpos : 0 < B n := hB n
    have hD := pgfDefect_eq_mul_integral hcrit (div_pos hy hBpos) hn.2
    have hi_eq : (∫ k : ℕ, phiKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1) ∂ν) =
        ∫ ω, phiKernel (z n) (X 0 ω / B n) ∂P := by
      have hp : (∫ ω : ℕ → ℕ, phiKernel (-Real.log (1 - y / B n)) (X 0 ω) ∂P) =
          ∫ k : ℕ, phiKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1) ∂ν := by
        have h := hIIDeval.integral_comp
          (f := fun k : ℕ => phiKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1))
          (Measurable.of_discrete.aestronglyMeasurable)
        simpa [Function.comp_def, X] using h
      rw [← hp]
      apply integral_congr_ae
      filter_upwards with ω
      have hz_eq : z n = B n * (-Real.log (1 - y / B n)) := by dsimp only [z]; ring
      rw [hz_eq]
      simp only [phiKernel]
      have h1 : -(B n * -Real.log (1 - y / B n)) * (X 0 ω / B n) =
          -(-Real.log (1 - y / B n)) * X 0 ω := by field_simp [hBpos.ne']
      have h2 : (B n * -Real.log (1 - y / B n)) * (X 0 ω / B n) =
          (-Real.log (1 - y / B n)) * X 0 ω := by field_simp [hBpos.ne']
      rw [h1, h2]
    have hval : pgfDefect ν (y / B n) = (1 - y / B n) * (∫ ω, phiKernel (z n) (X 0 ω / B n) ∂P) :=
      by
      rw [hD, hi_eq]
    rw [hval]; dsimp only [T]; ring
  have hlim_mul : Tendsto (fun n : ℕ => (1 - y / B n) * T n (z n)) atTop (𝓝 (y ^ α)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - y / B n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
    simpa using h1.mul hTz
  refine hlim_mul.congr' ?_
  filter_upwards [hDeq] with n hn; exact hn.symm
end TauCeti.Probability
