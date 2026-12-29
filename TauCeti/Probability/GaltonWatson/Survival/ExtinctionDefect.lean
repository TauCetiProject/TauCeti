/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Survival.LaplaceDefect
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
  intro u hu v hv huv; rcases eq_or_lt_of_le (hu.1.trans huv) with hv0 | hv0
  · have hu0 : u = 0 := le_antisymm (huv.trans_eq hv0.symm) hu.1
    subst hu0
    simp only [pgfDefect, sub_zero, pgf_one, probReal_univ, sub_self]; exact sub_nonneg.2
      (self_le_pgf_of_offspringMean_eq_one hcrit
      ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩)
  · have hmem_t : 1 - v ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hv.2], (sub_lt_self 1 hv0).le⟩
    have hα0 : 0 ≤ u / v := div_nonneg hu.1 hv0.le
    have hα1 : u / v ≤ 1 := (div_le_one hv0).2 huv
    have hcomb : 1 - u = (u / v) * (1 - v) + (1 - u / v) * 1 := by field_simp; ring
    have hconv := (convexOn_pgf ν).2 hmem_t
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num) hα0
      (by linarith : 0 ≤ 1 - u / v) (by ring)
    have hval : pgf id ν (1 - u) ≤ (u / v) * pgf id ν (1 - v) + (1 - u / v) := by
      have h := hconv
      simp only [smul_eq_mul] at h; rw [← hcomb] at h; simpa only [pgf_one, probReal_univ, mul_one]
        using h
    have hself : 1 - v ≤ pgf id ν (1 - v) :=
      self_le_pgf_of_offspringMean_eq_one hcrit
        ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩
    have hkey : pgfDefect ν u ≤ (u / v) * pgfDefect ν v := by
      simp only [pgfDefect]
      calc pgf id ν (1 - u) - (1 - u)
          ≤ ((u / v) * pgf id ν (1 - v) + (1 - u / v)) - (1 - u) :=
            sub_le_sub_right hval _
        _ = (u / v) * (pgf id ν (1 - v) - (1 - v)) := by rw [hcomb]; ring
    have hupper : 0 ≤ pgfDefect ν v := by simp only [pgfDefect]; linarith
    have hmul : (u / v) * pgfDefect ν v ≤ pgfDefect ν v := by
      nlinarith [mul_le_mul_of_nonneg_right hα1 hupper]
    exact hkey.trans hmul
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
private def expDefect (z r : ℝ) : ℝ :=
  Real.exp ((-z) * r) - 1 + z * r
private theorem expDefect_convex_comb (z w r θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : expDefect (θ * z +
  (1 - θ) * w) r ≤ θ * expDefect z r + (1 - θ) * expDefect w r := by
  unfold expDefect
  have harg : -(θ * z + (1 - θ) * w) * r = θ * ((-z) * r) + (1 - θ) * ((-w) * r) := by ring
  rw [harg]
  have hexp : Real.exp (θ * ((-z) * r) + (1 - θ) * ((-w) * r)) ≤ θ * Real.exp ((-z) * r) + (1 - θ) *
    Real.exp ((-w) * r) := by
    refine convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_
    · linarith
    · linarith
    · ring
  linarith [hexp]
private theorem convexOn_slope_le_slope {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {a b c d : ℝ}
  (ha : a ∈ s) (hd : d ∈ s) (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d) : slope f a b ≤
  slope f c d := by
  have had : a < d := hab.trans_le hbd
  have hb : b ∈ s := hf.1.ordConnected.out ha hd ⟨hab.le, hbd⟩
  have hc : c ∈ s := hf.1.ordConnected.out ha hd ⟨hac, hcd.le⟩
  have h₁ := hf.secant_mono ha hb hd hab.ne' had.ne' hbd
  have h₂ := hf.secant_mono hd ha hc had.ne hcd.ne hac
  rw [← slope_def_field, ← slope_def_field, slope_comm _ d a, slope_comm _ d c] at h₂; rw [←
    slope_def_field, ← slope_def_field] at h₁; exact h₁.trans h₂
private theorem abs_le_max_of_bounds {u x v : ℝ} (h1 : u ≤ x) (h2 : x ≤ v) : |x| ≤ max |u| |v| := by
  rw [abs_le]; constructor
  · have hu := neg_abs_le u
    have hM : |u| ≤ max |u| |v| := le_max_left _ _
    linarith
  · have hv := le_abs_self v
    have hM : |v| ≤ max |u| |v| := le_max_right _ _
    linarith
private theorem convexOn_abs_sub_le_mul_max {f : ℝ → ℝ} {a y b z : ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 :
  ℝ)) f) (ha : 0 < a) (hy : 0 < y) (hb : 0 < b) (hay : a < y) (hyb : y < b) (hz0 : 0 < z) (haz : a ≤
  z) (hzb : z ≤ b) : |f z - f y| ≤ max |slope f a y| |slope f y b| * |z - y| := by
  have ha_mem : a ∈ Set.Ioi (0 : ℝ) := ha
  have hy_mem : y ∈ Set.Ioi (0 : ℝ) := hy
  have hb_mem : b ∈ Set.Ioi (0 : ℝ) := hb
  have hz_mem : z ∈ Set.Ioi (0 : ℝ) := hz0
  rcases lt_trichotomy z y with hlt | rfl | hgt
  · have h1 : slope f a y ≤ slope f z y :=
      convexOn_slope_le_slope hf ha_mem hy_mem hay hlt haz le_rfl
    have h2 : slope f z y ≤ slope f y b :=
      convexOn_slope_le_slope hf hz_mem hb_mem hlt hyb hlt.le hyb.le
    have hkey := abs_le_max_of_bounds h1 h2
    have h_eq : f z - f y = slope f z y * (z - y) := by
      rw [slope_def_field]; field_simp [sub_ne_zero.mpr hlt.ne]; ring
    rw [h_eq, abs_mul]; exact mul_le_mul_of_nonneg_right hkey (abs_nonneg _)
  · simp
  · have h1 : slope f a y ≤ slope f y z :=
      convexOn_slope_le_slope hf ha_mem hz_mem hay hgt hay.le hgt.le
    have h2 : slope f y z ≤ slope f y b :=
      convexOn_slope_le_slope hf hy_mem hb_mem hgt hyb le_rfl hzb
    have hkey := abs_le_max_of_bounds h1 h2
    have h_eq : f z - f y = slope f y z * (z - y) := by
      rw [slope_def_field]; field_simp [sub_ne_zero.mpr hgt.ne]
    rw [h_eq, abs_mul]; exact mul_le_mul_of_nonneg_right hkey (abs_nonneg _)
private theorem convexOn_abs_le_add_slope_mul {f : ℝ → ℝ} {a y b z : ℝ} (hf : ConvexOn ℝ (Set.Ioi (0
  : ℝ)) f) (ha : 0 < a) (hy : 0 < y) (hb : 0 < b) (hay : a < y) (hyb : y < b) (hz0 : 0 < z) (haz : a
  ≤ z) (hzb : z ≤ b) : |f z - f y| ≤ (|slope f a y| + |slope f y b| + 1) * |z - y| := by
  have h := convexOn_abs_sub_le_mul_max hf ha hy hb hay hyb hz0 haz hzb
  have hm : max |slope f a y| |slope f y b| ≤ |slope f a y| + |slope f y b| + 1 := by
    apply max_le
    · have := abs_nonneg (slope f y b)
      linarith
    · have := abs_nonneg (slope f a y)
      linarith
  exact h.trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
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
  let M : ℕ → ℝ := fun n => |slope (f n) a y| + |slope (f n) y b| + 1
  have hM : Tendsto M atTop (𝓝 (|(Y - A) / (y - a)| + |(B - Y) / (b - y)| + 1)) :=
    ((hsa.abs.add hsb.abs).add tendsto_const_nhds)
  have hzsub : Tendsto (fun n => z n - y) atTop (𝓝 0) := by
    simpa using hz.sub (tendsto_const_nhds (x := y))
  have hprod : Tendsto (fun n => M n * |z n - y|) atTop (𝓝 0) := by simpa using hM.mul hzsub.abs
  have hdiff : Tendsto (fun n => |f n (z n) - f n y|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hprod
    filter_upwards [hconv, hz.eventually (Ioo_mem_nhds hay hyb)] with n hcn hzn; have hz0 : 0 < z n
      := ha.trans hzn.1; exact convexOn_abs_le_add_slope_mul hcn ha hy hb hay hyb hz0 hzn.1.le
      hzn.2.le
  have hfy0 : Tendsto (fun n => |f n y - Y|) atTop (𝓝 0) := by
    simpa using ((hfy.sub (tendsto_const_nhds (x := Y))).abs)
  have htarget : Tendsto (fun n => |f n (z n) - Y|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (by simpa using hdiff.add hfy0)
    filter_upwards with n
    calc |f n (z n) - Y| = |(f n (z n) - f n y) + (f n y - Y)| := by ring_nf
      _ ≤ |f n (z n) - f n y| + |f n y - Y| := abs_add_le _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [Real.norm_eq_abs] using htarget
private theorem integrable_expDefect_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → ℝ} (hXint : Integrable X P) (hXmeas : AEMeasurable X P) (hlower
  : ∀ᵐ ω ∂P, -1 ≤ X ω) {Bpos z : ℝ} (hBpos : 0 < Bpos) (hz : 0 < z) : Integrable (fun ω : Ω =>
  expDefect z (X ω / Bpos)) P := by
  have hXdiv : Integrable (fun ω : Ω => X ω / Bpos) P := hXint.div_const _
  have hexp : Integrable (fun ω : Ω => Real.exp ((-z) * (X ω / Bpos))) P := by
    refine Integrable.of_bound
      (f := fun ω : Ω => Real.exp ((-z) * (X ω / Bpos)))
      (by fun_prop) (Real.exp (z / Bpos)) (hlower.mono fun ω hlow => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr; have hdiv : (-1 : ℝ) /
      Bpos ≤ X ω / Bpos :=
      div_le_div_of_nonneg_right hlow hBpos.le
    have hterm : 0 ≤ z * (X ω / Bpos + 1 / Bpos) := by
      apply mul_nonneg hz.le
      have hEq : (-1 : ℝ) / Bpos = -(1 / Bpos) := by ring
      linarith
    have hineq : (-z) * (X ω / Bpos) ≤ z / Bpos := by
      have hEq : z / Bpos - (-z) * (X ω / Bpos) = z * (X ω / Bpos + 1 / Bpos) := by field_simp; ring
      linarith
    exact hineq
  have h := (hexp.sub (integrable_const (1 : ℝ))).add (hXdiv.const_mul z)
  refine h.congr ?_
  filter_upwards with ω; simp [expDefect]
private theorem integral_expDefect_convex_comb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → ℝ} (hXint : Integrable X P) (hXmeas : AEMeasurable X P) (hlower
  : ∀ᵐ ω ∂P, -1 ≤ X ω) {Bpos z w θ : ℝ} (hBpos : 0 < Bpos) (hz : 0 < z) (hw : 0 < w) (hθ0 : 0 ≤ θ)
  (hθ1 : θ ≤ 1) : (∫ ω, expDefect (θ * z + (1 - θ) * w) (X ω / Bpos) ∂P) ≤ θ * (∫ ω, expDefect z (X
  ω / Bpos) ∂P) + (1 - θ) * (∫ ω, expDefect w (X ω / Bpos) ∂P) := by
  have hz' : 0 < θ * z + (1 - θ) * w := by
    rcases eq_or_lt_of_le hθ0 with rfl | hθpos
    · simpa using hw
    · have h1 : 0 < θ * z := mul_pos hθpos hz
      have h2 : 0 ≤ (1 - θ) * w := mul_nonneg (by linarith) hw.le
      linarith
  have hint1 := integrable_expDefect_comp hXint hXmeas hlower hBpos hz'
  have hintz := integrable_expDefect_comp hXint hXmeas hlower hBpos hz
  have hintw := integrable_expDefect_comp hXint hXmeas hlower hBpos hw
  calc (∫ ω, expDefect (θ * z + (1 - θ) * w) (X ω / Bpos) ∂P)
      ≤ ∫ ω, (θ * expDefect z (X ω / Bpos) + (1 - θ) * expDefect w (X ω / Bpos)) ∂P :=
        integral_mono_ae hint1 ((hintz.const_mul θ).add (hintw.const_mul (1 - θ)))
          (ae_of_all _ fun ω => expDefect_convex_comb z w (X ω / Bpos) θ hθ0 hθ1)
    _ = θ * (∫ ω, expDefect z (X ω / Bpos) ∂P) +
          (1 - θ) * (∫ ω, expDefect w (X ω / Bpos) ∂P) := by
        rw [integral_add (hintz.const_mul θ) (hintw.const_mul (1 - θ)), integral_const_mul,
          integral_const_mul]
private theorem pgfDefect_eq_mul_integral {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit :
  ν.offspringMean = 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : pgfDefect ν u = (1 - u) * ∫ k : ℕ,
  (Real.exp ((-(-Real.log (1 - u))) * ((k : ℝ) - 1)) - 1 + (-Real.log (1 - u)) * ((k : ℝ) - 1)) ∂ν
  := by
  set t : ℝ := -Real.log (1 - u) with ht_def
  have h1u : 0 < 1 - u := by linarith
  have ht0 : 0 ≤ t := by rw [ht_def]; exact neg_nonneg.mpr (Real.log_nonpos h1u.le (by linarith))
  have htu : Real.exp (-t) = 1 - u := by rw [ht_def, neg_neg, Real.exp_log h1u]
  have hintk : Integrable (fun k : ℕ => (k : ℝ)) ν :=
    MeasureTheory.Measure.integrable_natCast_of_offspringMean_eq_one hcrit
  have hint_lin : Integrable (fun k : ℕ => (k : ℝ) - 1) ν :=
    hintk.sub (integrable_const (1 : ℝ))
  have hint_exp : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1))) ν := by
    refine Integrable.of_bound (f := fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1)))
      (by fun_prop) (Real.exp t) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr; nlinarith [ht0]
  have hint_pow : Integrable (fun k : ℕ => (1 - u) ^ k) ν := by
    refine Integrable.of_bound (f := fun k : ℕ => (1 - u) ^ k)
      (by fun_prop) (1 : ℝ) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg h1u.le k)]; exact pow_le_one₀ h1u.le (by linarith)
  have hpow : ∀ k : ℕ, (1 - u) ^ k - (1 - u) = (1 - u) * (Real.exp ((-t) * ((k : ℝ) - 1)) - 1) := by
    intro k
    have hk : ((1 - u) ^ k : ℝ) = (1 - u) * Real.exp ((-t) * ((k : ℝ) - 1)) := by
      calc (1 - u) ^ k = ((1 - u) : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]
        _ = Real.exp (Real.log (1 - u) * k) := Real.rpow_def_of_pos h1u _
        _ = (1 - u) * Real.exp ((-t) * ((k : ℝ) - 1)) := by
            have hlog : Real.log (1 - u) = -t := by rw [ht_def]; ring
            rw [hlog]; rw [← htu, ← Real.exp_add]; congr 1; ring
    rw [hk]; ring
  have hpgf : pgfDefect ν u = ∫ k : ℕ, ((1 - u) ^ k - (1 - u)) ∂ν := by
    unfold pgfDefect; rw [pgf_def]; simp only [id_eq]; have hc : Integrable (fun _ : ℕ => (1 - u)) ν
      := integrable_const _; rw [integral_sub hint_pow hc]; congr 1; rw [integral_const,
      probReal_univ, one_smul]
  rw [hpgf]
  calc ∫ k : ℕ, ((1 - u) ^ k - (1 - u)) ∂ν
      = ∫ k : ℕ, (1 - u) * (Real.exp ((-t) * ((k : ℝ) - 1)) - 1) ∂ν := by
        exact integral_congr_ae (ae_of_all _ hpow)
    _ = (1 - u) * ∫ k : ℕ, (Real.exp ((-t) * ((k : ℝ) - 1)) - 1) ∂ν := by rw [integral_const_mul]
    _ = (1 - u) * ∫ k : ℕ,
          (Real.exp ((-t) * ((k : ℝ) - 1)) - 1 + t * ((k : ℝ) - 1)) ∂ν := by
        congr 1
        have hlin0 : ∫ k : ℕ, t * ((k : ℝ) - 1) ∂ν = 0 := by
          rw [integral_const_mul, integral_sub hintk (integrable_const (1 : ℝ))]; rw
            [MeasureTheory.Measure.integral_natCast_eq_one_of_offspringMean_eq_one hcrit]; rw
            [integral_const, probReal_univ, one_smul]; norm_num
        have hexp1 : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1)) - 1) ν :=
          hint_exp.sub (integrable_const (1 : ℝ))
        have hlin : Integrable (fun k : ℕ => t * ((k : ℝ) - 1)) ν :=
          hint_lin.const_mul t
        rw [integral_add hexp1 hlin, hlin0, add_zero]
/-- A critical offspring law with a positive-scale stable limit is not the point mass at `1`. -/
theorem offspring_singleton_one_ne_one {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
  (hα : α ∈ Ioo 1 2) (_hcrit : ν.offspringMean = 1) (hB : ∀ n : ℕ, 0 < B n) (hconv : ∀ F : ℝ →ᵇ ℝ,
  Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) : ν
  {1} ≠ 1 := by
  intro h1eq; let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν; let X : ℕ → (ℕ → ℕ) → ℝ
    := fun i ω => (ω i : ℝ) - 1
  have hstep : Measurable (fun k : ℕ => (k : ℝ) - 1) := by
    have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    exact hc.sub measurable_const
  have hindep_eval : iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) => ω i) P := by
    simpa only [P] using
      iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun (_ : ℕ) (k : ℕ) => k)
        (fun _ => measurable_id)
  have hindep : iIndepFun X P := by
    simpa only [X, Function.comp_def] using
      hindep_eval.comp (fun _ => fun k : ℕ => (k : ℝ) - 1) (fun _ => hstep)
  have hXmap : ∀ i : ℕ, P.map (X i) = ν.map (fun k : ℕ => (k : ℝ) - 1) := by
    intro i; have heq : X i = (fun k : ℕ => (k : ℝ) - 1) ∘ (fun ω : ℕ → ℕ => ω i) := rfl; rw [heq, ←
      Measure.map_map hstep (measurable_pi_apply i)]; simpa only [P] using congrArg (fun μ => μ.map
      (fun k : ℕ => (k : ℝ) - 1))
      (Measure.infinitePi_map_eval (fun _ : ℕ => ν) i)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨((hstep.comp (measurable_pi_apply i)).aemeasurable),
      ((hstep.comp (measurable_pi_apply 0)).aemeasurable),
      by rw [hXmap i, hXmap 0]⟩
  have hQprob : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self (show α ∈ Ioo (0 : ℝ) 2 from ⟨by
      linarith [hα.1], hα.2⟩)) (by simp) _ _
  let : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id (fun
    _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (ι := ℕ) (E := ℝ) (Ω := fun _ : ℕ => ℕ → ℕ) (Ω' := ℝ)
      (μ := fun _ : ℕ => P) (μ' := stableMeasure α 1 (stableScale α) (stableLocation α))
      (Z := id) (X := fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) (l := atTop)
      ℝ (fun n => by
        refine (Finset.aemeasurable_sum (Finset.range n) fun i _ => (hident
          i).aemeasurable_fst).div_const (B n) |>.congr ?_
        filter_upwards with ω; simp [Finset.sum_apply]) aemeasurable_id).2 ?_
    intro F; simpa only [id_eq, P, X] using hconv F
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have htail := hindep.tendsto_natCast_mul_measureReal_mul_norming_lt
    (α := α) (β := 1) (s := stableScale α) (m := stableLocation α)
    (b := fun _ : ℕ => (0 : ℝ)) hident (Eventually.of_forall hB)
    (stableScale_pos hαIoc).ne' (by simpa only [sub_zero, X] using hconvQ)
    (x := 1) one_pos
  have hνdirac : ν = Measure.dirac 1 :=
    Measure.eq_dirac_of_measure_singleton_eq_one h1eq
  have hnull : P {ω : ℕ → ℕ | ω 0 ≠ 1} = 0 := by
    have hmap : P.map (fun ω : ℕ → ℕ => ω 0) = ν := by
      simpa only [P] using (Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0)
    have hset : {ω : ℕ → ℕ | ω 0 ≠ 1} = (fun ω : ℕ → ℕ => ω 0) ⁻¹' ({1}ᶜ : Set ℕ) := rfl
    have hmeas : MeasurableSet ({1}ᶜ : Set ℕ) := (measurableSet_singleton 1).compl
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) hmeas, hmap, hνdirac]; simp
  have hPtail_zero : ∀ n : ℕ, P.real {ω | (1 : ℝ) * B n < X 0 ω} = 0 := by
    intro n; rw [measureReal_def]
    have hmeasure0 : P {ω | (1 : ℝ) * B n < X 0 ω} = 0 := by
      apply measure_mono_null _ hnull
      intro ω hω; simp only [Set.mem_ofPred_eq, one_mul] at hω; intro hω1
      have hX0 : X 0 ω = 0 := by simp only [X, hω1]; norm_num
      rw [hX0] at hω; linarith [hB n]
    rw [hmeasure0]; simp
  have hzero_lim : Tendsto (fun n : ℕ => (n : ℝ) * P.real {ω | (1 : ℝ) * B n < X 0 ω}) atTop (𝓝 0)
    := by
    simp only [hPtail_zero, mul_zero]; exact tendsto_const_nhds
  have hCpos : 0 < stableTailConstant α := stableTailConstant_pos
    (show α ∈ Ioo (0 : ℝ) 2 from ⟨by linarith [hα.1], hα.2⟩)
  have hsRpos : 0 < (stableScale α : ℝ) := coe_stableScale_pos hαIoc
  have hLpos : 0 < stableTailConstant α * (1 + 1) * (stableScale α / 1) ^ α := by
    apply mul_pos
    · apply mul_pos hCpos
      norm_num
    · apply Real.rpow_pos_of_pos
      simpa using hsRpos
  have huniq := tendsto_nhds_unique htail hzero_lim
  linarith
private theorem convexOn_expDefect_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZint : Integrable Z P) (hZmeas : AEMeasurable Z P) (hlower
  : ∀ᵐ ω ∂P, -1 ≤ Z ω) {Bval : ℝ} (hBpos : 0 < Bval) (n : ℕ) : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z :
  ℝ => (n : ℝ) * ∫ ω, expDefect z (Z ω / Bval) ∂P) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro z hz w hw a b ha hb hab; have hz0 : 0 < z := hz; have hw0 : 0 < w := hw
  have hb' : b = 1 - a := by linarith
  rw [hb']; simp only [smul_eq_mul]; have hcomb := integral_expDefect_convex_comb hZint hZmeas
    hlower
    (Bpos := Bval) (z := z) (w := w) (θ := a) hBpos hz0 hw0 ha (by linarith)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc (n : ℝ) * (∫ ω, expDefect (a * z + (1 - a) * w) (Z ω / Bval) ∂P)
      ≤ (n : ℝ) * (a * (∫ ω, expDefect z (Z ω / Bval) ∂P) + (1 - a) * (∫ ω, expDefect w (Z ω / Bval)
        ∂P)) :=
        mul_le_mul_of_nonneg_left hcomb hn
    _ = a * ((n : ℝ) * (∫ ω, expDefect z (Z ω / Bval) ∂P)) +
          (1 - a) * ((n : ℝ) * (∫ ω, expDefect w (Z ω / Bval) ∂P)) := by ring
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
  have hXmeas : ∀ i : ℕ, Measurable (X i) := fun i => hstep.comp (measurable_pi_apply i)
  have hindep_eval : iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) => ω i) P := by
    simpa only [P] using
      iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun (_ : ℕ) (k : ℕ) => k)
        (fun _ => measurable_id)
  have hindep : iIndepFun X P := by
    simpa only [X, Function.comp_def] using
      hindep_eval.comp (fun _ => fun k : ℕ => (k : ℝ) - 1) (fun _ => hstep)
  have hXmap : ∀ i : ℕ, P.map (X i) = ν.map (fun k : ℕ => (k : ℝ) - 1) := by
    intro i; have heq : X i = (fun k : ℕ => (k : ℝ) - 1) ∘ (fun ω : ℕ → ℕ => ω i) := rfl; rw [heq, ←
      Measure.map_map hstep (measurable_pi_apply i)]; simpa only [P] using congrArg (fun μ => μ.map
      (fun k : ℕ => (k : ℝ) - 1))
      (Measure.infinitePi_map_eval (fun _ : ℕ => ν) i)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hXmeas i).aemeasurable, (hXmeas 0).aemeasurable, by rw [hXmap i, hXmap 0]⟩
  have hIIDeval : HasLaw (fun ω : ℕ → ℕ => ω 0) ν P :=
    ⟨(measurable_pi_apply 0).aemeasurable, by
      simpa only [P] using (Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0)⟩
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self (show α ∈ Ioo (0 : ℝ) 2 from ⟨by
      linarith [hα.1], hα.2⟩)) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id (fun
    _ : ℕ => P) Q := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (ι := ℕ) (E := ℝ) (Ω := fun _ : ℕ => ℕ → ℕ) (Ω' := ℝ)
      (μ := fun _ : ℕ => P) (μ' := Q) (Z := id)
      (X := fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) (l := atTop)
      ℝ (fun n => by
        refine (Finset.aemeasurable_sum (Finset.range n) fun i _ => (hident
          i).aemeasurable_fst).div_const (B n) |>.congr ?_
        filter_upwards with ω; simp [Finset.sum_apply]) aemeasurable_id).2 ?_
    intro F; simpa only [id_eq, P, X] using hconv F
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
      have h := hIIDeval.integral_comp (f := fun k : ℕ => (k : ℝ))
        (Measurable.of_discrete.aestronglyMeasurable)
      have h' : (∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂P) = ∫ k : ℕ, (k : ℝ) ∂ν := by
        simpa [Function.comp_def] using h
      rw [h', MeasureTheory.Measure.integral_natCast_eq_one_of_offspringMean_eq_one hcrit]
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
    (n : ℝ) * ∫ ω, expDefect z (X 0 ω / B n) ∂P
  have hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α)) := by
    intro z hz; have h := tendsto_natCast_mul_integral_phi hindep hident hX0int hmean hlower
      hα hB hBtop hconvF hz
    simpa only [T, expDefect, Q] using h
  have hconvT : ∀ n : ℕ, ConvexOn ℝ (Set.Ioi (0 : ℝ)) (T n) := by
    intro n; exact convexOn_expDefect_integral hX0int hX0meas hlower (hB n) n
  have hu_event : ∀ᶠ n : ℕ in atTop, 0 < y / B n ∧ y / B n < 1 := by
    filter_upwards [hBtop.eventually_gt_atTop y] with n hn; exact ⟨div_pos hy (hB n), (div_lt_one
      (hB n)).2 hn⟩
  have hu0 : Tendsto (fun n : ℕ => y / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hBtop
  let z : ℕ → ℝ := fun n => -B n * Real.log (1 - y / B n)
  have hratio : Tendsto (fun n : ℕ => -Real.log (1 - y / B n) / (y / B n)) atTop (𝓝 1) := by
    have hlow : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ -Real.log (1 - y / B n) / (y / B n) := by
      filter_upwards [hu_event] with n hn
      have h1u : 0 < 1 - y / B n := by linarith [hn.2]
      have hlog := Real.log_le_sub_one_of_pos h1u
      have hnum : y / B n ≤ -Real.log (1 - y / B n) := by linarith
      exact (one_le_div hn.1).2 hnum
    have hup : ∀ᶠ n : ℕ in atTop, -Real.log (1 - y / B n) / (y / B n) ≤ 1 / (1 - y / B n) := by
      filter_upwards [hu_event] with n hn
      have h1u : 0 < 1 - y / B n := by linarith [hn.2]
      have hlog : -Real.log (1 - y / B n) = Real.log ((1 - y / B n)⁻¹) := by rw [Real.log_inv]
      rw [hlog]; have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); have hdiv :=
        div_le_div_of_nonneg_right hle hn.1.le
      have hBm : B n - y ≠ 0 := by
        have hlt : y < B n := (div_lt_one (hB n)).1 hn.2
        linarith
      have hEq : ((1 - y / B n)⁻¹ - 1) / (y / B n) = 1 / (1 - y / B n) := by
        field_simp [hy.ne', (hB n).ne', hn.1.ne', h1u.ne', hBm]; ring
      rwa [hEq] at hdiv
    have hup_lim : Tendsto (fun n : ℕ => 1 / (1 - y / B n)) atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ => 1 - y / B n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
      have hinv : Tendsto (fun n : ℕ => (1 - y / B n)⁻¹) atTop (𝓝 1) := by
        simpa using hden.inv₀ one_ne_zero
      simpa [one_div] using hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hup_lim hlow hup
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
    filter_upwards [hu_event] with n hn; have hBpos : 0 < B n := hB n; have hD :=
      pgfDefect_eq_mul_integral hcrit (div_pos hy hBpos) hn.2
    have hi_eq : (∫ k : ℕ, (Real.exp ((-(-Real.log (1 - y / B n))) * ((k : ℝ) - 1)) - 1 + (-Real.log
      (1 - y / B n)) * ((k : ℝ) - 1)) ∂ν) = ∫ ω, expDefect (z n) (X 0 ω / B n) ∂P := by
      have hνeq : (∫ k : ℕ, (Real.exp ((-(-Real.log (1 - y / B n))) * ((k : ℝ) - 1)) - 1 +
        (-Real.log (1 - y / B n)) * ((k : ℝ) - 1)) ∂ν) = ∫ k : ℕ, expDefect (-Real.log (1 - y / B
        n)) ((k : ℝ) - 1) ∂ν := by
        apply integral_congr_ae
        filter_upwards with k; simp only [expDefect, neg_neg]
      have hp : (∫ ω : ℕ → ℕ, expDefect (-Real.log (1 - y / B n)) (X 0 ω) ∂P) = ∫ k : ℕ, expDefect
        (-Real.log (1 - y / B n)) ((k : ℝ) - 1) ∂ν := by
        have h := hIIDeval.integral_comp
          (f := fun k : ℕ => expDefect (-Real.log (1 - y / B n)) ((k : ℝ) - 1))
          (Measurable.of_discrete.aestronglyMeasurable)
        simpa [Function.comp_def, X] using h
      rw [hνeq, ← hp]; trans ∫ ω, expDefect ((-Real.log (1 - y / B n)) * B n) (X 0 ω / B n) ∂P
      · apply integral_congr_ae
        filter_upwards with ω; unfold expDefect; field_simp [hBpos.ne']
      · have hz_eq : (-Real.log (1 - y / B n)) * B n = z n := by
          dsimp only [z]; ring
        rw [hz_eq]
    have hval : pgfDefect ν (y / B n) = (1 - y / B n) * (∫ ω, expDefect (z n) (X 0 ω / B n) ∂P) :=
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
