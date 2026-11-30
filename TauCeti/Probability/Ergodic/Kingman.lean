/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Ergodic.SubadditiveProcess

import Mathlib.Dynamics.BirkhoffSum.Integrable
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Topology.Instances.EReal

/-!
# Kingman's subadditive ergodic theorem

This file proves Kingman's subadditive ergodic theorem in its almost-everywhere, `L¹`, and
ergodic forms for subadditive processes (`TauCeti.IsSubadditiveProcess`).

## Main results

* `TauCeti.IsSubadditiveProcess.ae_tendsto`: Kingman's subadditive ergodic theorem (almost
  everywhere convergence in `EReal` when `max (f 1 ·) 0` is integrable).
* `TauCeti.IsSubadditiveProcess.tendsto_L1`: `L¹` convergence and integral identity when the growth
  constant is finite.
* `TauCeti.IsSubadditiveProcess.ae_tendsto_rate_of_ergodic`: for ergodic `T` on a probability
  space, `f n / n → subadditiveRate μ f` almost everywhere in `EReal`.

## References

* M. Viana, Lectures on Lyapunov Exponents, Cambridge University Press, 2014, Ch. 3.
* O. Kallenberg, Foundations of Modern Probability, 3rd ed., Springer, 2021, Thm. 25.20.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti

section Kingman

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

private lemma ae_all_pos {P : ℕ → Ω → Prop} (hP : ∀ n, 0 < n → ∀ᵐ x ∂μ, P n x) :
    ∀ᵐ x ∂μ, ∀ n, 0 < n → P n x :=
  ae_all_iff.mpr fun n ↦
    if hn : 0 < n then (hP n hn).mono fun _ hx _ ↦ hx else ae_of_all _ fun _ h ↦ (hn h).elim

/-! ### Liminf, limsup, invariance, and Birkhoff upper bounds -/

private def fLiminf (f : ℕ → Ω → ℝ) (x : Ω) : EReal :=
  liminf (fun n : ℕ ↦ ((f n x / n : ℝ) : EReal)) atTop

private def fLimsup (f : ℕ → Ω → ℝ) (x : Ω) : EReal :=
  limsup (fun n : ℕ ↦ ((f n x / n : ℝ) : EReal)) atTop

private def mkF {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (n : ℕ) (x : Ω) : ℝ :=
  if hn : 0 < n then (hf.aestronglyMeasurable n hn).mk (f n) x else 0

private lemma measurable_mkF {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (n : ℕ) :
    Measurable (mkF hf n) := by
  unfold mkF; split_ifs with hn
  exacts [(hf.aestronglyMeasurable n hn).stronglyMeasurable_mk.measurable, measurable_const]

private lemma ae_eq_mkF {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → f n x = mkF hf n x :=
  ae_all_pos fun n hn ↦ (hf.aestronglyMeasurable n hn).ae_eq_mk.mono fun _ hx ↦
    by unfold mkF; split_ifs; exact hx

private lemma aemeasurable_fLiminf {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    AEMeasurable (fLiminf f) μ :=
  AEMeasurable.congr (Measurable.liminf fun n ↦
    measurable_coe_real_ereal.comp ((measurable_mkF hf n).div_const (n : ℝ))).aemeasurable <|
    (ae_eq_mkF hf).mono fun _ hx ↦ liminf_congr ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp; rw [hx n hn])

private lemma aemeasurable_fLimsup {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    AEMeasurable (fLimsup f) μ :=
  AEMeasurable.congr (Measurable.limsup fun n ↦
    measurable_coe_real_ereal.comp ((measurable_mkF hf n).div_const (n : ℝ))).aemeasurable <|
    (ae_eq_mkF hf).mono fun _ hx ↦ limsup_congr ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp; rw [hx n hn])

private lemma ereal_limsup_mul_add_eq {u b a : ℕ → EReal} (hb : Tendsto b atTop (𝓝 1))
    (ha : Tendsto a atTop (𝓝 0)) : limsup (u * b + a) atTop = limsup u atTop :=
  (le_antisymm
    ((EReal.limsup_add_le (.inr (by simp [ha.limsup_eq]))
      (.inr (by simp [ha.limsup_eq]))).trans (by simp [ha.limsup_eq]))
    (by simpa [ha.liminf_eq] using EReal.le_limsup_add (u := u * b) (v := a) (f := atTop))).trans
    (EReal.limsup_mul_eq_of_tendsto_one hb)

private lemma ereal_liminf_mul_add_eq {u b a : ℕ → EReal} (hb : Tendsto b atTop (𝓝 1))
    (ha : Tendsto a atTop (𝓝 0)) : liminf (u * b + a) atTop = liminf u atTop := by
  have hneg : -(u * b + a) =ᶠ[atTop] (-u) * b + (-a) := by
    filter_upwards [ha.eventually (Ioo_mem_nhds (by norm_num : (-1 : EReal) < 0)
      (by norm_num : (0 : EReal) < 1))] with n hn
    obtain ⟨r, hr⟩ : ∃ r : ℝ, a n = r :=
      ⟨(a n).toReal, (EReal.coe_toReal hn.2.ne_top hn.1.ne_bot).symm⟩
    simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, hr]
    by_cases hbot : u n * b n = ⊥; · simp [hbot, ← EReal.coe_neg]
    by_cases htop : u n * b n = ⊤; · simp [htop]
    have hs : u n * b n = ((u n * b n).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    conv_lhs => rw [hs, ← EReal.coe_add, ← EReal.coe_neg]
    rw [neg_add, EReal.coe_add, EReal.coe_neg, EReal.coe_neg, ← hs, EReal.neg_mul]
  have ha' : Tendsto (-a) atTop (𝓝 0) :=
    ((continuous_neg.tendsto (0 : EReal)).comp ha).trans (by simp)
  rw [← neg_neg (liminf (u * b + a) atTop), ← EReal.limsup_neg, limsup_congr hneg,
    ereal_limsup_mul_add_eq hb ha', ← EReal.liminf_neg, neg_neg]

private lemma ae_fLiminf_and_fLimsup_le_comp {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    ∀ᵐ x ∂μ, fLiminf f x ≤ fLiminf f (T x) ∧ fLimsup f x ≤ fLimsup f (T x) := by
  filter_upwards [ae_all_pos (μ := μ) fun n hn ↦ hf.ae_le 1 n one_pos hn] with x hx
  let u : ℕ → EReal := fun n ↦ ((f n (T x) / n : ℝ) : EReal)
  let b : ℕ → EReal := fun n ↦ (((n : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)
  let a : ℕ → EReal := fun n ↦ ((f 1 x / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)
  have hb : Tendsto b atTop (𝓝 1) := EReal.tendsto_coe.mpr <| by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_natCast_div_add_atTop (1 : ℝ)
  have ha : Tendsto a atTop (𝓝 0) := EReal.tendsto_coe.mpr <| by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _
  have hle : ∀ᶠ n in atTop, ((f (n + 1) x / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤ (u * b + a) n :=
    (eventually_gt_atTop 0).mono fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Pi.add_apply, Pi.mul_apply, u, b, a, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff, div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      exact (Nat.add_comm 1 n ▸ hx n hn).trans_eq (by simp only [iterate_one]; field_simp; ring)
  exact ⟨by rw [fLiminf, ← liminf_nat_add _ 1]; exact (liminf_le_liminf hle (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq (ereal_liminf_mul_add_eq hb ha),
    by rw [fLimsup, ← limsup_nat_add _ 1]; exact (limsup_le_limsup hle (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq (ereal_limsup_mul_add_eq hb ha)⟩

private lemma ae_eq_comp_of_ae_le_comp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {h : Ω → EReal} (hm : AEMeasurable h μ) (hle : h ≤ᵐ[μ] h ∘ T) : h ∘ T =ᵐ[μ] h := by
  let g := hm.mk h
  have hgle := hm.ae_eq_mk.symm.le.trans (hle.trans (hT.quasiMeasurePreserving.ae hm.ae_eq_mk.le))
  have hq : ∀ q : ℚ, ∀ᵐ x ∂μ, ((q : ℝ) : EReal) < g (T x) → ((q : ℝ) : EReal) < g x := fun q ↦ by
    let s : Set Ω := g ⁻¹' Set.Ioi ((q : ℝ) : EReal)
    have hs : MeasurableSet s := hm.measurable_mk measurableSet_Ioi
    have hnull1 : μ (s \ T ⁻¹' s) = 0 := measure_mono_null (t := {x | ¬ g x ≤ g (T x)})
      (fun _ hx hle' ↦ hx.2 (lt_of_lt_of_le hx.1 hle')) (ae_iff.mp hgle)
    have heq : μ (s ∩ T ⁻¹' s) + μ (s \ T ⁻¹' s) = μ (T ⁻¹' s ∩ s) + μ (T ⁻¹' s \ s) := by
      rw [measure_inter_add_sdiff s (hT.measurable hs),
        measure_inter_add_sdiff (T ⁻¹' s) hs, hT.measure_preimage hs.nullMeasurableSet]
    rw [hnull1, add_zero, inter_comm s (T ⁻¹' s)] at heq
    filter_upwards [compl_mem_ae_iff.mpr ((ENNReal.add_right_inj (measure_ne_top μ _)).mp
      (heq.symm.trans (add_zero _).symm))] with x hx hTx
    by_contra h; exact hx ⟨hTx, h⟩
  have hge : g ∘ T ≤ᵐ[μ] g := by
    filter_upwards [ae_all_iff.mpr hq] with x hx; by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt; exact hq1.not_ge (hx q hq2).le
  exact (hT.quasiMeasurePreserving.ae_eq_comp hm.ae_eq_mk).trans
    ((EventuallyLE.antisymm hge hgle).trans hm.ae_eq_mk.symm)

private lemma ae_fLimsup_le_condExp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    ∀ᵐ x ∂μ, fLimsup f x ≤
      ((μ[fun y ↦ max (f 1 y) 0 | MeasurableSpace.invariants T] x : ℝ) : EReal) := by
  have hle := ae_all_pos (μ := μ) fun n hn ↦
    (hf.ae_le_birkhoffSum hT.quasiMeasurePreserving hn).mono fun x hx ↦ by
      have hb : birkhoffSum T (f 1) n x ≤ birkhoffSum T (fun y ↦ max (f 1 y) 0) n x :=
        Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
      simpa only [← inv_mul_eq_div] using
        div_le_div_of_nonneg_right (hx.trans hb) (Nat.cast_nonneg n)
  filter_upwards [hle, hT.ae_tendsto_birkhoffAverage_condExp hf1] with x hx hlim
  rw [← (EReal.tendsto_coe.mpr hlim).limsup_eq]
  refine limsup_le_limsup ((eventually_gt_atTop 0).mono fun n hn ↦
    EReal.coe_le_coe_iff.mpr ?_) (by isBoundedDefault) (by isBoundedDefault)
  simpa only [birkhoffAverage, smul_eq_mul, ← inv_mul_eq_div] using hx n hn

/-! ### Upper bound via block Birkhoff averaging -/

private lemma ae_le_birkhoffSum_iterate {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    {m : ℕ} (hm : 0 < m) (q : ℕ) (hq : 0 < q) :
    ∀ᵐ x ∂μ, f (q * m) x ≤ birkhoffSum T^[m] (f m) q x := by
  induction q with
  | zero => exact (hq.ne rfl).elim
  | succ q ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [birkhoffSum_one_apply]
    · have hqpos := Nat.pos_of_ne_zero hq0
      filter_upwards [ih hqpos, hf.ae_le (q * m) m (Nat.mul_pos hqpos hm) hm] with x hx hstep
      rw [Nat.add_one_mul, birkhoffSum_add_right_apply, birkhoffSum_one_apply, ← iterate_mul,
        Nat.mul_comm m q]; linarith

private lemma ae_le_birkhoffSum_div_rem (hT : QuasiMeasurePreserving T μ μ) {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {m : ℕ} (hm : 0 < m) :
    let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
    ∀ᵐ x ∂μ, ∀ n : ℕ, m ≤ n → f n x ≤
      birkhoffSum T^[m] (f m) (n / m) x + birkhoffSum T φ₁ m (T^[m]^[n / m] x) := by
  intro φ₁
  have h0 : ∀ᵐ x ∂μ, ∀ q r : ℕ, 0 < q → r < m → f (q * m + r) x ≤
      birkhoffSum T^[m] (f m) q x + birkhoffSum T φ₁ m (T^[m]^[q] x) := by
    refine ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun r ↦ ?_
    by_cases hq : 0 < q; swap; · exact ae_of_all _ fun _ h _ ↦ (hq h).elim
    by_cases hrm : r < m; swap; · exact ae_of_all _ fun _ _ h ↦ (hrm h).elim
    rcases eq_or_ne r 0 with rfl | hr0
    · filter_upwards [ae_le_birkhoffSum_iterate hf hm q hq] with x hx _ _
      exact hx.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
    · have hr := Nat.pos_of_ne_zero hr0
      filter_upwards [ae_le_birkhoffSum_iterate hf hm q hq,
        hf.ae_le (q * m) r (Nat.mul_pos hq hm) hr,
        (hT.iterate (q * m)).ae (hf.ae_le_birkhoffSum hT hr)] with x hq' hadd hbir _ _
      have hb12 : birkhoffSum T (f 1) r (T^[q * m] x) ≤ birkhoffSum T φ₁ m (T^[m]^[q] x) :=
        (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans <| by
          rw [← iterate_mul, Nat.mul_comm m q]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrm.le)
            fun _ _ _ ↦ le_max_right _ _
      linarith
  filter_upwards [h0] with x hx n hmn
  simpa only [Nat.div_add_mod'] using hx (n / m) (n % m) (Nat.div_pos hmn hm) (Nat.mod_lt n hm)

private lemma tendsto_nat_div_div_self {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmod : Tendsto (fun n : ℕ ↦ ((n % m : ℕ) : ℝ) / n) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun n ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mod_lt n hm).le) (Nat.cast_nonneg n))
      (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hmod).div_const (m : ℝ)
  rw [sub_zero] at ht
  refine ht.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdm : ((n / m : ℕ) : ℝ) * m + (n % m : ℕ) = n := by exact_mod_cast Nat.div_add_mod' n m
  dsimp only; rw [div_eq_div_iff hm0 hn0]; field_simp [hn0]; linarith

private lemma mul_inv_mul_cancel_aux {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b * (a⁻¹ * c)) * b = c := by field_simp

private lemma ae_fLimsup_le_condExp_iterate [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {m : ℕ} (hm : 0 < m) :
    ∀ᵐ x ∂μ, fLimsup f x ≤
      ((μ[f m | MeasurableSpace.invariants T^[m]] x / m : ℝ) : EReal) := by
  let Φ : Ω → ℝ := birkhoffSum T (fun x ↦ max (f 1 x) 0) m
  have hΦ : Integrable Φ μ := integrable_birkhoffSum hT ((hint 1 one_pos).sup (integrable_const 0))
  have hq_top : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm).mpr hn⟩
  have hratio := tendsto_nat_div_div_self hm
  have hratio1 : Tendsto (fun n : ℕ ↦ ((n / m + 1 : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) := by
    have ht := hratio.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at ht
    exact ht.congr' ((eventually_gt_atTop 0).mono fun n _ ↦ by dsimp only; push_cast; rw [add_div])
  filter_upwards [ae_le_birkhoffSum_div_rem hT.quasiMeasurePreserving hf hm,
    (hT.iterate m).ae_tendsto_birkhoffAverage_condExp (hint m hm),
    (hT.iterate m).ae_tendsto_birkhoffAverage_condExp hΦ] with x hx hbir hbirΦ
  let rhs : ℕ → ℝ := fun n ↦ ((n / m : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] (f m) (n / m) x +
    (((n / m + 1 : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] Φ (n / m + 1) x -
      ((n / m : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] Φ (n / m) x)
  have hrhs : Tendsto rhs atTop (𝓝 (μ[f m | MeasurableSpace.invariants T^[m]] x / m)) := by
    simpa only [Function.comp_def, Nat.succ_eq_add_one, sub_self, add_zero, one_div_mul_eq_div]
      using (hratio.mul (hbir.comp hq_top)).add ((hratio1.mul (hbirΦ.comp
        (tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hq_top))).sub (hratio.mul (hbirΦ.comp hq_top)))
  rw [← (EReal.tendsto_coe.mpr hrhs).limsup_eq]
  refine limsup_le_limsup ((eventually_ge_atTop (max m 1)).mono fun n hn ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hn0]
  refine (hx n (le_trans (le_max_left _ _) hn)).trans_eq ?_
  change birkhoffSum T^[m] (f m) (n / m) x + Φ (T^[m]^[n / m] x) = rhs n * n
  rw [show Φ (T^[m]^[n / m] x) = birkhoffSum T^[m] Φ (n / m + 1) x -
    birkhoffSum T^[m] Φ (n / m) x by
    rw [birkhoffSum_add_right_apply, birkhoffSum_one_apply, add_sub_cancel_left]]
  simp only [rhs, birkhoffAverage, smul_eq_mul, add_mul, sub_mul,
    mul_inv_mul_cancel_aux (Nat.cast_ne_zero.mpr (Nat.div_pos (le_trans (le_max_left _ _) hn)
      hm).ne') hn0.ne',
    mul_inv_mul_cancel_aux (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hn0.ne']

private lemma integral_fLimsup_le_div [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hg_int : Integrable (fun x ↦ (fLimsup f x).toReal) μ)
    (hg_bot : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊥) {m : ℕ} (hm : 0 < m) :
    ∫ x, (fLimsup f x).toReal ∂μ ≤ (∫ x, f m x ∂μ) / m := by
  have htop : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊤ :=
    (ae_fLimsup_le_condExp hT hf ((hint 1 one_pos).sup (integrable_const 0))).mono fun _ hx ↦
      (lt_of_le_of_lt hx (EReal.coe_lt_top _)).ne
  refine (integral_mono_ae hg_int (integrable_condExp.div_const _) ?_).trans_eq <| by
    rw [integral_div, integral_condExp (MeasurableSpace.invariants_le T^[m])]
  filter_upwards [ae_fLimsup_le_condExp_iterate hT hf hint hm, htop, hg_bot] with x hx _ hb
  simpa using EReal.toReal_le_toReal hx hb (EReal.coe_ne_top _)

/-! ### Lower bound via greedy orbit decomposition -/

private def truncBadSet {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) : Set Ω :=
  {x | ∃ n ∈ Finset.Icc 1 N, mkF hf n x ≤ n * (ψ x + ε)}

private noncomputable def truncError {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) : Ω → ℝ :=
  (truncBadSet hf ψ ε N)ᶜ.indicator (fun y ↦ max (f 1 y - (ψ y + ε)) 0)

private lemma measurableSet_truncBadSet {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    {ψ : Ω → ℝ} (hψm : Measurable ψ) (ε : ℝ) (N : ℕ) :
    MeasurableSet (truncBadSet hf ψ ε N) := by
  rw [show truncBadSet hf ψ ε N = ⋃ n ∈ Finset.Icc 1 N, {x | mkF hf n x ≤ n * (ψ x + ε)} by
    ext; simp [truncBadSet]]
  exact Finset.measurableSet_biUnion _ fun n _ ↦
    measurableSet_le (measurable_mkF hf n) ((hψm.add measurable_const).const_mul _)

private lemma greedy_partition_bound {F : ℕ → ℕ → ℝ} {b h : ℕ → ℝ} {t : ℕ → ℕ} {c K : ℝ}
    {N M : ℕ} (hsub : ∀ k m n, 0 < m → 0 < n → F k (m + n) ≤ F k m + F (k + m) n)
    (hb : ∀ k r, 0 < r → r ≤ N → F k r ≤ ∑ s ∈ Finset.Ico k (k + r), b s)
    (hb0 : ∀ s, 0 ≤ b s) (hh0 : ∀ s, 0 ≤ h s) (ht1 : ∀ k, 1 ≤ t k) (htN : ∀ k, t k ≤ N)
    (hstep : ∀ k, F k (t k) ≤ t k * c + h k) (hK0 : 0 ≤ K) (hcK : -K ≤ c) :
    ∀ k < M, F k (M - k) ≤ ((M - k : ℕ) : ℝ) * c + N * K +
      (∑ s ∈ Finset.Ico k M, h s) + ∑ s ∈ Finset.Ico (M - N) M, b s := by
  intro k hk
  induction d : M - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    have hlt : k < k + t k := Nat.lt_add_of_pos_right (ht1 k)
    rcases lt_trichotomy (k + t k) M with h1 | h1 | h1
    · have ih' := ih (M - (k + t k)) (by omega) (k + t k) h1 rfl
      have hf := hsub k (t k) (M - (k + t k)) (ht1 k) (by omega)
      rw [show t k + (M - (k + t k)) = M - k by omega] at hf
      have hsum : h k + ∑ s ∈ Finset.Ico (k + t k) M, h s ≤ ∑ s ∈ Finset.Ico k M, h s := by
        have h1' := Finset.single_le_sum (fun s _ ↦ hh0 s) (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
        linarith [Finset.sum_Ico_consecutive h (le_of_lt hlt) (le_of_lt h1)]
      have hc : (t k : ℝ) * c + ((M - (k + t k) : ℕ) : ℝ) * c = ((M - k : ℕ) : ℝ) * c := by
        rw [← add_mul]; congr 1; norm_cast; omega
      rw [← d]; linarith [hstep k]
    · rw [← d, show M - k = t k by omega]
      have := Finset.single_le_sum (fun s _ ↦ hh0 s) (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩)
      have := mul_nonneg (Nat.cast_nonneg N) hK0
      have : 0 ≤ ∑ s ∈ Finset.Ico (M - N) M, b s := Finset.sum_nonneg fun s _ ↦ hb0 s
      linarith [hstep k]
    · have hr : M - k ≤ N := by have := htN k; omega
      have hfr := Nat.add_sub_cancel' hk.le ▸ hb k (M - k) (by omega) hr
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := b) (s := Finset.Ico k M)
        (t := Finset.Ico (M - N) M) (Finset.Ico_subset_Ico_left (by omega)) fun _ _ _ ↦ hb0 _
      have : 0 ≤ ((M - k : ℕ) : ℝ) * c + (N : ℝ) * K := by
        have hmkN : ((M - k : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hr; nlinarith
      have : 0 ≤ ∑ s ∈ Finset.Ico k M, h s := Finset.sum_nonneg fun s _ ↦ hh0 s
      rw [← d]; linarith

private lemma integrable_of_bddBetween [IsFiniteMeasure μ]
    {φ₁ : Ω → ℝ} {K : ℕ} {g : Ω → EReal} (hm : AEMeasurable g μ)
    (hg_low : ∀ᵐ x ∂μ, (-(K : ℝ) : EReal) ≤ g x)
    (hg_top : ∀ᵐ x ∂μ, g x ≤ ((μ[φ₁ | MeasurableSpace.invariants T] x : ℝ) : EReal)) :
    Integrable (fun x ↦ (g x).toReal) μ := by
  let C : Ω → ℝ := μ[φ₁ | MeasurableSpace.invariants T]
  refine Integrable.mono' ((integrable_condExp (m := MeasurableSpace.invariants T)
      (μ := μ) (f := φ₁)).abs.add (integrable_const (K : ℝ)))
    hm.ereal_toReal.aestronglyMeasurable ?_
  filter_upwards [hg_low, hg_top] with x hl ht
  have hbot : g x ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
  have htop : g x ≠ ⊤ := (lt_of_le_of_lt ht (EReal.coe_lt_top _)).ne
  rw [← EReal.coe_neg] at hl
  have hlo := (EReal.toReal_le_toReal hl (EReal.coe_ne_bot _) htop).trans_eq' (EReal.toReal_coe _)
  have hhi : (g x).toReal ≤ C x := by
    simpa using EReal.toReal_le_toReal ht hbot (EReal.coe_ne_top _)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  exact ⟨by linarith [abs_nonneg (C x)],
    by linarith [le_abs_self (C x), (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]⟩

private lemma ae_fLiminf_toReal_inv_and_bdd [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    (∀ᵐ x ∂μ, -(K : ℝ) ≤ (fLiminf f x).toReal ∧ fLiminf f x ≠ ⊤ ∧
      fLiminf f x ≠ ⊥ ∧ (fLiminf f x).toReal ≤ (fLimsup f x).toReal) ∧
    Integrable (fun x ↦ (fLiminf f x).toReal) μ ∧ Integrable (fun x ↦ (fLimsup f x).toReal) μ := by
  have hφ₁ : Integrable (fun x ↦ max (f 1 x) 0) μ := (hint 1 one_pos).sup (integrable_const 0)
  let C : Ω → ℝ := μ[fun x ↦ max (f 1 x) 0 | MeasurableSpace.invariants T]
  have hlow_inf : ∀ᵐ x ∂μ, (-(K : ℝ) : EReal) ≤ fLiminf f x :=
    (ae_all_pos (μ := μ) fun n hn ↦ (hK n hn).mono fun x hx ↦
      EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hx)).mono fun _ hx ↦
      le_liminf_of_le (by isBoundedDefault) ((eventually_gt_atTop 0).mono hx)
  have hlow_sup : ∀ᵐ x ∂μ, (-(K : ℝ) : EReal) ≤ fLimsup f x := hlow_inf.mono fun _ hx ↦
    hx.trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
  have htop_sup : ∀ᵐ x ∂μ, fLimsup f x ≤ (C x : EReal) := ae_fLimsup_le_condExp hT hf hφ₁
  refine ⟨?_, integrable_of_bddBetween (aemeasurable_fLiminf hf) hlow_inf (htop_sup.mono fun _ hx ↦
      (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hx),
    integrable_of_bddBetween (aemeasurable_fLimsup hf) hlow_sup htop_sup⟩
  filter_upwards [hlow_inf, htop_sup] with x hl ht
  have hle : fLiminf f x ≤ fLimsup f x :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hbot1 : fLiminf f x ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
  have htop1 : fLiminf f x ≠ ⊤ := (lt_of_le_of_lt (hle.trans ht) (EReal.coe_lt_top _)).ne
  rw [← EReal.coe_neg] at hl
  exact ⟨(EReal.toReal_le_toReal hl (EReal.coe_ne_bot _) htop1).trans_eq' (EReal.toReal_coe _),
    htop1, hbot1, EReal.toReal_le_toReal hle hbot1 (lt_of_le_of_lt ht (EReal.coe_lt_top _)).ne⟩

private lemma ae_orbit_setup [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) {ψ : Ω → ℝ}
    (hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal) :
    (∀ᵐ x ∂μ, ∀ j : ℕ, ψ (T^[j] x) = ψ x) ∧
    (∀ᵐ x ∂μ, ∀ k m n : ℕ, 0 < m → 0 < n →
      f (m + n) (T^[k] x) ≤ f m (T^[k] x) + f n (T^[k + m] x)) ∧
    (∀ᵐ x ∂μ, ∀ k r : ℕ, 0 < r →
      f r (T^[k] x) ≤ ∑ s ∈ Finset.Ico k (k + r), max (f 1 (T^[s] x)) 0) := by
  have hinv_inf := ae_eq_comp_of_ae_le_comp hT (aemeasurable_fLiminf hf)
    ((ae_fLiminf_and_fLimsup_le_comp hf).mono fun _ hx ↦ hx.1)
  have hψ_orb : ∀ᵐ x ∂μ, ∀ j : ℕ, ψ (T^[j] x) = ψ x := ae_all_iff.mpr fun j ↦ by
    have hiter : ∀ᵐ x ∂μ, fLiminf f (T^[j] x) = fLiminf f x := by
      induction j with
      | zero => simp
      | succ j ih =>
        filter_upwards [hT.quasiMeasurePreserving.ae ih, hinv_inf] with x h1 h2
        rw [Function.iterate_succ_apply, h1]; exact h2
    filter_upwards [(hT.iterate j).quasiMeasurePreserving.ae hψae, hψae, hiter] with x h1 h2 h3
    rw [h1, h2, h3]
  have hsub_orb : ∀ᵐ x ∂μ, ∀ k m n : ℕ, 0 < m → 0 < n →
      f (m + n) (T^[k] x) ≤ f m (T^[k] x) + f n (T^[k + m] x) :=
    (ae_all_iff.mpr fun k ↦ ae_all_pos fun m hm ↦ ae_all_pos fun n hn ↦
      ((hT.iterate k).quasiMeasurePreserving.ae (hf.ae_le m n hm hn)).mono fun x hx ↦ by
        simpa [Nat.add_comm k m, iterate_add_apply] using hx).mono
      fun _ hx k m n hm hn ↦ hx k m hm n hn
  refine ⟨hψ_orb, hsub_orb, ae_all_iff.mpr fun k ↦ ae_all_pos (μ := μ) fun r hr ↦
    ((hT.iterate k).quasiMeasurePreserving.ae
      (hf.ae_le_birkhoffSum hT.quasiMeasurePreserving hr)).mono fun x hx ↦ hx.trans ?_⟩
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, birkhoffSum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← iterate_add_apply, Nat.add_comm i k]; exact le_max_left _ 0

private lemma ae_greedy_f_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x)
    {ψ : Ω → ℝ} (hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal)
    {ε : ℝ} (hε : 0 < ε) (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∀ᵐ x ∂μ, f M x ≤ (M : ℝ) * (ψ x + ε) + N * K + birkhoffSum T (truncError hf ψ ε N) M x +
      ∑ s ∈ Finset.Ico (M - N) M, max (f 1 (T^[s] x)) 0 := by
  have hg_eq : ∀ᵐ x ∂μ, ∀ j n : ℕ, 0 < n → f n (T^[j] x) = mkF hf n (T^[j] x) :=
    ae_all_iff.mpr fun j ↦ (hT.iterate j).quasiMeasurePreserving.ae (ae_eq_mkF hf)
  obtain ⟨hψ_orb, hsub_orb, hbir_orb⟩ := ae_orbit_setup hT hf hψae
  obtain ⟨hbdd_ae, _, _⟩ := ae_fLiminf_toReal_inv_and_bdd hT hf hint hK
  filter_upwards [hg_eq, hψ_orb, hsub_orb, hbir_orb, hbdd_ae, hψae]
    with x hgx hψx hsubx hbirx hbx hψx0
  open Classical in
  let P (k : ℕ) : Prop := ∃ n ∈ Finset.Icc 1 N, mkF hf n (T^[k] x) ≤ n * (ψ (T^[k] x) + ε)
  let t : ℕ → ℕ := fun k ↦ if hex : P k then Nat.find hex else 1
  have hh0 : ∀ s, 0 ≤ truncError hf ψ ε N (T^[s] x) :=
    fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) _
  have hstep : ∀ k, f (t k) (T^[k] x) ≤ (t k : ℝ) * (ψ x + ε) + truncError hf ψ ε N (T^[k] x) :=
    fun k ↦ by
      dsimp only [t]; split_ifs with hex
      · have h1 := hgx k _ (Finset.mem_Icc.mp (Nat.find_spec hex).1).1
        have hspec := (Nat.find_spec hex).2
        have h2 : (Nat.find hex : ℝ) * (ψ (T^[k] x) + ε) = (Nat.find hex : ℝ) * (ψ x + ε) := by
          congr 1; rw [hψx k]
        linarith [hh0 k]
      · have hmem : T^[k] x ∈ (truncBadSet hf ψ ε N)ᶜ := hex
        simp only [truncError, Set.indicator_of_mem hmem, hψx k, Nat.cast_one, one_mul]
        linarith [le_max_left (f 1 (T^[k] x) - (ψ x + ε)) 0]
  have hgp := greedy_partition_bound (F := fun k m ↦ f m (T^[k] x))
    (b := fun s ↦ max (f 1 (T^[s] x)) 0) (h := fun s ↦ truncError hf ψ ε N (T^[s] x))
    (c := ψ x + ε) (K := K) (N := N) (M := M) hsubx (fun k r hr _ ↦ hbirx k r hr)
    (fun _ ↦ le_max_right _ _) hh0
    (fun k ↦ by
      dsimp only [t]; split_ifs with hex
      exacts [(Finset.mem_Icc.mp (Nat.find_spec hex).1).1, le_rfl])
    (fun k ↦ by
      dsimp only [t]; split_ifs with hex
      exacts [(Finset.mem_Icc.mp (Nat.find_spec hex).1).2, hN])
    hstep (Nat.cast_nonneg K) (by linarith [hψx0, hbx.1]) 0 (by omega)
  simpa only [Nat.sub_zero, birkhoffSum, Nat.Ico_zero_eq_range, Function.iterate_zero, id_eq]
    using hgp

private lemma integral_f_le_of_bddBelow [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x)
    {ψ : Ω → ℝ} (hψm : Measurable ψ) (hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal)
    (hψ_int : Integrable ψ μ) {ε : ℝ} (hε : 0 < ε) (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∫ x, f M x ∂μ ≤ (M : ℝ) * (∫ x, ψ x ∂μ + ε * μ.real univ) + N * K * μ.real univ +
      M * ∫ x, truncError hf ψ ε N x ∂μ + N * ∫ x, max (f 1 x) 0 ∂μ := by
  have hh_int : Integrable (truncError hf ψ ε N) μ :=
    (((hint 1 one_pos).sub (hψ_int.add (integrable_const ε))).sup (integrable_const 0)).indicator
      (measurableSet_truncBadSet hf hψm ε N).compl
  have hφ₁_int : Integrable (fun x ↦ max (f 1 x) 0) μ := (hint 1 one_pos).sup (integrable_const 0)
  have htail_int : Integrable (fun x ↦ ∑ s ∈ Finset.Ico (M - N) M, max (f 1 (T^[s] x)) 0) μ :=
    integrable_finsetSum _ fun s _ ↦ (hT.iterate s).integrable_comp_of_integrable hφ₁_int
  have hMψ : Integrable (fun x ↦ (M : ℝ) * (ψ x + ε)) μ :=
    (hψ_int.add (integrable_const ε)).const_mul _
  have hlin1 : Integrable (fun x ↦ (M : ℝ) * (ψ x + ε) + N * K) μ := hMψ.add (integrable_const _)
  have hlin12 : Integrable (fun x ↦ (M : ℝ) * (ψ x + ε) + N * K +
      birkhoffSum T (truncError hf ψ ε N) M x) μ := hlin1.add (integrable_birkhoffSum hT hh_int)
  have hint_le := integral_mono_ae (hint M (by omega)) (hlin12.add htail_int)
    (ae_greedy_f_le hT hf hint hK hψae hε N M hN hNM)
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hlin12 htail_int, integral_add hlin1 (integrable_birkhoffSum hT hh_int),
    integral_add hMψ (integrable_const _), integral_const_mul,
    integral_add (g := fun _ ↦ ε) hψ_int (integrable_const ε), integral_const, integral_const,
    smul_eq_mul, smul_eq_mul, hT.integral_birkhoffSum hh_int M, nsmul_eq_mul,
    integral_finsetSum (f := fun s x ↦ max (f 1 (T^[s] x)) 0) _
      fun s _ ↦ (hT.iterate s).integrable_comp_of_integrable hφ₁_int] at hint_le
  rw [show ∑ s ∈ Finset.Ico (M - N) M, ∫ x, max (f 1 (T^[s] x)) 0 ∂μ =
      (N : ℝ) * ∫ x, max (f 1 x) 0 ∂μ by
    have hterm : ∀ s, ∫ x, max (f 1 (T^[s] x)) 0 ∂μ = ∫ x, max (f 1 x) 0 ∂μ := fun s ↦ by
      rw [← (integral_map (f := fun x ↦ max (f 1 x) 0) (hT.iterate s).aemeasurable
        ((hT.iterate s).map_eq.symm ▸ hφ₁_int.aestronglyMeasurable)), (hT.iterate s).map_eq]
    simp [hterm, Finset.sum_const, Nat.card_Ico, show M - (M - N) = N by omega]] at hint_le
  linarith

private lemma tendsto_integral_truncError [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x)
    {ψ : Ω → ℝ} (hψm : Measurable ψ) (hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal)
    (hψ_int : Integrable ψ μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ ∫ x, truncError hf ψ ε N x ∂μ) atTop (𝓝 0) := by
  obtain ⟨hbdd_ae, _, _⟩ := ae_fLiminf_toReal_inv_and_bdd hT hf hint hK
  have hlim0 : ∀ᵐ x ∂μ, Tendsto (fun N ↦ truncError hf ψ ε N x) atTop (𝓝 0) := by
    filter_upwards [hbdd_ae, hψae, ae_eq_mkF hf] with x hx hψx hgx
    have hlt : fLiminf f x < ((ψ x + ε : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hx.2.1 hx.2.2.1, EReal.coe_lt_coe_iff, ← hψx]; linarith
    obtain ⟨n, hgn, hn⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).and_eventually
      (eventually_gt_atTop 0)).exists
    have hgn' : mkF hf n x ≤ n * (ψ x + ε) := by
      rw [← hgx n hn]
      exact (div_le_iff₀' (Nat.cast_pos.mpr hn)).mp (EReal.coe_lt_coe_iff.mp hgn).le
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun N hN ↦ ?_)
    have hxE : x ∈ truncBadSet hf ψ ε N := ⟨n, Finset.mem_Icc.mpr ⟨hn, hN⟩, hgn'⟩
    simp [truncError, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxE)]
  have hbound : ∀ N, ∀ᵐ x ∂μ, ‖truncError hf ψ ε N x‖ ≤ max (f 1 x) 0 + K := fun N ↦ by
    filter_upwards [hbdd_ae, hψae] with x hx hψx
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) _)]
    exact (Set.indicator_le_self' (fun _ _ ↦ le_max_right _ _) _).trans <|
      max_le (by linarith [le_max_left (f 1 x) 0, hx.1, hψx])
        (by linarith [le_max_right (f 1 x) 0, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  have hm_h : ∀ N, AEStronglyMeasurable (truncError hf ψ ε N) μ := fun N ↦
    (((hint 1 one_pos).sub (hψ_int.add (integrable_const ε))).sup (integrable_const 0)).indicator
      (measurableSet_truncBadSet hf hψm ε N).compl |>.1
  simpa using tendsto_integral_of_dominated_convergence _ hm_h
    (((hint 1 one_pos).sup (integrable_const 0)).add (integrable_const _)) hbound hlim0

private lemma subadditiveRate_coe_of_bddBelow [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
  EReal.coe_toReal
    ((iInf₂_le (f := fun n _ ↦ (((∫ x, f n x ∂μ) / n : ℝ) : EReal)) 1 one_pos).trans_lt
      (EReal.coe_lt_top _)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe (-(K : ℝ) * μ.real univ)) <| le_iInf₂ fun n hn ↦ by
      rw [EReal.coe_le_coe_iff, le_div_iff₀ (Nat.cast_pos.mpr hn)]
      have h1 := integral_mono_ae (integrable_const _) (hint n hn) (hK n hn)
      rw [integral_const, smul_eq_mul] at h1; linarith).ne'

private lemma integral_fLiminf_ge_rate [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    subadditiveRate μ f ≤ ((∫ x, (fLiminf f x).toReal ∂μ : ℝ) : EReal) := by
  obtain ⟨_, hint_inf, _⟩ := ae_fLiminf_toReal_inv_and_bdd hT hf hint hK
  have hrate_coe := subadditiveRate_coe_of_bddBelow hint hK
  rw [← hrate_coe, EReal.coe_le_coe_iff]
  let ψ := hint_inf.aestronglyMeasurable.mk (fun x ↦ (fLiminf f x).toReal)
  have hψm : Measurable ψ := hint_inf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal := hint_inf.aestronglyMeasurable.ae_eq_mk.symm
  rw [← integral_congr_ae hψae]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (μ.real univ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hstep : ∀ N : ℕ, 0 < N → (subadditiveRate μ f).toReal ≤
      ∫ x, ψ x ∂μ + ε * μ.real univ + ∫ x, truncError hf ψ ε N x ∂μ := fun N hN ↦ by
    have hrhs_t : Tendsto (fun M : ℕ ↦ (∫ x, ψ x ∂μ + ε * μ.real univ) +
        ((N : ℝ) * K * μ.real univ + (N : ℝ) * ∫ x, max (f 1 x) 0 ∂μ) / M +
        ∫ x, truncError hf ψ ε N x ∂μ) atTop
        (𝓝 ((∫ x, ψ x ∂μ + ε * μ.real univ) + 0 + ∫ x, truncError hf ψ ε N x ∂μ)) :=
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto
      (EReal.tendsto_coe.mp (hrate_coe ▸ hf.tendsto_integral_div hT hint))
      (by simpa only [add_zero] using hrhs_t) ((eventually_ge_atTop N).mono fun M hNM ↦ ?_)
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hle := integral_f_le_of_bddBelow hT hf hint hK hψm hψae (hint_inf.congr hψae.symm)
      hε N M hN hNM
    rw [div_le_iff₀ hM0]
    nlinarith [mul_div_cancel₀
      ((N : ℝ) * K * μ.real univ + (N : ℝ) * ∫ x, max (f 1 x) 0 ∂μ) hM0.ne']
  have hadd := (tendsto_const_nhds (x := ∫ x, ψ x ∂μ + ε * μ.real univ)).add
    (tendsto_integral_truncError hT hf hint hK hψm hψae (hint_inf.congr hψae.symm) hε)
  have hlim_N :=
    ge_of_tendsto (by simpa only [add_zero] using hadd) ((eventually_gt_atTop 0).mono hstep)
  have hε_bound : ε * μ.real univ ≤ δ := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [le_of_lt hδ]
  linarith

private lemma ae_liminf_eq_limsup_of_bddBelow [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    fLiminf f =ᵐ[μ] fLimsup f := by
  obtain ⟨hbdd_ae, hint_inf, hint_sup⟩ := ae_fLiminf_toReal_inv_and_bdd hT hf hint hK
  have hbot_sup : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊥ := hbdd_ae.mono fun x hx ↦
    (lt_of_lt_of_le (EReal.bot_lt_coe _) ((EReal.coe_le_coe_iff.mpr hx.1).trans
      ((EReal.coe_toReal hx.2.1 hx.2.2.1).le.trans
        (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))))).ne'
  have htop_sup : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊤ :=
    (ae_fLimsup_le_condExp hT hf ((hint 1 one_pos).sup (integrable_const 0))).mono fun _ hx ↦
      (lt_of_le_of_lt hx (EReal.coe_lt_top _)).ne
  have hle_int : ∫ x, (fLimsup f x).toReal - (fLiminf f x).toReal ∂μ ≤ 0 := by
    have hsup_le : ((∫ x, (fLimsup f x).toReal ∂μ : ℝ) : EReal) ≤ subadditiveRate μ f :=
      le_iInf₂ fun m hm ↦ EReal.coe_le_coe_iff.mpr
        (integral_fLimsup_le_div hT hf hint hint_sup hbot_sup hm)
    have h1 := EReal.coe_le_coe_iff.mp (hsup_le.trans (integral_fLiminf_ge_rate hT hf hint hK))
    rw [integral_sub hint_sup hint_inf]; linarith
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (fLimsup f x).toReal - (fLiminf f x).toReal :=
    hbdd_ae.mono fun _ hx ↦ by linarith [hx.2.2.2]
  filter_upwards [hbdd_ae, hbot_sup, htop_sup,
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_sup.sub hint_inf)).mp
      (le_antisymm hle_int (integral_nonneg_of_ae hnonneg))] with x hx hb ht hz
  rw [← EReal.coe_toReal hx.2.1 hx.2.2.1, ← EReal.coe_toReal ht hb]
  exact congrArg Real.toEReal (by simp only [Pi.zero_apply] at hz; linarith)

private lemma ereal_liminf_max_const {u : ℕ → EReal} {c : EReal} :
    liminf (fun n ↦ max (u n) c) atTop = max (liminf u atTop) c := by
  refine le_antisymm ?_ ?_
  · rw [liminf_le_iff]; intro b hb; obtain ⟨h1, h2⟩ := max_lt_iff.mp hb
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) h1).mono fun _ hn ↦ max_lt hn h2
  · exact max_le (liminf_le_liminf (Eventually.of_forall fun _ ↦ le_max_left _ _)
        (by isBoundedDefault) (by isBoundedDefault))
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ le_max_right _ _))

private lemma ereal_max_mul_div {a c : ℝ} {n : ℕ} (hn : 0 < n) :
    ((max a (c * n) / n : ℝ) : EReal) = max ((a / n : ℝ) : EReal) (c : EReal) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← EReal.coe_strictMono.monotone.map_max, EReal.coe_eq_coe_iff]
  rcases le_total a (c * n) with h | h
  · rw [max_eq_right h, mul_div_cancel_right₀ _ hn0.ne', max_eq_right ((div_le_iff₀ hn0).mpr h)]
  · rw [max_eq_left h, max_eq_left ((le_div_iff₀ hn0).mpr h)]

private lemma ae_fLiminf_eq_fLimsup [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    fLiminf f =ᵐ[μ] fLimsup f := by
  have htrunc : ∀ K : ℕ, fLiminf (fun n x ↦ max (f n x) (-(K : ℝ) * n)) =ᵐ[μ]
      fLimsup (fun n x ↦ max (f n x) (-(K : ℝ) * n)) := fun K ↦ by
    have hK_int : ∀ n, 0 < n → Integrable (fun x ↦ max (f n x) (-(K : ℝ) * n)) μ := fun n hn ↦ by
      refine Integrable.mono' ((integrable_birkhoffSum (n := n) hT hf1).add
        (integrable_const ((K : ℝ) * n)))
        ((hf.max_const_mul (-(K : ℝ))).aestronglyMeasurable n hn) ?_
      filter_upwards [hf.ae_le_birkhoffSum hT.quasiMeasurePreserving hn] with x hx
      have h1 : f n x ≤ ∑ i ∈ Finset.range n, max (f 1 (T^[i] x)) 0 :=
        hx.trans (Finset.sum_le_sum fun _ _ ↦ le_max_left (f 1 _) 0)
      have h0 : 0 ≤ ∑ i ∈ Finset.range n, max (f 1 (T^[i] x)) 0 :=
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      have hKn : 0 ≤ (K : ℝ) * n := mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg n)
      rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply, birkhoffSum]
      exact ⟨by linarith [le_max_right (f n x) (-(K : ℝ) * n)],
        (max_le h1 (by linarith)).trans (by linarith)⟩
    exact ae_liminf_eq_limsup_of_bddBelow hT (hf.max_const_mul (-(K : ℝ))) hK_int
      (fun _ _ ↦ ae_of_all _ fun _ ↦ le_max_right _ _)
  have hall : ∀ᵐ x ∂μ, ∀ K : ℕ,
      max (fLiminf f x) (-(K : ℝ) : EReal) = max (fLimsup f x) (-(K : ℝ) : EReal) :=
    ae_all_iff.mpr fun K ↦ (htrunc K).mono fun x hx ↦ by
      have hcon := (eventually_gt_atTop 0).mono fun n hn ↦
        ereal_max_mul_div (a := f n x) (c := -(K : ℝ)) hn
      rwa [fLiminf, fLimsup, liminf_congr hcon, limsup_congr hcon, ereal_liminf_max_const,
        limsup_max, limsup_const] at hx
  filter_upwards [hall] with x hx
  refine le_antisymm (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)) ?_
  by_contra! hlt
  obtain ⟨q, _, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
  obtain ⟨K, hK⟩ := exists_nat_gt (-q : ℝ)
  have hK' : (-(K : ℝ) : EReal) < fLimsup f x := (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hq2
  have hxK := hx K; rw [max_eq_left hK'.le] at hxK; exact (max_lt hlt hK').ne hxK

/-- **Kingman's subadditive ergodic theorem**, almost everywhere form. If the positive part of
`f 1` is integrable, `f n / n` converges almost everywhere in `EReal` to a `T`-invariant limit
`g` with values in `[-∞, ∞)` whose positive part is integrable. -/
theorem IsSubadditiveProcess.ae_tendsto [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    ∃ g : Ω → EReal, AEMeasurable g μ ∧ g ∘ T =ᵐ[μ] g ∧ (∀ᵐ x ∂μ, g x ≠ ⊤) ∧
      Integrable (fun x ↦ (max (g x) 0).toReal) μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (g x)) := by
  have heq := ae_fLiminf_eq_fLimsup hT hf hf1
  have hinv := ae_eq_comp_of_ae_le_comp hT (aemeasurable_fLiminf hf)
    ((ae_fLiminf_and_fLimsup_le_comp hf).mono fun _ hx ↦ hx.1)
  have htop : ∀ᵐ x ∂μ, fLiminf f x ≠ ⊤ := (heq.and (ae_fLimsup_le_condExp hT hf hf1)).mono
    fun _ ⟨h1, h2⟩ ↦ (lt_of_le_of_lt (h1 ▸ h2) (EReal.coe_lt_top _)).ne
  have hpos_int : Integrable (fun x ↦ (max (fLiminf f x) 0).toReal) μ := by
    refine Integrable.mono' (integrable_condExp (m := MeasurableSpace.invariants T)
        (f := fun y ↦ max (f 1 y) 0)).abs
      (((aemeasurable_fLiminf hf).sup aemeasurable_const).ereal_toReal.aestronglyMeasurable) ?_
    filter_upwards [heq, ae_fLimsup_le_condExp hT hf hf1] with x h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (EReal.toReal_nonneg (le_max_right _ _))]
    exact (EReal.toReal_le_toReal
      (max_le (h1 ▸ h2.trans (EReal.coe_le_coe_iff.mpr (le_abs_self _)))
        (EReal.coe_le_coe_iff.mpr (abs_nonneg _)))
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_max_right _ _)).ne' (EReal.coe_ne_top _)).trans_eq
      (EReal.toReal_coe _)
  exact ⟨fLiminf f, aemeasurable_fLiminf hf, hinv, htop, hpos_int,
    heq.mono fun _ hx ↦ tendsto_of_le_liminf_of_limsup_le le_rfl hx.ge⟩

/-! ### `L¹` convergence and the ergodic case -/

private lemma tendsto_integral_abs_sub_of_nonneg {u : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hu_nonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x) (hv_nonneg : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hu_int : ∀ n, Integrable (u n) μ) (hv_int : Integrable v μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hint : Tendsto (fun n ↦ ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, |u n x - v x| ∂μ) atTop (𝓝 0) := by
  have hmin : Tendsto (fun n ↦ ∫ x, min (u n x) (v x) ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (hu_int n).1.inf hv_int.1) hv_int (fun n ↦ by
        filter_upwards [hu_nonneg n, hv_nonneg] with x hux hvx
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hux hvx)]; exact min_le_right _ _)
      (hae.mono fun x hx ↦ by simpa using hx.min (tendsto_const_nhds (x := v x)))
  have heq : ∀ n, ∫ x, |u n x - v x| ∂μ =
      ∫ x, u n x ∂μ + ∫ x, v x ∂μ - 2 * ∫ x, min (u n x) (v x) ∂μ := fun n ↦ by
    have hae_eq : ∀ᵐ x ∂μ, |u n x - v x| = u n x + v x - 2 * min (u n x) (v x) := by
      filter_upwards [hu_nonneg n, hv_nonneg] with x _ _
      rcases le_total (u n x) (v x) with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h] <;> ring
    rw [integral_congr_ae hae_eq,
      integral_sub (f := fun x ↦ u n x + v x) (g := fun x ↦ 2 * min (u n x) (v x))
        ((hu_int n).add hv_int) (((hu_int n).inf hv_int).const_mul 2),
      integral_add (hu_int n) hv_int, integral_const_mul]
  simpa [heq, show ∫ x, v x ∂μ + ∫ x, v x ∂μ - 2 * ∫ x, v x ∂μ = 0 by ring] using
    (hint.add (tendsto_const_nhds (x := ∫ x, v x ∂μ))).sub (hmin.const_mul 2)

private lemma ae_fatou_ofReal_diff_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) :
    let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
    let u : ℕ → Ω → ℝ := fun n x ↦ birkhoffAverage ℝ T φ₁ n x - f n x / n
    (∀ n, 0 < n → ∀ᵐ x ∂μ, 0 ≤ u n x) ∧
    (∀ᵐ x ∂μ, liminf (fun n ↦ ENNReal.ofReal (u n x)) atTop < ⊤) ∧
    ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (u n x)) atTop ∂μ ≤
      ENNReal.ofReal (∫ x, φ₁ x ∂μ - (subadditiveRate μ f).toReal) := by
  intro φ₁ u
  have hφ₁ : Integrable φ₁ μ := (hint 1 one_pos).sup (integrable_const 0)
  have hγ_coe : ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
    EReal.coe_toReal ((iInf₂_le 1 one_pos).trans_lt (EReal.coe_lt_top _)).ne hγ.ne'
  have hu_nonneg : ∀ n, 0 < n → ∀ᵐ x ∂μ, 0 ≤ u n x := fun n hn ↦
    (hf.ae_le_birkhoffSum hT.quasiMeasurePreserving hn).mono fun x hx ↦ by
      have hb : birkhoffSum T (f 1) n x ≤ birkhoffSum T φ₁ n x :=
        Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
      have hdiv : f n x / n ≤ birkhoffAverage ℝ T φ₁ n x := by
        simpa [birkhoffAverage, div_eq_inv_mul] using
          div_le_div_of_nonneg_right (hx.trans hb) (Nat.cast_nonneg n)
      dsimp [u]; linarith
  have hu_int : ∀ n, 0 < n → Integrable (u n) μ := fun n hn ↦
    (integrable_birkhoffAverage hT hφ₁).sub ((hint n hn).div_const _)
  have hu_lin : ∀ n, 0 < n → ∫⁻ x, ENNReal.ofReal (u n x) ∂μ ≤
      ENNReal.ofReal (∫ x, φ₁ x ∂μ - (subadditiveRate μ f).toReal) := fun n hn ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hu_int n hn) (hu_nonneg n hn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub (integrable_birkhoffAverage hT hφ₁) ((hint n hn).div_const _),
      hT.integral_birkhoffAverage hφ₁ hn.ne', integral_div]
    have hle : (subadditiveRate μ f).toReal ≤ (∫ x, f n x ∂μ) / n := by
      rw [← EReal.coe_le_coe_iff, hγ_coe]; exact iInf₂_le n hn
    linarith
  have hu_meas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (u n x)) μ := fun n ↦
    ((aestronglyMeasurable_birkhoffAverage hT.quasiMeasurePreserving hφ₁.1).sub
      (Nat.eq_zero_or_pos n |>.elim (fun h0 ↦ by
          subst h0; simpa only [Nat.cast_zero, div_zero] using aestronglyMeasurable_const)
        fun hn ↦ ((hint n hn).div_const _).1)).aemeasurable.ennreal_ofReal
  have hfatou : ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (u n x)) atTop ∂μ ≤
      ENNReal.ofReal (∫ x, φ₁ x ∂μ - (subadditiveRate μ f).toReal) :=
    (lintegral_liminf_le' hu_meas).trans
      (liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun _ hb ↦
        let ⟨n, hn1, hn2⟩ := (hb.and (eventually_gt_atTop 0)).exists
        hn1.trans (hu_lin n hn2))
  exact ⟨hu_nonneg, ae_lt_top' (AEMeasurable.liminf hu_meas)
    (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne, hfatou⟩

private lemma ae_ne_bot_of_fatou [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) {gE : Ω → EReal}
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x))) :
    ∀ᵐ x ∂μ, gE x ≠ ⊥ := by
  let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
  have hφ₁ : Integrable φ₁ μ := (hint 1 one_pos).sup (integrable_const 0)
  obtain ⟨_, hfin, _⟩ := ae_fatou_ofReal_diff_le hT hf hint hγ
  filter_upwards [hfin, hg_lim, hT.ae_tendsto_birkhoffAverage_condExp hφ₁] with x hfx hgx hCx hbot
  rw [hbot, EReal.tendsto_coe_nhds_bot_iff] at hgx
  let C := μ[φ₁ | MeasurableSpace.invariants T] x
  have hu_top : Tendsto (fun n ↦ birkhoffAverage ℝ T φ₁ n x - f n x / n) atTop atTop :=
    tendsto_atTop.mpr fun B ↦
      ((hCx.eventually (lt_mem_nhds (sub_one_lt C))).and
        (hgx.eventually_lt_atBot (C - 1 - B))).mono fun _ h ↦ by linarith [h.1, h.2]
  obtain ⟨M, hM⟩ := exists_nat_gt
    (liminf (fun n ↦ ENNReal.ofReal (birkhoffAverage ℝ T φ₁ n x - f n x / n)) atTop).toReal
  have hlt :
      liminf (fun n ↦ ENNReal.ofReal (birkhoffAverage ℝ T φ₁ n x - f n x / n)) atTop < M :=
    (ENNReal.ofReal_toReal hfx.ne).symm ▸ ENNReal.ofReal_natCast M ▸
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hM)).mpr hM
  exact hlt.not_ge (le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ ((hu_top.eventually_ge_atTop (M : ℝ)).mono
    fun _ hn ↦ by simpa using ENNReal.ofReal_le_ofReal hn))

private lemma ae_ne_bot_and_le_integral_of_finite [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) {gE : Ω → EReal} (hg_meas : AEMeasurable gE μ)
    (hg_top : ∀ᵐ x ∂μ, gE x ≠ ⊤)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x))) :
    (∀ᵐ x ∂μ, gE x ≠ ⊥) ∧ Integrable (fun x ↦ (gE x).toReal) μ ∧
      subadditiveRate μ f ≤ ((∫ x, (gE x).toReal ∂μ : ℝ) : EReal) := by
  let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
  have hφ₁ : Integrable φ₁ μ := (hint 1 one_pos).sup (integrable_const 0)
  let C : Ω → ℝ := μ[φ₁ | MeasurableSpace.invariants T]
  have hγ_coe : ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
    EReal.coe_toReal ((iInf₂_le 1 one_pos).trans_lt (EReal.coe_lt_top _)).ne hγ.ne'
  obtain ⟨hu_nonneg, _, hfatou⟩ := ae_fatou_ofReal_diff_le hT hf hint hγ
  have hg_bot := ae_ne_bot_of_fatou hT hf hint hγ hg_lim
  have hg_real_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (gE x).toReal) := by
    filter_upwards [hg_lim, hg_top, hg_bot] with x hgx ht hb
    exact EReal.tendsto_coe.mp (EReal.coe_toReal ht hb ▸ hgx)
  have hdiff_nonneg : ∀ᵐ x ∂μ, 0 ≤ C x - (gE x).toReal := by
    filter_upwards [ae_all_pos hu_nonneg, hg_real_lim, hT.ae_tendsto_birkhoffAverage_condExp hφ₁]
      with x hux hgx hCx
    exact ge_of_tendsto (hCx.sub hgx) ((eventually_gt_atTop 0).mono fun n hn ↦ hux n hn)
  have hlin_diff : ∫⁻ x, ENNReal.ofReal (C x - (gE x).toReal) ∂μ ≤
      ENNReal.ofReal (∫ x, φ₁ x ∂μ - (subadditiveRate μ f).toReal) :=
    (lintegral_mono_ae (by
      filter_upwards [hg_real_lim, hT.ae_tendsto_birkhoffAverage_condExp hφ₁] with x hgx hCx
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hCx.sub hgx)).liminf_eq.ge)).trans
      hfatou
  have hdiff_int : Integrable (fun x ↦ C x - (gE x).toReal) μ :=
    ⟨integrable_condExp.1.sub hg_meas.ereal_toReal.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hdiff_nonneg).mpr
        (lt_of_le_of_lt hlin_diff ENNReal.ofReal_lt_top)⟩
  have hg_int : Integrable (fun x ↦ (gE x).toReal) μ :=
    (integrable_condExp.sub hdiff_int).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hγ_le_φ : (subadditiveRate μ f).toReal ≤ ∫ x, φ₁ x ∂μ :=
    (EReal.coe_le_coe_iff.mp (hγ_coe.symm ▸ by
      dsimp only [subadditiveRate]
      simpa using iInf₂_le (f := fun n _ ↦ (((∫ x, f n x ∂μ) / n : ℝ) : EReal)) 1 one_pos)).trans
      (integral_mono (hint 1 one_pos) hφ₁ fun _ ↦ le_max_left _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nonneg] at hlin_diff
  have hint_le := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hγ_le_φ)).mp hlin_diff
  rw [integral_sub integrable_condExp hg_int, integral_condExp (MeasurableSpace.invariants_le T)]
    at hint_le
  exact ⟨hg_bot, hg_int, hγ_coe ▸ EReal.coe_le_coe_iff.mpr (by linarith)⟩

private lemma tendsto_L1_diff_aux [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)))
    (hrate_eq : ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f) :
    let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
    Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T φ₁ n x - f n x / n -
      (μ[φ₁ | MeasurableSpace.invariants T] x - g x)| ∂μ) atTop (𝓝 0) := by
  intro φ₁
  have hφ₁ : Integrable φ₁ μ := (hint 1 one_pos).sup (integrable_const 0)
  let u : ℕ → Ω → ℝ := fun n x ↦ birkhoffAverage ℝ T φ₁ n x - f n x / n
  obtain ⟨hu_nonneg, _, _⟩ := ae_fatou_ofReal_diff_le hT hf hint hγ
  refine tendsto_integral_abs_sub_of_nonneg
    (fun n ↦ Nat.eq_zero_or_pos n |>.elim (fun h0 ↦ by simp [h0]) (hu_nonneg n)) ?_
    (fun n ↦ Nat.eq_zero_or_pos n |>.elim (fun h0 ↦ by simp [h0]) fun hn ↦
      (integrable_birkhoffAverage hT hφ₁).sub ((hint n hn).div_const _))
    (integrable_condExp.sub hg_int) ?_ ?_
  · filter_upwards [ae_all_pos hu_nonneg, hg_lim, hT.ae_tendsto_birkhoffAverage_condExp hφ₁]
      with x hux hgx hCx
    exact ge_of_tendsto (hCx.sub hgx) ((eventually_gt_atTop 0).mono fun n hn ↦ hux n hn)
  · filter_upwards [hg_lim, hT.ae_tendsto_birkhoffAverage_condExp hφ₁] with x hgx hCx
    exact hCx.sub hgx
  · have h1 : Tendsto (fun n ↦ ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, φ₁ x ∂μ - ∫ x, g x ∂μ)) :=
      (tendsto_const_nhds.sub (EReal.tendsto_coe.mp
        (hrate_eq ▸ hf.tendsto_integral_div hT hint))).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ by
          dsimp only [u]
          rw [integral_sub (integrable_birkhoffAverage hT hφ₁) ((hint n hn).div_const _),
            hT.integral_birkhoffAverage hφ₁ hn.ne', integral_div])
    rwa [← integral_condExp (MeasurableSpace.invariants_le T) (m := MeasurableSpace.invariants T),
      ← integral_sub integrable_condExp hg_int] at h1

private lemma tendsto_L1_aux [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)))
    (hrate_eq : ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f) :
    Tendsto (fun n ↦ ∫ x, |f n x / n - g x| ∂μ) atTop (𝓝 0) := by
  let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
  have hφ₁ : Integrable φ₁ μ := (hint 1 one_pos).sup (integrable_const 0)
  let C : Ω → ℝ := μ[φ₁ | MeasurableSpace.invariants T]
  let u : ℕ → Ω → ℝ := fun n x ↦ birkhoffAverage ℝ T φ₁ n x - f n x / n
  have htri : ∀ n, ∫ x, |f n x / n - g x| ∂μ ≤
      ∫ x, ‖birkhoffAverage ℝ T φ₁ n x - C x‖ ∂μ + ∫ x, |u n x - (C x - g x)| ∂μ := fun n ↦ by
    have hbn : Integrable (birkhoffAverage ℝ T φ₁ n) μ := integrable_birkhoffAverage hT hφ₁
    have hfn : Integrable (fun x ↦ f n x / n) μ :=
      Nat.eq_zero_or_pos n |>.elim (fun h0 ↦ by simp [h0]) fun hn ↦ (hint n hn).div_const _
    have hiA := (hbn.sub (integrable_condExp (m := MeasurableSpace.invariants T) (f := φ₁))).norm
    have hiB := ((hbn.sub hfn).sub
      ((integrable_condExp (m := MeasurableSpace.invariants T) (f := φ₁)).sub hg_int)).abs
    refine (integral_mono (hfn.sub hg_int).abs (hiA.add hiB) fun x ↦ ?_).trans_eq
      (integral_add hiA hiB)
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
    exact (show f n x / n - g x = (birkhoffAverage ℝ T φ₁ n x - C x) - (u n x - (C x - g x))
      by dsimp [u]; ring) ▸ abs_sub _ _
  have hL1_u := tendsto_L1_diff_aux hT hf hint hγ hg_int hg_lim hrate_eq
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) htri
    (by simpa using (hT.tendsto_integral_norm_birkhoffAverage_sub_condExp hφ₁).add hL1_u)

/-- **Kingman's theorem, `L¹` form.** For an integrable subadditive process with `γ > -∞`, the limit
is real, integrable and invariant, `f n / n` converges to it almost everywhere and in `L¹`, and its
integral is `γ`. -/
theorem IsSubadditiveProcess.tendsto_L1 [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ g ∘ T =ᵐ[μ] g ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x))) ∧
      Tendsto (fun n ↦ ∫ x, |f n x / n - g x| ∂μ) atTop (𝓝 0) ∧
      ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f := by
  obtain ⟨gE, hg_meas, hg_inv, hg_top, _, hg_lim⟩ :=
    hf.ae_tendsto hT ((hint 1 one_pos).sup (integrable_const 0))
  obtain ⟨hg_bot, hg_int, hrate_le⟩ :=
    ae_ne_bot_and_le_integral_of_finite hT hf hint hγ hg_meas hg_top hg_lim
  let g : Ω → ℝ := fun x ↦ (gE x).toReal
  have hg_lim_real : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)) := by
    filter_upwards [hg_lim, hg_top, hg_bot] with x hgx ht hb
    exact EReal.tendsto_coe.mp (EReal.coe_toReal ht hb ▸ hgx)
  have hsup_eq : ∀ᵐ x ∂μ, g x = (fLimsup f x).toReal :=
    hg_lim.mono fun _ hx ↦ by simp [g, show fLimsup f _ = gE _ from hx.limsup_eq]
  have hrate_ge : ((∫ x, g x ∂μ : ℝ) : EReal) ≤ subadditiveRate μ f :=
    le_iInf₂ fun m hm ↦ EReal.coe_le_coe_iff.mpr <| integral_congr_ae hsup_eq ▸
      integral_fLimsup_le_div hT hf hint (hg_int.congr hsup_eq)
        ((hg_lim.and hg_bot).mono fun _ ⟨hx, hb⟩ ↦ by
          rwa [show fLimsup f _ = gE _ from hx.limsup_eq]) hm
  have hrate_eq := le_antisymm hrate_ge hrate_le
  exact ⟨g, hg_int, hg_inv.mono fun _ hx ↦ congrArg EReal.toReal hx, hg_lim_real,
    tendsto_L1_aux hT hf hint hγ hg_int hg_lim_real hrate_eq, hrate_eq⟩

private lemma ergodic_trunc_rate_le [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {gE : Ω → EReal}
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x)))
    {r : ℝ} (hc_ae : gE =ᵐ[μ] const Ω (r : EReal)) {n : ℕ} (hn : 0 < n) (K : ℕ) :
    (r : EReal) ≤ (((∫ x, max (f n x) (-(K : ℝ) * n) ∂μ) / n : ℝ) : EReal) := by
  let fK : ℕ → Ω → ℝ := fun m x ↦ max (f m x) (-(K : ℝ) * m)
  have hK_int : ∀ m, 0 < m → Integrable (fK m) μ := fun m hm ↦ (hint m hm).sup (integrable_const _)
  have hK_lim : ∀ᵐ x ∂μ, Tendsto (fun m ↦ fK m x / m) atTop (𝓝 (max r (-(K : ℝ)))) := by
    filter_upwards [hg_lim, hc_ae] with x hgx hcx
    have h1 := (hgx.max (tendsto_const_nhds (x := (-(K : ℝ) : EReal)))).congr'
      ((eventually_gt_atTop 0).mono fun m hm ↦ (ereal_max_mul_div hm).symm)
    rw [hcx, const_apply, ← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max] at h1
    exact EReal.tendsto_coe.mp h1
  have hγK : ⊥ < subadditiveRate μ fK := lt_of_lt_of_le (EReal.bot_lt_coe (-(K : ℝ))) <|
    le_iInf₂ fun m hm ↦ by
      rw [EReal.coe_le_coe_iff, le_div_iff₀ (Nat.cast_pos.mpr hm)]
      simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const _) (hK_int m hm) (fun _ ↦ le_max_right _ _)
  obtain ⟨gK, _, _, hgK_lim, _, hgK_rate⟩ :=
    (hf.max_const_mul (-(K : ℝ))).tendsto_L1 hT.toMeasurePreserving hK_int hγK
  have hr_le : ((max r (-(K : ℝ)) : ℝ) : EReal) ≤ subadditiveRate μ fK := by
    rw [← hgK_rate, integral_congr_ae ((hgK_lim.and hK_lim).mono fun _ h ↦
      tendsto_nhds_unique h.1 h.2)]; simp [probReal_univ]
  exact (EReal.coe_le_coe_iff.mpr (le_max_left r (-(K : ℝ)))).trans (hr_le.trans (iInf₂_le n hn))

private lemma ergodic_rate_le_of_const_ae [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {gE : Ω → EReal}
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x)))
    {r : ℝ} (hc_ae : gE =ᵐ[μ] const Ω (r : EReal)) (n : ℕ) (hn : 0 < n) :
    (r : EReal) ≤ (((∫ x, f n x ∂μ) / n : ℝ) : EReal) := by
  let fK : ℕ → Ω → ℝ := fun K x ↦ max (f n x) (-(K : ℝ) * n)
  have hdct : Tendsto (fun K : ℕ ↦ (∫ x, fK K x ∂μ) / n) atTop (𝓝 ((∫ x, f n x ∂μ) / n)) :=
    (tendsto_integral_of_dominated_convergence (fun x ↦ |f n x|)
      (fun K ↦ (hf.max_const_mul (-(K : ℝ))).aestronglyMeasurable n hn) (hint n hn).abs
      (fun K ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [le_max_left (f n x) (-(K : ℝ) * n), neg_abs_le (f n x)],
          max_le (le_abs_self _) ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
            (Nat.cast_nonneg K)) (Nat.cast_nonneg n)).trans (abs_nonneg _))⟩)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop (Nat.ceil (-f n x / n) + 1)).mono fun K hK ↦ by
          have h1 := (Nat.le_ceil (-f n x / n)).trans (Nat.cast_le.mpr (by omega : Nat.ceil _ ≤ K))
          rw [div_le_iff₀ (Nat.cast_pos.mpr hn)] at h1
          dsimp only [fK]; rw [max_eq_left (by linarith)]))).div_const _
  exact EReal.coe_le_coe_iff.mpr (ge_of_tendsto hdct (Eventually.of_forall fun K ↦
    EReal.coe_le_coe_iff.mp (ergodic_trunc_rate_le hT hf hint hg_lim hc_ae hn K)))

/-- **Kingman's theorem, ergodic case.** For ergodic `T` on a probability space and an integrable
subadditive process, `f n / n → subadditiveRate μ f` almost everywhere in `EReal`, including the
case `subadditiveRate μ f = ⊥`. -/
theorem IsSubadditiveProcess.ae_tendsto_rate_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hint : ∀ n, 0 < n → Integrable (f n) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop
      (𝓝 (subadditiveRate μ f)) := by
  by_cases hγ : ⊥ < subadditiveRate μ f
  · obtain ⟨g, hg_int, hg_inv, hg_lim, _, hrate⟩ := hf.tendsto_L1 hT.toMeasurePreserving hint hγ
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hg_int.aestronglyMeasurable hg_inv
    have hc_eq : (c : EReal) = subadditiveRate μ f := by
      rw [← hrate, integral_congr_ae hc]; simp [probReal_univ]
    exact (hg_lim.and hc).mono fun _ ⟨hgx, hcx⟩ ↦
      hc_eq ▸ (show _ = c from hcx) ▸ EReal.tendsto_coe.mpr hgx
  · have hrate_bot : subadditiveRate μ f = ⊥ := le_bot_iff.mp (not_lt.mp hγ)
    obtain ⟨gE, hg_meas, hg_inv, hg_top, _, hg_lim⟩ :=
      hf.ae_tendsto hT.toMeasurePreserving ((hint 1 one_pos).sup (integrable_const 0))
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hg_meas.measurable_mk.nullMeasurable
      ((hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp hg_meas.ae_eq_mk.symm).trans
        (hg_inv.trans hg_meas.ae_eq_mk))
    have hc_ae : gE =ᵐ[μ] const Ω c := hg_meas.ae_eq_mk.trans hc
    have hc_bot : c = ⊥ := by
      by_contra hnb
      lift c to ℝ using
        ⟨let ⟨_, hx1, hx2⟩ := (hc_ae.and hg_top).exists; (show gE _ = c from hx1) ▸ hx2, hnb⟩
      exact (EReal.bot_lt_coe c).not_ge (hrate_bot ▸ le_iInf₂ fun n hn ↦
        ergodic_rate_le_of_const_ae hT hf hint hg_lim hc_ae n hn)
    filter_upwards [hg_lim, hc_ae] with x hgx hcx
    rwa [hcx, const_apply, hc_bot, ← hrate_bot] at hgx

end Kingman

end TauCeti
