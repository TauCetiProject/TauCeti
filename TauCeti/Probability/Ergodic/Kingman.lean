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
import Mathlib.Probability.HasLaw
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Topology.Instances.EReal

/-!
# Kingman's subadditive ergodic theorem

This file proves Kingman's subadditive ergodic theorem in its almost-everywhere, `L¹`, and
ergodic forms for subadditive processes (`TauCeti.IsSubadditiveProcess`).

## Main results

* `TauCeti.IsSubadditiveProcess.exists_ae_tendsto`: Kingman's subadditive ergodic theorem (almost
  everywhere convergence in `EReal` when `max (f 1 ·) 0` is integrable).
* `TauCeti.IsSubadditiveProcess.exists_tendsto_integral_abs_sub_and_integral_eq`: `L¹` convergence
  and integral identity when the growth constant is finite.
* `TauCeti.IsSubadditiveProcess.ae_tendsto_subadditiveRate_of_ergodic`: for ergodic `T` on a
  probability space, `f n / n → subadditiveRate μ f` almost everywhere in `EReal`.

## References

* M. Viana, Lectures on Lyapunov Exponents, Cambridge University Press, 2014, Ch. 3.
* O. Kallenberg, Foundations of Modern Probability, 3rd ed., Springer, 2021, Thm. 25.20.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti

section Kingman

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-! ### Liminf, limsup, invariance, and Birkhoff upper bounds -/

private lemma ae_forall_pos_iff {p : ℕ → Ω → Prop} :
    (∀ᵐ x ∂μ, ∀ n, 0 < n → p n x) ↔ ∀ n, 0 < n → ∀ᵐ x ∂μ, p n x := by
  simp only [ae_all_iff, eventually_imp_distrib_left]

private lemma integrable_max_f_one {f : ℕ → Ω → ℝ} (hint : ∀ n, 0 < n → Integrable (f n) μ) :
    Integrable (fun x ↦ max (f 1 x) 0) μ :=
  (hint 1 one_pos).sup (integrable_zero _ _ _)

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
  ae_forall_pos_iff.mpr fun n hn ↦
    (hf.aestronglyMeasurable n hn).ae_eq_mk.mono fun _ hx ↦ by unfold mkF; split_ifs; exact hx

private lemma ae_div_eq_mkF_div {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    ∀ᵐ x ∂μ, (fun n : ℕ ↦ ((f n x / n : ℝ) : EReal)) =ᶠ[atTop]
      fun n : ℕ ↦ ((mkF hf n x / n : ℝ) : EReal) :=
  (ae_eq_mkF hf).mono fun _ hx ↦ (eventually_gt_atTop 0).mono fun n hn ↦ by
    dsimp only; rw [hx n hn]

private lemma aemeasurable_fLiminf {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    AEMeasurable (fLiminf f) μ :=
  AEMeasurable.congr (Measurable.liminf fun n ↦
    measurable_coe_real_ereal.comp ((measurable_mkF hf n).div_const (n : ℝ))).aemeasurable <|
    (ae_div_eq_mkF_div hf).mono fun _ hx ↦ liminf_congr hx.symm

private lemma aemeasurable_fLimsup {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    AEMeasurable (fLimsup f) μ :=
  AEMeasurable.congr (Measurable.limsup fun n ↦
    measurable_coe_real_ereal.comp ((measurable_mkF hf n).div_const (n : ℝ))).aemeasurable <|
    (ae_div_eq_mkF_div hf).mono fun _ hx ↦ limsup_congr hx.symm

private lemma ae_fLiminf_and_fLimsup_le_comp {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    ∀ᵐ x ∂μ, fLiminf f x ≤ fLiminf f (T x) ∧ fLimsup f x ≤ fLimsup f (T x) := by
  filter_upwards [ae_forall_pos_iff.mpr fun n hn ↦ hf.ae_le 1 n one_pos hn] with x hx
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
      have h1n := hx n hn
      rw [Nat.add_comm 1 n] at h1n
      exact h1n.trans_eq (by simp only [iterate_one]; field_simp; ring)
  exact ⟨by rw [fLiminf, ← liminf_nat_add _ 1]; exact (liminf_le_liminf hle (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq (EReal.liminf_mul_add_eq_of_tendsto hb ha),
    by rw [fLimsup, ← limsup_nat_add _ 1]; exact (limsup_le_limsup hle (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq (EReal.limsup_mul_add_eq_of_tendsto hb ha)⟩

private lemma ae_fLimsup_le_condExp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    ∀ᵐ x ∂μ, fLimsup f x ≤
      ((μ[fun y ↦ max (f 1 y) 0 | MeasurableSpace.invariants T] x : ℝ) : EReal) := by
  have hle : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n →
      f n x / n ≤ birkhoffSum T (fun y ↦ max (f 1 y) 0) n x / n :=
    ae_forall_pos_iff.mpr fun n hn ↦
      (hf.ae_le_birkhoffSum_max hn).mono fun x hx ↦
        div_le_div_of_nonneg_right hx (Nat.cast_nonneg n)
  filter_upwards [hle, hT.ae_tendsto_birkhoffAverage_condExp hf1] with x hx hlim
  rw [← (EReal.tendsto_coe.mpr hlim).limsup_eq]
  refine limsup_le_limsup ((eventually_gt_atTop 0).mono fun n hn ↦
    EReal.coe_le_coe_iff.mpr ?_) (by isBoundedDefault) (by isBoundedDefault)
  simpa only [birkhoffAverage, smul_eq_mul, ← inv_mul_eq_div] using hx n hn

/-! ### Upper bound via block Birkhoff averaging -/

private lemma ae_le_birkhoffSum_div_rem {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {m : ℕ} (hm : 0 < m) :
    let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
    ∀ᵐ x ∂μ, ∀ n : ℕ, m ≤ n → f n x ≤
      birkhoffSum T^[m] (f m) (n / m) x + birkhoffSum T φ₁ m (T^[m]^[n / m] x) := by
  intro φ₁
  have hstep : ∀ᵐ x ∂μ, ∀ q : ℕ, 0 < q → ∀ j : ℕ,
      f (q * m + (j + 1)) x ≤ f (q * m + j) x + f 1 (T^[q * m + j] x) :=
    ae_forall_pos_iff.mpr fun q hq ↦ ae_all_iff.mpr fun j ↦
      hf.ae_le (q * m + j) 1 (Nat.add_pos_left (Nat.mul_pos hq hm) j) one_pos
  have hblk : ∀ᵐ x ∂μ, ∀ q : ℕ, 0 < q → f (q * m) x ≤ birkhoffSum T^[m] (f m) q x :=
    ae_forall_pos_iff.mpr fun q hq ↦ hf.ae_le_birkhoffSum_iterate hm hq
  filter_upwards [hstep, hblk] with x hx_step hx_blk n hmn
  have hq : 0 < n / m := Nat.div_pos hmn hm
  have hr : ∀ r ≤ m, f (n / m * m + r) x ≤
      birkhoffSum T^[m] (f m) (n / m) x + birkhoffSum T φ₁ r (T^[m]^[n / m] x) := by
    intro r _
    induction r with
    | zero => simpa using (hx_blk (n / m) hq).trans (le_add_of_nonneg_right le_rfl)
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hx_step (n / m) hq r
      have h3 : f 1 (T^[n / m * m + r] x) ≤ φ₁ (T^[n / m * m + r] x) := le_max_left _ _
      have h4 : birkhoffSum T φ₁ (r + 1) (T^[m]^[n / m] x) =
          birkhoffSum T φ₁ r (T^[m]^[n / m] x) + φ₁ (T^[n / m * m + r] x) := by
        rw [birkhoffSum_add_right_apply, birkhoffSum_one_apply, ← iterate_mul]
        rw [Nat.mul_comm m (n / m), ← iterate_add_apply, Nat.add_comm r]
      linarith
  have hsum : birkhoffSum T φ₁ (n % m) (T^[m]^[n / m] x) ≤
      birkhoffSum T φ₁ m (T^[m]^[n / m] x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mod_lt n hm).le)
      fun _ _ _ ↦ le_max_right _ _
  calc f n x = f (n / m * m + n % m) x := by rw [Nat.div_add_mod' n m]
    _ ≤ birkhoffSum T^[m] (f m) (n / m) x + birkhoffSum T φ₁ (n % m) (T^[m]^[n / m] x) :=
        hr (n % m) (Nat.mod_lt n hm).le
    _ ≤ birkhoffSum T^[m] (f m) (n / m) x + birkhoffSum T φ₁ m (T^[m]^[n / m] x) :=
        add_le_add le_rfl hsum

private lemma ae_fLimsup_ne_top [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    ∀ᵐ x ∂μ, fLimsup f x ≠ ⊤ :=
  (ae_fLimsup_le_condExp hT hf hf1).mono fun _ hx ↦ (lt_of_le_of_lt hx (EReal.coe_lt_top _)).ne

omit [MeasurableSpace Ω] in
private lemma tendsto_block_birkhoffAverage_div {m : ℕ} (hm : 0 < m)
    {T : Ω → Ω} {g Φ : Ω → ℝ} {x : Ω} {l lΦ : ℝ}
    (hg : Tendsto (fun k ↦ birkhoffAverage ℝ T^[m] g k x) atTop (𝓝 l))
    (hΦ : Tendsto (fun k ↦ birkhoffAverage ℝ T^[m] Φ k x) atTop (𝓝 lΦ)) :
    Tendsto (fun n : ℕ ↦
      ((birkhoffSum T^[m] g (n / m) x +
        (birkhoffSum T^[m] Φ (n / m + 1) x - birkhoffSum T^[m] Φ (n / m) x)) / n : ℝ))
      atTop (𝓝 (l / m)) := by
  have hq : Tendsto (fun n : ℕ ↦ n / m) atTop atTop := Nat.tendsto_div_const_atTop hm.ne'
  have hq1 : Tendsto (fun n : ℕ ↦ n / m + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hq
  have hratio : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) :=
    tendsto_natDiv_div_atTop m
  have hratio1 : Tendsto (fun n : ℕ ↦ ((n / m + 1 : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) := by
    have ht := hratio.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at ht
    exact ht.congr' ((eventually_gt_atTop 0).mono fun n _ ↦ by dsimp only; push_cast; rw [add_div])
  have hmain : Tendsto
      (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] g (n / m) x)
      atTop (𝓝 (l / m)) := by
    rw [← one_div_mul_eq_div]
    exact hratio.mul (hg.comp hq)
  have hrem : Tendsto
      (fun n : ℕ ↦ ((n / m + 1 : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] Φ (n / m + 1) x -
        ((n / m : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] Φ (n / m) x)
      atTop (𝓝 0) := by
    rw [← sub_self ((1 / (m : ℝ)) * lΦ)]
    exact (hratio1.mul (hΦ.comp hq1)).sub (hratio.mul (hΦ.comp hq))
  have hsum : Tendsto
      (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] g (n / m) x +
        (((n / m + 1 : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] Φ (n / m + 1) x -
          ((n / m : ℕ) : ℝ) / n * birkhoffAverage ℝ T^[m] Φ (n / m) x))
      atTop (𝓝 (l / m)) := by
    rw [← add_zero (l / m)]
    exact hmain.add hrem
  refine hsum.congr' ((eventually_ge_atTop m).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hm hn).ne'
  have hq0 : ((n / m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hn hm).ne'
  have hq1_0 : ((n / m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simp only [birkhoffAverage, smul_eq_mul]
  field_simp

private lemma ae_fLimsup_le_condExp_iterate [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {m : ℕ} (hm : 0 < m) :
    ∀ᵐ x ∂μ, fLimsup f x ≤
      ((μ[f m | MeasurableSpace.invariants T^[m]] x / m : ℝ) : EReal) := by
  set Φ : Ω → ℝ := birkhoffSum T (fun x ↦ max (f 1 x) 0) m with hΦ_def
  have hΦ : Integrable Φ μ := integrable_birkhoffSum hT (integrable_max_f_one hint)
  filter_upwards [ae_le_birkhoffSum_div_rem hf hm,
    (hT.iterate m).ae_tendsto_birkhoffAverage_condExp (hint m hm),
    (hT.iterate m).ae_tendsto_birkhoffAverage_condExp hΦ] with x hx hbir hbirΦ
  have hrhs := tendsto_block_birkhoffAverage_div hm hbir hbirΦ
  rw [← (EReal.tendsto_coe.mpr hrhs).limsup_eq]
  refine limsup_le_limsup ((eventually_ge_atTop m).mono fun n hn ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm hn)
  have hΦ_diff : Φ (T^[m]^[n / m] x) =
      birkhoffSum T^[m] Φ (n / m + 1) x - birkhoffSum T^[m] Φ (n / m) x := by
    rw [birkhoffSum_add_right_apply, birkhoffSum_one_apply, add_sub_cancel_left]
  rw [EReal.coe_le_coe_iff]
  exact div_le_div_of_nonneg_right ((hx n hn).trans_eq (by rw [← hΦ_def, hΦ_diff])) hn0.le

private lemma integral_fLimsup_le_div [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hg_int : Integrable (fun x ↦ (fLimsup f x).toReal) μ)
    (hg_bot : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊥) {m : ℕ} (hm : 0 < m) :
    ∫ x, (fLimsup f x).toReal ∂μ ≤ (∫ x, f m x ∂μ) / m := by
  have htop : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊤ := ae_fLimsup_ne_top hT hf (integrable_max_f_one hint)
  refine (integral_mono_ae hg_int (integrable_condExp.div_const _) ?_).trans_eq <| by
    rw [integral_div, integral_condExp (MeasurableSpace.invariants_le T^[m])]
  filter_upwards [ae_fLimsup_le_condExp_iterate hT hf hint hm, htop, hg_bot] with x hx _ hb
  simpa using EReal.toReal_le_toReal hx hb (EReal.coe_ne_top _)

/-! ### Lower bound via greedy orbit decomposition -/

private def truncBadSet {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) : Set Ω :=
  {x | ∃ n ∈ Finset.Icc 1 N, mkF hf n x ≤ n * (ψ x + ε)}

private lemma mem_truncBadSet_iff {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    {ψ : Ω → ℝ} {ε : ℝ} {N : ℕ} {x : Ω} :
    x ∈ truncBadSet hf ψ ε N ↔ ∃ n ∈ Finset.Icc 1 N, mkF hf n x ≤ n * (ψ x + ε) :=
  Iff.rfl

private noncomputable def truncError {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) : Ω → ℝ :=
  (truncBadSet hf ψ ε N)ᶜ.indicator (fun y ↦ max (f 1 y - (ψ y + ε)) 0)

private lemma measurableSet_truncBadSet {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    {ψ : Ω → ℝ} (hψm : Measurable ψ) (ε : ℝ) (N : ℕ) :
    MeasurableSet (truncBadSet hf ψ ε N) := by
  have hset : truncBadSet hf ψ ε N = ⋃ n ∈ Finset.Icc 1 N, {x | mkF hf n x ≤ n * (ψ x + ε)} := by
    ext; simp [truncBadSet]
  rw [hset]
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
      have hadd : t k + (M - (k + t k)) = M - k := by omega
      rw [hadd] at hf
      have hsum : h k + ∑ s ∈ Finset.Ico (k + t k) M, h s ≤ ∑ s ∈ Finset.Ico k M, h s := by
        have h1' := Finset.single_le_sum (fun s _ ↦ hh0 s) (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
        linarith [Finset.sum_Ico_consecutive h (le_of_lt hlt) (le_of_lt h1)]
      have hc : (t k : ℝ) * c + ((M - (k + t k) : ℕ) : ℝ) * c = ((M - k : ℕ) : ℝ) * c := by
        rw [← add_mul, ← Nat.cast_add, hadd]
      rw [← d]; linarith [hstep k]
    · have hMk : M - k = t k := by omega
      rw [← d, hMk]
      have := Finset.single_le_sum (fun s _ ↦ hh0 s) (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩)
      have := mul_nonneg (Nat.cast_nonneg N) hK0
      have : 0 ≤ ∑ s ∈ Finset.Ico (M - N) M, b s := Finset.sum_nonneg fun s _ ↦ hb0 s
      linarith [hstep k]
    · have hr : M - k ≤ N := by have := htN k; omega
      have hfr := hb k (M - k) (by omega) hr
      rw [Nat.add_sub_cancel' hk.le] at hfr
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
  have hlo : -(K : ℝ) ≤ (g x).toReal :=
    EReal.coe_le_coe_iff.mp (hl.trans (EReal.le_coe_toReal htop))
  have hhi : (g x).toReal ≤ C x :=
    EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le hbot).trans ht)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  exact ⟨by linarith [abs_nonneg (C x)],
    by linarith [le_abs_self (C x), (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]⟩

private lemma ae_fLiminf_ne_top [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    ∀ᵐ x ∂μ, fLiminf f x ≠ ⊤ :=
  (ae_fLimsup_ne_top hT hf hf1).mono fun _ hx ↦
    (lt_of_le_of_lt (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)) hx.lt_top).ne

private lemma ae_coe_le_fLiminf {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, (-(K : ℝ) : EReal) ≤ fLiminf f x :=
  (ae_forall_pos_iff.mpr fun n hn ↦
    (hK n hn).mono fun x hx ↦
      EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hx)).mono fun _ hx ↦
    le_liminf_of_le (by isBoundedDefault) ((eventually_gt_atTop 0).mono hx)

private lemma ae_coe_le_fLimsup {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, (-(K : ℝ) : EReal) ≤ fLimsup f x :=
  (ae_coe_le_fLiminf hK).mono fun _ hx ↦
    hx.trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))

private lemma ae_fLiminf_ne_bot {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, fLiminf f x ≠ ⊥ :=
  (ae_coe_le_fLiminf hK).mono fun _ hx ↦ (lt_of_lt_of_le (EReal.bot_lt_coe _) hx).ne'

private lemma ae_le_toReal_fLiminf [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, -(K : ℝ) ≤ (fLiminf f x).toReal := by
  filter_upwards [ae_coe_le_fLiminf hK, ae_fLiminf_ne_top hT hf hf1] with x hl htop
  exact EReal.coe_le_coe_iff.mp (hl.trans (EReal.le_coe_toReal htop))

private lemma integrable_fLiminf_toReal [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    Integrable (fun x ↦ (fLiminf f x).toReal) μ :=
  integrable_of_bddBetween (aemeasurable_fLiminf hf) (ae_coe_le_fLiminf hK)
    ((ae_fLimsup_le_condExp hT hf hf1).mono fun _ hx ↦
      (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hx)

private lemma integrable_fLimsup_toReal [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    Integrable (fun x ↦ (fLimsup f x).toReal) μ :=
  integrable_of_bddBetween (aemeasurable_fLimsup hf) (ae_coe_le_fLimsup hK)
    (ae_fLimsup_le_condExp hT hf hf1)

private lemma ae_orbit_setup [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) {ψ : Ω → ℝ}
    (hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal) :
    (∀ᵐ x ∂μ, ∀ j : ℕ, ψ (T^[j] x) = ψ x) ∧
    (∀ᵐ x ∂μ, ∀ k m n : ℕ, 0 < m → 0 < n →
      f (m + n) (T^[k] x) ≤ f m (T^[k] x) + f n (T^[k + m] x)) ∧
    (∀ᵐ x ∂μ, ∀ k r : ℕ, 0 < r →
      f r (T^[k] x) ≤ ∑ s ∈ Finset.Ico k (k + r), max (f 1 (T^[s] x)) 0) := by
  have hinv_inf := hT.ae_eq_comp_of_ae_le_comp (aemeasurable_fLiminf hf)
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
  have hsub_orb : ∀ᵐ x ∂μ, ∀ k m : ℕ, 0 < m → ∀ n : ℕ, 0 < n →
      f (m + n) (T^[k] x) ≤ f m (T^[k] x) + f n (T^[k + m] x) :=
    ae_all_iff.mpr fun k ↦ ae_forall_pos_iff.mpr fun m hm ↦ ae_forall_pos_iff.mpr fun n hn ↦
      ((hT.iterate k).quasiMeasurePreserving.ae (hf.ae_le m n hm hn)).mono fun x hx ↦ by
        simpa [Nat.add_comm k m, iterate_add_apply] using hx
  refine ⟨hψ_orb, hsub_orb.mono fun _ hx k m n hm hn ↦ hx k m hm n hn,
    ae_all_iff.mpr fun k ↦ ae_forall_pos_iff.mpr fun r hr ↦
      ((hT.iterate k).quasiMeasurePreserving.ae
        (hf.ae_le_birkhoffSum_max hr)).mono fun x hx ↦ ?_⟩
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simpa only [birkhoffSum, ← iterate_add_apply, Nat.add_comm _ k] using hx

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
  have hbdd_ae := ae_le_toReal_fLiminf hT hf (integrable_max_f_one hint) hK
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
      · have hmem : T^[k] x ∈ (truncBadSet hf ψ ε N)ᶜ := by simpa [mem_truncBadSet_iff, P] using hex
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
    hstep (Nat.cast_nonneg K) (by linarith [hψx0, hbx]) 0 (by omega)
  simpa only [Nat.sub_zero, birkhoffSum, Nat.Ico_zero_eq_range, Function.iterate_zero, id_eq]
    using hgp

private lemma integrable_truncError [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {ψ : Ω → ℝ} (hψm : Measurable ψ) (hψ_int : Integrable ψ μ) (ε : ℝ) (N : ℕ) :
    Integrable (truncError hf ψ ε N) μ :=
  (((hint 1 one_pos).sub (hψ_int.add (integrable_const ε))).sup (integrable_const 0)).indicator
    (measurableSet_truncBadSet hf hψm ε N).compl

private lemma integral_f_le_of_bddBelow [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x)
    {ψ : Ω → ℝ} (hψm : Measurable ψ) (hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal)
    (hψ_int : Integrable ψ μ) {ε : ℝ} (hε : 0 < ε) (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∫ x, f M x ∂μ ≤ (M : ℝ) * (∫ x, ψ x ∂μ + ε * μ.real univ) + N * K * μ.real univ +
      M * ∫ x, truncError hf ψ ε N x ∂μ + N * ∫ x, max (f 1 x) 0 ∂μ := by
  have hh_int := integrable_truncError hf hint hψm hψ_int ε N
  have hφ₁_int : Integrable (fun x ↦ max (f 1 x) 0) μ := integrable_max_f_one hint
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
  have hint_rhs : ∫ x, ((M : ℝ) * (ψ x + ε) + N * K + birkhoffSum T (truncError hf ψ ε N) M x +
      ∑ s ∈ Finset.Ico (M - N) M, max (f 1 (T^[s] x)) 0) ∂μ =
      (M : ℝ) * (∫ x, ψ x ∂μ + ε * μ.real univ) + N * K * μ.real univ +
        M * ∫ x, truncError hf ψ ε N x ∂μ + N * ∫ x, max (f 1 x) 0 ∂μ := by
    have hterm : ∀ s, ∫ x, max (f 1 (T^[s] x)) 0 ∂μ = ∫ x, max (f 1 x) 0 ∂μ :=
      fun s ↦ (hT.iterate s).hasLaw.integral_comp hφ₁_int.aestronglyMeasurable
    have hcard : M - (M - N) = N := by omega
    have hsum : ∫ x, (∑ s ∈ Finset.Ico (M - N) M, max (f 1 (T^[s] x)) 0) ∂μ =
        (N : ℝ) * ∫ x, max (f 1 x) 0 ∂μ := by
      rw [integral_finsetSum (f := fun s x ↦ max (f 1 (T^[s] x)) 0) _
        fun s _ ↦ (hT.iterate s).integrable_comp_of_integrable hφ₁_int]
      simp [hterm, hcard]
    simp only [integral_add hlin12 htail_int, integral_add hlin1 (integrable_birkhoffSum hT hh_int),
      integral_add hMψ (integrable_const _), integral_const_mul,
      integral_add hψ_int (integrable_const ε), integral_const, smul_eq_mul,
      hT.integral_birkhoffSum hh_int M, nsmul_eq_mul, hsum]
    ring
  linarith

private lemma tendsto_integral_truncError [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x)
    {ψ : Ω → ℝ} (hψm : Measurable ψ) (hψae : ψ =ᵐ[μ] fun x ↦ (fLiminf f x).toReal)
    (hψ_int : Integrable ψ μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ ∫ x, truncError hf ψ ε N x ∂μ) atTop (𝓝 0) := by
  have hφ₁ : Integrable (fun x ↦ max (f 1 x) 0) μ := integrable_max_f_one hint
  have hlim0 : ∀ᵐ x ∂μ, Tendsto (fun N ↦ truncError hf ψ ε N x) atTop (𝓝 0) := by
    filter_upwards [ae_fLiminf_ne_top hT hf hφ₁, ae_fLiminf_ne_bot hK, hψae, ae_eq_mkF hf]
      with x htop hbot hψx hgx
    have hlt : fLiminf f x < ((ψ x + ε : ℝ) : EReal) := by
      rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff, ← hψx]; linarith
    obtain ⟨n, hgn, hn⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).and_eventually
      (eventually_gt_atTop 0)).exists
    have hgn' : mkF hf n x ≤ n * (ψ x + ε) := by
      rw [← hgx n hn]
      exact (div_le_iff₀' (Nat.cast_pos.mpr hn)).mp (EReal.coe_lt_coe_iff.mp hgn).le
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun N hN ↦ ?_)
    have hxE : x ∈ truncBadSet hf ψ ε N := ⟨n, Finset.mem_Icc.mpr ⟨hn, hN⟩, hgn'⟩
    simp [truncError, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxE)]
  have hbound : ∀ N, ∀ᵐ x ∂μ, ‖truncError hf ψ ε N x‖ ≤ max (f 1 x) 0 + K := fun N ↦ by
    filter_upwards [ae_le_toReal_fLiminf hT hf hφ₁ hK, hψae] with x hx hψx
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) _)]
    exact (Set.indicator_le_self' (fun _ _ ↦ le_max_right _ _) _).trans <|
      max_le (by linarith [le_max_left (f 1 x) 0, hx, hψx])
        (by linarith [le_max_right (f 1 x) 0, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  simpa using tendsto_integral_of_dominated_convergence _
    (fun N ↦ (integrable_truncError hf hint hψm hψ_int ε N).aestronglyMeasurable)
    (hφ₁.add (integrable_const _)) hbound hlim0

private lemma integral_fLiminf_ge_rate [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    subadditiveRate μ f ≤ ((∫ x, (fLiminf f x).toReal ∂μ : ℝ) : EReal) := by
  have hint_inf := integrable_fLiminf_toReal hT hf (integrable_max_f_one hint) hK
  have hrate_coe := coe_toReal_subadditiveRate (bot_lt_subadditiveRate_of_ae_le hK)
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
    have hdiv_tend : Tendsto (fun M : ℕ ↦ (∫ x, f M x ∂μ) / M) atTop
        (𝓝 (subadditiveRate μ f).toReal) := by
      refine EReal.tendsto_coe.mp ?_
      rw [hrate_coe]
      exact hf.tendsto_integral_div hT hint
    refine le_of_tendsto_of_tendsto hdiv_tend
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
  have hφ₁ := integrable_max_f_one hint
  have hint_inf := integrable_fLiminf_toReal hT hf hφ₁ hK
  have hint_sup := integrable_fLimsup_toReal hT hf hφ₁ hK
  have hbot_inf := ae_fLiminf_ne_bot hK
  have htop_inf := ae_fLiminf_ne_top hT hf hφ₁
  have hbot_sup : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊥ :=
    (ae_coe_le_fLimsup hK).mono fun _ hl ↦ (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
  have htop_sup : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊤ := ae_fLimsup_ne_top hT hf hφ₁
  have hle_int : ∫ x, (fLimsup f x).toReal - (fLiminf f x).toReal ∂μ ≤ 0 := by
    have hsup_le : ((∫ x, (fLimsup f x).toReal ∂μ : ℝ) : EReal) ≤ subadditiveRate μ f :=
      le_subadditiveRate_iff.mpr fun m hm ↦ EReal.coe_le_coe_iff.mpr
        (integral_fLimsup_le_div hT hf hint hint_sup hbot_sup hm)
    have h1 := EReal.coe_le_coe_iff.mp (hsup_le.trans (integral_fLiminf_ge_rate hT hf hint hK))
    rw [integral_sub hint_sup hint_inf]; linarith
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (fLimsup f x).toReal - (fLiminf f x).toReal := by
    filter_upwards [hbot_inf, htop_sup] with x hb ht
    exact sub_nonneg.mpr <| EReal.toReal_le_toReal
      (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)) hb ht
  filter_upwards [htop_inf, hbot_inf, hbot_sup, htop_sup,
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_sup.sub hint_inf)).mp
      (le_antisymm hle_int (integral_nonneg_of_ae hnonneg))] with x hti hbi hbs hts hz
  rw [← EReal.coe_toReal hti hbi, ← EReal.coe_toReal hts hbs]
  exact congrArg Real.toEReal (by simp only [Pi.zero_apply] at hz; linarith)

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
      filter_upwards [hf.ae_le_birkhoffSum_max hn] with x h1
      have h0 : 0 ≤ birkhoffSum T (fun y ↦ max (f 1 y) 0) n x :=
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      have hKn : 0 ≤ (K : ℝ) * n := mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg n)
      rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
      exact ⟨by linarith [le_max_right (f n x) (-(K : ℝ) * n)],
        (max_le h1 (by linarith)).trans (by linarith)⟩
    exact ae_liminf_eq_limsup_of_bddBelow hT (hf.max_const_mul (-(K : ℝ))) hK_int
      (fun _ _ ↦ ae_of_all _ fun _ ↦ le_max_right _ _)
  have hall : ∀ᵐ x ∂μ, ∀ K : ℕ,
      max (fLiminf f x) (-(K : ℝ) : EReal) = max (fLimsup f x) (-(K : ℝ) : EReal) :=
    ae_all_iff.mpr fun K ↦ (htrunc K).mono fun x hx ↦ by
      have hcon : (fun n : ℕ ↦ ((max (f n x) (-(K : ℝ) * n) / n : ℝ) : EReal)) =ᶠ[atTop]
          fun n ↦ max ((f n x / n : ℝ) : EReal) ((-(K : ℝ) : ℝ) : EReal) :=
        (eventually_gt_atTop 0).mono fun n hn ↦ by
          simpa [EReal.coe_neg] using EReal.coe_max_mul_div (f n x) (-(K : ℝ)) (Nat.cast_pos.mpr hn)
      have hlim_max : liminf (fun n : ℕ ↦ max ((f n x / n : ℝ) : EReal)
          ((-(K : ℝ) : ℝ) : EReal)) atTop = max (fLiminf f x) (-(K : ℝ) : EReal) := by
        simpa only [Function.comp_def, id_eq, fLiminf, EReal.coe_neg] using
          ((monotone_id.max (monotone_const :
              Monotone fun _ : EReal ↦ ((-(K : ℝ) : ℝ) : EReal))).map_liminf_of_continuousAt
            (a := fun n : ℕ ↦ ((f n x / n : ℝ) : EReal))
            (continuous_id.max continuous_const).continuousAt).symm
      rw [fLiminf, fLimsup, liminf_congr hcon, limsup_congr hcon] at hx
      rw [hlim_max, limsup_max, limsup_const] at hx
      exact hx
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
theorem IsSubadditiveProcess.exists_ae_tendsto [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    ∃ g : Ω → EReal, AEMeasurable g μ ∧ g ∘ T =ᵐ[μ] g ∧ (∀ᵐ x ∂μ, g x ≠ ⊤) ∧
      Integrable (fun x ↦ (max (g x) 0).toReal) μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (g x)) := by
  have heq := ae_fLiminf_eq_fLimsup hT hf hf1
  have hinv := hT.ae_eq_comp_of_ae_le_comp (aemeasurable_fLiminf hf)
    ((ae_fLiminf_and_fLimsup_le_comp hf).mono fun _ hx ↦ hx.1)
  have htop : ∀ᵐ x ∂μ, fLiminf f x ≠ ⊤ := (heq.and (ae_fLimsup_ne_top hT hf hf1)).mono
    fun _ ⟨h1, h2⟩ ↦ by rw [h1]; exact h2
  have hpos_int : Integrable (fun x ↦ (max (fLiminf f x) 0).toReal) μ := by
    refine Integrable.mono' (integrable_condExp (m := MeasurableSpace.invariants T)
        (f := fun y ↦ max (f 1 y) 0)).abs
      (((aemeasurable_fLiminf hf).sup aemeasurable_const).ereal_toReal.aestronglyMeasurable) ?_
    filter_upwards [heq, ae_fLimsup_le_condExp hT hf hf1] with x h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (EReal.toReal_nonneg (le_max_right _ _))]
    have hle1 : fLiminf f x ≤ ((|μ[fun y ↦ max (f 1 y) 0 | MeasurableSpace.invariants T] x| : ℝ) :
        EReal) := by
      rw [h1]
      exact h2.trans (EReal.coe_le_coe_iff.mpr (le_abs_self _))
    exact (EReal.toReal_le_toReal
      (max_le hle1 (EReal.coe_le_coe_iff.mpr (abs_nonneg _)))
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_max_right _ _)).ne' (EReal.coe_ne_top _)).trans_eq
      (EReal.toReal_coe _)
  exact ⟨fLiminf f, aemeasurable_fLiminf hf, hinv, htop, hpos_int,
    heq.mono fun _ hx ↦ tendsto_of_le_liminf_of_limsup_le le_rfl hx.ge⟩

/-! ### `L¹` convergence and the ergodic case -/

private lemma ae_fatou_ofReal_diff_le (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) :
    let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
    let u : ℕ → Ω → ℝ := fun n x ↦ birkhoffAverage ℝ T φ₁ n x - f n x / n
    (∀ n, 0 < n → ∀ᵐ x ∂μ, 0 ≤ u n x) ∧
    (∀ᵐ x ∂μ, liminf (fun n ↦ ENNReal.ofReal (u n x)) atTop < ⊤) ∧
    ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (u n x)) atTop ∂μ ≤
      ENNReal.ofReal (∫ x, φ₁ x ∂μ - (subadditiveRate μ f).toReal) := by
  intro φ₁ u
  have hφ₁ : Integrable φ₁ μ := integrable_max_f_one hint
  have hγ_coe : ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
    coe_toReal_subadditiveRate hγ
  have hu_nonneg : ∀ n, 0 < n → ∀ᵐ x ∂μ, 0 ≤ u n x := fun n hn ↦
    (hf.ae_le_birkhoffSum_max hn).mono fun x hx ↦ by
      have hdiv : f n x / n ≤ birkhoffAverage ℝ T φ₁ n x := by
        simpa [birkhoffAverage, div_eq_inv_mul] using
          div_le_div_of_nonneg_right hx (Nat.cast_nonneg n)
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
      rw [← EReal.coe_le_coe_iff, hγ_coe]; exact subadditiveRate_le_div hn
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

private lemma ae_sub_nonneg_of_tendsto [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hφ₁ : Integrable (fun y ↦ max (f 1 y) 0) μ) {g : Ω → ℝ}
    (hu_nonneg : ∀ n, 0 < n →
      ∀ᵐ x ∂μ, 0 ≤ birkhoffAverage ℝ T (fun y ↦ max (f 1 y) 0) n x - f n x / n)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, 0 ≤ μ[fun y ↦ max (f 1 y) 0 | MeasurableSpace.invariants T] x - g x := by
  filter_upwards [ae_forall_pos_iff.mpr hu_nonneg,
    hg_lim, hT.ae_tendsto_birkhoffAverage_condExp hφ₁]
    with x hux hgx hCx
  exact ge_of_tendsto (hCx.sub hgx) ((eventually_gt_atTop 0).mono fun n hn ↦ hux n hn)

private lemma ae_tendsto_toReal_of_tendsto_ereal {f : ℕ → Ω → ℝ} {gE : Ω → EReal}
    (hg_top : ∀ᵐ x ∂μ, gE x ≠ ⊤) (hg_bot : ∀ᵐ x ∂μ, gE x ≠ ⊥)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (gE x).toReal) := by
  filter_upwards [hg_lim, hg_top, hg_bot] with x hgx ht hb
  rw [← EReal.coe_toReal ht hb] at hgx
  exact EReal.tendsto_coe.mp hgx

private lemma ae_ne_bot_of_fatou [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) {gE : Ω → EReal}
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x))) :
    ∀ᵐ x ∂μ, gE x ≠ ⊥ := by
  let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
  have hφ₁ : Integrable φ₁ μ := integrable_max_f_one hint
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
    calc
      liminf (fun n ↦ ENNReal.ofReal (birkhoffAverage ℝ T φ₁ n x - f n x / n)) atTop
          = ENNReal.ofReal (liminf (fun n ↦ ENNReal.ofReal
              (birkhoffAverage ℝ T φ₁ n x - f n x / n)) atTop).toReal :=
              (ENNReal.ofReal_toReal hfx.ne).symm
      _ < ENNReal.ofReal M :=
            (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hM)).mpr hM
      _ = M := ENNReal.ofReal_natCast M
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
  have hφ₁ : Integrable φ₁ μ := integrable_max_f_one hint
  let C : Ω → ℝ := μ[φ₁ | MeasurableSpace.invariants T]
  have hγ_coe : ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
    coe_toReal_subadditiveRate hγ
  obtain ⟨hu_nonneg, _, hfatou⟩ := ae_fatou_ofReal_diff_le hT hf hint hγ
  have hg_bot := ae_ne_bot_of_fatou hT hf hint hγ hg_lim
  have hg_real_lim := ae_tendsto_toReal_of_tendsto_ereal hg_top hg_bot hg_lim
  have hdiff_nonneg := ae_sub_nonneg_of_tendsto hT hφ₁ hu_nonneg hg_real_lim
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
  have hγ_le_φ : (subadditiveRate μ f).toReal ≤ ∫ x, φ₁ x ∂μ := by
    have h1 : ((subadditiveRate μ f).toReal : EReal) ≤
        ((∫ x, f 1 x ∂μ : ℝ) : EReal) := by
      rw [hγ_coe]
      simpa using subadditiveRate_le_div (μ := μ) (f := f) one_pos
    exact (EReal.coe_le_coe_iff.mp h1).trans
      (integral_mono (hint 1 one_pos) hφ₁ fun _ ↦ le_max_left _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nonneg] at hlin_diff
  have hint_le := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hγ_le_φ)).mp hlin_diff
  rw [integral_sub integrable_condExp hg_int, integral_condExp (MeasurableSpace.invariants_le T)]
    at hint_le
  have hrate_le : subadditiveRate μ f ≤ ((∫ x, (gE x).toReal ∂μ : ℝ) : EReal) := by
    rw [← hγ_coe]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact ⟨hg_bot, hg_int, hrate_le⟩

private lemma tendsto_L1_diff_aux [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)))
    (hrate_eq : ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f) :
    let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
    Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T φ₁ n x - f n x / n -
      (μ[φ₁ | MeasurableSpace.invariants T] x - g x)| ∂μ) atTop (𝓝 0) := by
  intro φ₁
  have hφ₁ : Integrable φ₁ μ := integrable_max_f_one hint
  let u : ℕ → Ω → ℝ := fun n x ↦ birkhoffAverage ℝ T φ₁ n x - f n x / n
  obtain ⟨hu_nonneg, _, _⟩ := ae_fatou_ofReal_diff_le hT hf hint hγ
  simpa only [Real.norm_eq_abs] using tendsto_integral_norm_sub_of_tendsto_integral
    (f := u) (g := fun x ↦ μ[φ₁ | MeasurableSpace.invariants T] x - g x)
    (fun n ↦ Nat.eq_zero_or_pos n |>.elim (fun h0 ↦ by simp [u, h0]) fun hn ↦
      (integrable_birkhoffAverage hT hφ₁).sub ((hint n hn).div_const _))
    (integrable_condExp.sub hg_int)
    (fun n ↦ Nat.eq_zero_or_pos n |>.elim
      (fun h0 ↦ Filter.Eventually.of_forall fun _ ↦ by simp [u, h0]) (hu_nonneg n))
    (by
      filter_upwards [hg_lim, hT.ae_tendsto_birkhoffAverage_condExp hφ₁] with x hgx hCx
      exact hCx.sub hgx)
    (by
      have h1 : Tendsto (fun n ↦ ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, φ₁ x ∂μ - ∫ x, g x ∂μ)) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (∫ x, f n x ∂μ) / n) atTop (𝓝 (∫ x, g x ∂μ)) := by
          refine EReal.tendsto_coe.mp ?_
          rw [hrate_eq]
          exact hf.tendsto_integral_div hT hint
        refine (tendsto_const_nhds.sub hdiv).congr'
          ((eventually_gt_atTop 0).mono fun n hn ↦ by
            dsimp only [u]
            rw [integral_sub (integrable_birkhoffAverage hT hφ₁) ((hint n hn).div_const _),
              hT.integral_birkhoffAverage hφ₁ hn.ne', integral_div])
      rwa [← integral_condExp (MeasurableSpace.invariants_le T) (m := MeasurableSpace.invariants T),
        ← integral_sub integrable_condExp hg_int] at h1)

private lemma tendsto_L1_aux [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)))
    (hrate_eq : ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f) :
    Tendsto (fun n ↦ ∫ x, |f n x / n - g x| ∂μ) atTop (𝓝 0) := by
  let φ₁ : Ω → ℝ := fun x ↦ max (f 1 x) 0
  have hφ₁ : Integrable φ₁ μ := integrable_max_f_one hint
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
    have hsplit : f n x / n - g x = (birkhoffAverage ℝ T φ₁ n x - C x) - (u n x - (C x - g x)) := by
      dsimp [u]; ring
    rw [hsplit]
    exact abs_sub _ _
  have hL1_u := tendsto_L1_diff_aux hT hf hint hγ hg_int hg_lim hrate_eq
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) htri
    (by simpa using (hT.tendsto_integral_norm_birkhoffAverage_sub_condExp hφ₁).add hL1_u)

/-- **Kingman's theorem, `L¹` form.** For an integrable subadditive process with `γ > -∞`, the limit
is real, integrable and invariant, `f n / n` converges to it almost everywhere and in `L¹`, and its
integral is `γ`. -/
theorem IsSubadditiveProcess.exists_tendsto_integral_abs_sub_and_integral_eq
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ g ∘ T =ᵐ[μ] g ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x))) ∧
      Tendsto (fun n ↦ ∫ x, |f n x / n - g x| ∂μ) atTop (𝓝 0) ∧
      ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f := by
  obtain ⟨gE, hg_meas, hg_inv, hg_top, _, hg_lim⟩ :=
    hf.exists_ae_tendsto hT (integrable_max_f_one hint)
  obtain ⟨hg_bot, hg_int, hrate_le⟩ :=
    ae_ne_bot_and_le_integral_of_finite hT hf hint hγ hg_meas hg_top hg_lim
  let g : Ω → ℝ := fun x ↦ (gE x).toReal
  have hg_lim_real : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)) :=
    ae_tendsto_toReal_of_tendsto_ereal hg_top hg_bot hg_lim
  have hsup_eq : ∀ᵐ x ∂μ, g x = (fLimsup f x).toReal :=
    hg_lim.mono fun _ hx ↦ by simp [g, fLimsup, hx.limsup_eq]
  have hrate_ge : ((∫ x, g x ∂μ : ℝ) : EReal) ≤ subadditiveRate μ f :=
    le_subadditiveRate_iff.mpr fun m hm ↦ EReal.coe_le_coe_iff.mpr <| by
      rw [integral_congr_ae hsup_eq]
      exact integral_fLimsup_le_div hT hf hint (hg_int.congr hsup_eq)
        ((hg_lim.and hg_bot).mono fun _ ⟨hx, hb⟩ ↦ by rwa [fLimsup, hx.limsup_eq]) hm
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
    have h1 : Tendsto (fun m ↦ ((fK m x / m : ℝ) : EReal)) atTop
        (𝓝 ((max r (-(K : ℝ)) : ℝ) : EReal)) := by
      have hmax := hgx.max (tendsto_const_nhds (x := (-(K : ℝ) : EReal)))
      rw [hcx, const_apply, ← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max] at hmax
      refine hmax.congr' ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
      dsimp only [fK]
      rw [EReal.coe_max_mul_div (f m x) (-(K : ℝ)) (Nat.cast_pos.mpr hm), EReal.coe_neg]
    exact EReal.tendsto_coe.mp h1
  have hγK : ⊥ < subadditiveRate μ fK :=
    bot_lt_subadditiveRate_of_ae_le fun _ _ ↦ ae_of_all _ fun _ ↦ le_max_right _ _
  obtain ⟨gK, _, _, hgK_lim, _, hgK_rate⟩ :=
    (hf.max_const_mul (-(K : ℝ))).exists_tendsto_integral_abs_sub_and_integral_eq
      hT.toMeasurePreserving hK_int hγK
  have hr_le : ((max r (-(K : ℝ)) : ℝ) : EReal) ≤ subadditiveRate μ fK := by
    rw [← hgK_rate, integral_congr_ae ((hgK_lim.and hK_lim).mono fun _ h ↦
      tendsto_nhds_unique h.1 h.2)]; simp [probReal_univ]
  exact (EReal.coe_le_coe_iff.mpr (le_max_left r (-(K : ℝ)))).trans
    (hr_le.trans (subadditiveRate_le_div hn))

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
theorem IsSubadditiveProcess.ae_tendsto_subadditiveRate_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hint : ∀ n, 0 < n → Integrable (f n) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop
      (𝓝 (subadditiveRate μ f)) := by
  by_cases hγ : ⊥ < subadditiveRate μ f
  · obtain ⟨g, hg_int, hg_inv, hg_lim, _, hrate⟩ :=
      hf.exists_tendsto_integral_abs_sub_and_integral_eq hT.toMeasurePreserving hint hγ
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hg_int.aestronglyMeasurable hg_inv
    have hc_eq : (c : EReal) = subadditiveRate μ f := by
      rw [← hrate, integral_congr_ae hc]; simp [probReal_univ]
    filter_upwards [hg_lim, hc] with x hgx hcx
    rw [const_apply] at hcx
    rw [← hc_eq, ← hcx]
    exact EReal.tendsto_coe.mpr hgx
  · have hrate_bot : subadditiveRate μ f = ⊥ := le_bot_iff.mp (not_lt.mp hγ)
    obtain ⟨gE, hg_meas, hg_inv, hg_top, _, hg_lim⟩ :=
      hf.exists_ae_tendsto hT.toMeasurePreserving (integrable_max_f_one hint)
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hg_meas.measurable_mk.nullMeasurable
      ((hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp hg_meas.ae_eq_mk.symm).trans
        (hg_inv.trans hg_meas.ae_eq_mk))
    have hc_ae : gE =ᵐ[μ] const Ω c := hg_meas.ae_eq_mk.trans hc
    have hc_top : c ≠ ⊤ := by
      obtain ⟨_, hx1, hx2⟩ := (hc_ae.and hg_top).exists
      rw [const_apply] at hx1
      rw [← hx1]
      exact hx2
    have hc_bot : c = ⊥ := by
      by_contra hnb
      lift c to ℝ using ⟨hc_top, hnb⟩
      have hle : (c : EReal) ≤ ⊥ := by
        rw [← hrate_bot]
        exact le_subadditiveRate_iff.mpr fun n hn ↦
          ergodic_rate_le_of_const_ae hT hf hint hg_lim hc_ae n hn
      exact (EReal.bot_lt_coe c).not_ge hle
    filter_upwards [hg_lim, hc_ae] with x hgx hcx
    rwa [hcx, const_apply, hc_bot, ← hrate_bot] at hgx

end Kingman

end TauCeti
