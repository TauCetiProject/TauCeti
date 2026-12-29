/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.MeasureTheory.Function.BoundedSupportExponential
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.Entropy.Duality

/-!
# The entropy of an exponential

Two facts about the entropy of `exp f`.

Under a finite measure, if the entropies of the truncations `exp (min f n)` are bounded for
arbitrarily large `n`, then `f exp f`, and hence `exp f`, is integrable.

Under a probability measure `μ`, the entropy of `exp f` is controlled by the upward differences
`(f x - f y)₊` between two independent points `x` and `y`. With `φ(u) = exp u - u - 1`,

`Ent(exp f) ≤ ∫∫ exp (f x) φ(-(f x - f y)₊) dμ(y) dμ(x)`.

The right side may be infinite. Since `φ(-u) ≤ u² / 2` for `u ≥ 0`, it is at most half the mean of
`exp (f x) (f x - f y)₊²`, which is asymptotically sharp: for `s f` in place of `f` and `s → 0`,
both that bound and the entropy are equivalent to `s² Var(f) / 2` when `f` is bounded and not
almost surely constant.

## Main results

* `TauCeti.dropLoss`: the nonnegative loss for a downward change in the exponent.
* `MeasureTheory.Measure.integrable_mul_exp_of_entropy_exp_min_le`: integrability of `f exp f`
  from bounded entropies of the truncations.
* `MeasureTheory.Measure.ofReal_entropy_exp_le_lintegral_lintegral`: the bound through an
  independent copy.
-/

public section

open MeasureTheory Real Filter

open scoped ENNReal Topology

namespace TauCeti

/-- The loss `exp u * φ(-(u - v)₊)` with `φ(w) = exp w - w - 1`. -/
noncomputable def dropLoss (u v : ℝ) : ℝ :=
  exp u * (exp (-max (u - v) 0) + max (u - v) 0 - 1)

/-- Formula for the exponential loss in terms of the positive drop. -/
theorem dropLoss_def (u v : ℝ) :
    dropLoss u v = exp u * (exp (-max (u - v) 0) + max (u - v) 0 - 1) := by
  rfl

/-- The exponential loss of a downward change is nonnegative. -/
@[simp] theorem dropLoss_nonneg (u v : ℝ) : 0 ≤ dropLoss u v :=
  mul_nonneg (exp_pos _).le (exp_neg_add_sub_one_nonneg _)

/-- For a downward change, the loss is the gap above the tangent to the exponential at `u`. -/
theorem dropLoss_of_le {u v : ℝ} (h : v ≤ u) :
    dropLoss u v = exp v + exp u * (u - v) - exp u := by
  have he : exp u * exp (-(u - v)) = exp v := by
    simpa only [one_mul] using exp_mul_exp_neg_mul_sub 1 u v
  rw [dropLoss, max_eq_left (sub_nonneg.2 h)]
  linear_combination he

/-- An upward change incurs no loss. -/
theorem dropLoss_of_ge {u v : ℝ} (h : u ≤ v) : dropLoss u v = 0 := by
  simp [dropLoss, max_eq_right (sub_nonpos.2 h)]

/-- Equal exponents incur no loss. -/
@[simp] theorem dropLoss_self (u : ℝ) : dropLoss u u = 0 := dropLoss_of_ge le_rfl

/-- The loss vanishes exactly when the exponent does not decrease. -/
@[simp] theorem dropLoss_eq_zero_iff {u v : ℝ} : dropLoss u v = 0 ↔ u ≤ v := by
  refine ⟨fun h ↦ ?_, dropLoss_of_ge⟩
  by_contra! hlt
  rw [dropLoss_def, max_eq_left (sub_nonneg.2 hlt.le)] at h
  have hp := add_one_lt_exp (neg_ne_zero.mpr (sub_pos.2 hlt).ne')
  exact (mul_pos (exp_pos u) (by linarith : 0 < exp (-(u - v)) + (u - v) - 1)).ne' h

/-- The loss of two measurable exponents is measurable. -/
@[fun_prop] theorem _root_.Measurable.dropLoss {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ TauCeti.dropLoss (f x) (g x) := by
  unfold TauCeti.dropLoss
  fun_prop

/-- The loss of two almost everywhere measurable exponents is almost everywhere measurable. -/
@[fun_prop] theorem _root_.AEMeasurable.dropLoss {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun x ↦ TauCeti.dropLoss (f x) (g x)) μ :=
  (measurable_fst.dropLoss measurable_snd).comp_aemeasurable (hf.prodMk hg)

/-- Subtracting a common offset scales the loss by the exponential of its negation. -/
theorem dropLoss_sub (u v c : ℝ) :
    dropLoss (u - c) (v - c) = exp (-c) * dropLoss u v := by
  rw [dropLoss, dropLoss, sub_sub_sub_cancel_right, sub_eq_neg_add, exp_add, mul_assoc]

/-- Truncating both exponents from above cannot increase the loss. -/
theorem dropLoss_min_le (a b c : ℝ) :
    dropLoss (min a c) (min b c) ≤ dropLoss a b := by
  rcases le_total c b with hcb | hbc
  · rw [min_eq_right hcb, dropLoss_of_ge (min_le_right _ _)]
    exact dropLoss_nonneg _ _
  rw [min_eq_left hbc]
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac]
  rw [min_eq_right hca, dropLoss_of_le hbc, dropLoss_of_le (hbc.trans hca)]
  have h := dropLoss_nonneg a c
  rw [dropLoss_of_le hca] at h
  nlinarith [mul_nonneg (sub_nonneg.2 (exp_le_exp.2 hca)) (sub_nonneg.2 hbc)]

/-- For nonnegative rates the loss is bounded by the symmetrized exponential cost. -/
theorem dropLoss_mul_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    dropLoss (t * a) (t * b) ≤
      exp (t * a) * (-(t * max (a - b) 0) * (exp (-(t * max (a - b) 0)) - 1)) := by
  have hmax : max (t * a - t * b) 0 = t * max (a - b) 0 := by
    rw [← mul_sub, mul_max_of_nonneg _ _ ht, mul_zero]
  rw [dropLoss_def, hmax]
  set u := t * max (a - b) 0
  have h : exp (-u) * (u + 1) ≤ exp (-u) * exp u :=
    mul_le_mul_of_nonneg_left (add_one_le_exp u) (exp_pos _).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

/-- For nonpositive rates the symmetrized cost bounds the loss with arguments reversed. -/
theorem dropLoss_mul_swap_le_of_nonpos {t : ℝ} (ht : t ≤ 0) (a b : ℝ) :
    dropLoss (t * b) (t * a) ≤
      exp (t * a) * (-(t * max (a - b) 0) * (exp (-(t * max (a - b) 0)) - 1)) := by
  rw [dropLoss_def]
  rcases le_total a b with hab | hba
  · rw [max_eq_right (sub_nonpos.2 (mul_le_mul_of_nonpos_left hab ht)),
      max_eq_right (sub_nonpos.2 hab)]
    simp
  rw [max_eq_left (sub_nonneg.2 (mul_le_mul_of_nonpos_left hba ht)),
    max_eq_left (sub_nonneg.2 hba), show -(t * b - t * a) = t * (a - b) by ring]
  have hb : exp (t * b) = exp (t * a) * exp (-(t * (a - b))) :=
    (exp_mul_exp_neg_mul_sub t a b).symm
  have hq : exp (-(t * (a - b))) * exp (t * (a - b)) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have h := mul_nonneg (exp_pos (t * a)).le
    (sub_nonneg.2 (add_one_le_exp (-(t * (a - b)))))
  rw [hb]
  linear_combination h + exp (t * a) * hq

end TauCeti

open TauCeti

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}

-- Testing on the upper tail turns an entropy bound into a bound on the mean.
private theorem integral_mul_exp_le_of_entropy_le [IsFiniteMeasure μ] [NeZero μ] {g : Ω → ℝ}
    (hf : AEMeasurable f μ) (hgf : ∀ x, g x ≤ f x) {k : ℝ} {C L : ℝ} (hL : 0 ≤ L)
    (hexp : Integrable (fun x ↦ exp (g x)) μ) (hmul : Integrable (fun x ↦ g x * exp (g x)) μ)
    (hq : ∫ x, exp ((Set.Ioi k).indicator (fun _ ↦ L) (f x)) ∂μ < exp L)
    (hC : μ.entropy (fun x ↦ exp (g x)) ≤ C) :
    ∫ x, g x * exp (g x) ∂μ ≤
      C + ((C + L * (μ.real Set.univ * exp k)) /
        (L - log (∫ x, exp ((Set.Ioi k).indicator (fun _ ↦ L) (f x)) ∂μ))) ^ 2 := by
  have hWi := integrable_exp_indicator_Ioi hf L k
  have hδ := sub_pos.2 ((log_lt_iff_lt_exp (integral_exp_pos hWi)).2 hq)
  have hWe : Integrable (fun x ↦ (Set.Ioi k).indicator (fun _ ↦ L) (f x) * exp (g x)) μ :=
    hexp.bdd_mul
      ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable hf).aestronglyMeasurable
      (.of_forall fun x ↦ (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg hL))
  have hdual := μ.integral_mul_le_entropy_add_mul_log_integral_exp
    (.of_forall fun x ↦ (exp_pos _).le) hexp
    (hmul.congr (.of_forall fun x ↦ by simp only [log_exp, mul_comm])) hWi hWe
  have hge := integral_mono ((hexp.sub' (integrable_const (exp k))).const_mul L) hWe fun x ↦ by
    by_cases hx : f x ≤ k
    · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hx), zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hL
        (sub_nonpos.2 (exp_le_exp.2 ((hgf x).trans hx)))
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_not_ge hx))]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) hL
  rw [integral_const_mul, integral_sub hexp (integrable_const _), integral_const,
    smul_eq_mul] at hge
  have hent : ∫ x, g x * exp (g x) ∂μ = μ.entropy (fun x ↦ exp (g x)) +
      (∫ x, exp (g x) ∂μ) * log (∫ x, exp (g x) ∂μ) := by
    simp only [entropy_def, log_exp, mul_comm (exp _)]
    ring
  have hM : 0 < ∫ x, exp (g x) ∂μ := integral_exp_pos hexp
  set M := ∫ x, exp (g x) ∂μ
  have hMle : M ≤ (C + L * (μ.real Set.univ * exp k)) /
      (L - log (∫ x, exp ((Set.Ioi k).indicator (fun _ ↦ L) (f x)) ∂μ)) := by
    rw [le_div_iff₀ hδ]
    linarith
  have hMsq := (mul_le_mul_of_nonneg_left (log_le_self hM.le) hM.le).trans
    ((sq M).symm.trans_le (pow_le_pow_left₀ hM.le hMle 2))
  linarith

/-- If the entropies of `exp (min f n)` under a finite measure are bounded by one constant for
arbitrarily large `n`, then `f exp f` is integrable. -/
theorem integrable_mul_exp_of_entropy_exp_min_le [IsFiniteMeasure μ] (hf : AEMeasurable f μ)
    {C : ℝ} (h : ∃ᶠ n : ℕ in atTop, μ.entropy (fun x ↦ exp (min (f x) n)) ≤ C) :
    Integrable (fun x ↦ f x * exp (f x)) μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact integrable_zero_measure
  have hm : 1 ≤ μ.real Set.univ + 1 := le_add_of_nonneg_left measureReal_nonneg
  have hL : 0 ≤ log (μ.real Set.univ + 1) := log_nonneg hm
  have hlt : μ.real Set.univ < exp (log (μ.real Set.univ + 1)) := by
    rw [exp_log (one_pos.trans_le hm)]
    exact lt_add_one _
  obtain ⟨k, hk⟩ := ((tendsto_integral_exp_indicator_Ioi hf (log (μ.real Set.univ + 1))).eventually
    (gt_mem_nhds hlt)).exists
  have hmin (n : ℕ) : AEMeasurable (fun x ↦ min (f x) n) μ := hf.min aemeasurable_const
  have hexp (n : ℕ) : Integrable (fun x ↦ exp (min (f x) n)) μ := by
    simpa only [one_mul] using ProbabilityTheory.integrable_exp_mul_of_le 1 (n : ℝ)
      zero_le_one (hmin n) (.of_forall fun _ ↦ min_le_right _ _)
  have hmul (n : ℕ) : Integrable (fun x ↦ min (f x) n * exp (min (f x) n)) μ :=
    integrable_mul_exp_self_of_ae_le (hmin n) (.of_forall fun x ↦ min_le_right _ _)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ min (f x) n * exp (min (f x) n) + exp (-1)) atTop
      (𝓝 (f x * exp (f x) + exp (-1))) := .of_forall fun x ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
      with n hn using by rw [min_eq_left hn]
  have hadd := TauCeti.integrable_of_tendsto_of_integral_le
    (.of_forall fun n ↦ (hmul n).add (integrable_const (exp (-1))))
    (.of_forall fun n ↦ .of_forall fun x ↦ by
      simpa only [Pi.zero_apply, Pi.add_apply, neg_mul, neg_neg, neg_le_iff_add_nonneg'] using
        mul_exp_neg_le_exp_neg_one (-min (f x) n)) hlim (h.mono fun n hn ↦ by
      rw [integral_add' (hmul n) (integrable_const (exp (-1)))]
      exact add_le_add_left (integral_mul_exp_le_of_entropy_le hf (fun x ↦ min_le_left _ _) hL
        (hexp n) (hmul n) hk hn) _)
  simpa [Pi.sub_def] using hadd.sub (integrable_const (exp (-1)))

/-- The multiplier in the pointwise inequality `exp_tangent_add_le`. -/
private noncomputable def multiplier (u : ℝ) : ℝ :=
  if 0 ≤ u then (exp u - 1) / 2 else u - (exp u - 1) / 2

-- Integrated in `u` and `v` independently against a law with `∫ exp u = 1`, the two multiplier
-- terms vanish, and the left side becomes twice the entropy of `exp u`.
private theorem exp_tangent_add_le (u v : ℝ) :
    (exp u * u - exp u + 1) + (exp v * v - exp v + 1) ≤
      dropLoss u v + dropLoss v u +
        (multiplier u * (exp v - 1) + multiplier v * (exp u - 1)) := by
  wlog h : u ≤ v generalizing u v
  · linarith [this v u (le_of_not_ge h)]
  rw [dropLoss_of_ge h, dropLoss_of_le h]
  have hexp := exp_le_exp.2 h
  have hu := add_one_le_exp u
  have hv := add_one_le_exp v
  unfold multiplier
  split_ifs with h₁ h₂ h₂
  · have hs := self_le_sinh_iff.2 h₁
    have hq : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [sinh_eq] at hs
    nlinarith [mul_le_mul_of_nonneg_right hs (exp_pos u).le,
      mul_nonneg (sub_nonneg.2 hexp) (by linarith : 0 ≤ exp u - 1 - u)]
  · exact absurd (h₁.trans h) h₂
  · linarith [sub_two_mul_exp_add_add_two_nonpos (not_le.1 h₁).le]
  · have hu' := sub_two_mul_exp_add_add_two_nonpos (not_le.1 h₁).le
    nlinarith [mul_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (not_le.1 h₁).le))
      (by linarith : 0 ≤ exp v - 1 - v)]

/-- Integrable loss against an independent copy implies integrability of `f`, `exp f`
and `exp f * f`. -/
theorem integrable_of_integrable_dropLoss [IsFiniteMeasure μ]
    (hf : AEMeasurable f μ)
    (h : Integrable (fun p : Ω × Ω ↦ dropLoss (f p.1) (f p.2)) (μ.prod μ)) :
    Integrable f μ ∧ Integrable (fun x ↦ exp (f x)) μ ∧
      Integrable (fun x ↦ exp (f x) * f x) μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact ⟨integrable_zero_measure, integrable_zero_measure, integrable_zero_measure⟩
  obtain ⟨y, hy⟩ := h.prod_left_ae.exists
  obtain ⟨x, hx⟩ := h.prod_right_ae.exists
  have hexp : Integrable (fun z ↦ exp (f z)) μ := by
    refine (hy.add (integrable_const (exp (f y + 2)))).mono'
      hf.exp.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, Pi.add_apply]
    rcases le_total (f z) (f y + 2) with hz | hz
    · exact (exp_le_exp.2 hz).trans (le_add_of_nonneg_left (dropLoss_nonneg _ _))
    · rw [dropLoss_of_le (by linarith)]
      nlinarith [exp_pos (f z), exp_pos (f y), exp_pos (f y + 2)]
  have hmul : Integrable (fun z ↦ exp (f z) * f z) μ := by
    refine ((hy.add (hexp.mul_const (1 + 2 * |f y|))).add (integrable_const 1)).mono'
      (hf.exp.mul hf).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply]
    have hd := dropLoss_nonneg (f z) (f y)
    have he := exp_pos (f z)
    rw [norm_mul, norm_of_nonneg he.le, norm_eq_abs]
    rcases le_total 0 (f z) with hz | hz
    · rw [abs_of_nonneg hz]
      rcases le_total (f z) (f y) with hzy | hzy
      · nlinarith [le_abs_self (f y), abs_nonneg (f y)]
      · rw [dropLoss_of_le hzy]
        nlinarith [le_abs_self (f y), abs_nonneg (f y), exp_pos (f y)]
    · rw [abs_of_nonpos hz]
      have hq : exp (-f z) * exp (f z) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      nlinarith [add_one_le_exp (-f z), mul_nonneg he.le (abs_nonneg (f y))]
  refine ⟨?_, hexp, hmul⟩
  refine (((hx.const_mul (exp (-f x))).add hexp).add (integrable_const (2 * |f x| + 1))).mono'
    hf.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply]
  have hq : exp (-f x) * exp (f x) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hd := mul_nonneg (exp_pos (-f x)).le (dropLoss_nonneg (f x) (f z))
  rw [norm_eq_abs, abs_le]
  have hz := add_one_le_exp (f z)
  refine ⟨?_, by linarith [abs_nonneg (f x)]⟩
  rcases le_total (f x) (f z) with hxz | hxz
  · linarith [neg_abs_le (f x), exp_pos (f z), abs_nonneg (f x)]
  · have he : exp (-f x) * dropLoss (f x) (f z) =
        exp (-f x) * exp (f z) + (f x - f z) - 1 := by
      rw [dropLoss_of_le hxz]
      linear_combination (f x - f z - 1) * hq
    rw [he]
    linarith [neg_abs_le (f x), exp_pos (f z), mul_pos (exp_pos (-f x)) (exp_pos (f z)),
      abs_nonneg (f x)]

private theorem integrable_multiplier [IsFiniteMeasure μ] (hf : AEMeasurable f μ)
    (hi : Integrable f μ) (hexp : Integrable (fun x ↦ exp (f x)) μ) :
    Integrable (fun x ↦ multiplier (f x)) μ := by
  have h := (hexp.sub' (integrable_const 1)).div_const 2
  exact Integrable.piecewise (nullMeasurableSet_le aemeasurable_const hf)
    h.integrableOn (hi.sub' h).integrableOn

private theorem entropy_exp_le_of_integral_eq_one [IsProbabilityMeasure μ]
    (hf : AEMeasurable f μ)
    (h : Integrable (fun p : Ω × Ω ↦ dropLoss (f p.1) (f p.2)) (μ.prod μ))
    (hone : ∫ x, exp (f x) ∂μ = 1) :
    μ.entropy (fun x ↦ exp (f x)) ≤ ∫ p, dropLoss (f p.1) (f p.2) ∂(μ.prod μ) := by
  obtain ⟨hi, hexp, hmul⟩ := integrable_of_integrable_dropLoss hf h
  have hL : Integrable (fun x ↦ exp (f x) * f x - exp (f x) + 1) μ :=
    (hmul.sub' hexp).add (integrable_const 1)
  have hL' : ∫ x, (exp (f x) * f x - exp (f x) + 1) ∂μ = μ.entropy (fun x ↦ exp (f x)) := by
    simpa [hone, sub_sub_eq_add_sub, sub_add_eq_add_sub] using
      μ.integral_mul_log_sub_eq_entropy_add hexp (by simpa using hmul) 1
  have hk := integrable_multiplier hf hi hexp
  have hz : ∫ x, (exp (f x) - 1) ∂μ = 0 := by
    rw [integral_sub hexp (integrable_const 1), hone]
    simp
  have hE := hexp.sub' (integrable_const (1 : ℝ))
  have hswap : Integrable (fun p : Ω × Ω ↦ dropLoss (f p.2) (f p.1)) (μ.prod μ) := h.swap
  have key := integral_mono ((hL.comp_fst μ).add (hL.comp_snd μ))
    ((h.add hswap).add ((hk.mul_prod hE).add (hE.mul_prod hk)))
    fun p ↦ by
      simpa only [Pi.add_apply, Pi.sub_apply, mul_comm (exp (f p.1) - 1)] using
        exp_tangent_add_le (f p.1) (f p.2)
  rw [integral_add' (hL.comp_fst μ) (hL.comp_snd μ), integral_add' (h.add hswap)
    ((hk.mul_prod hE).add (hE.mul_prod hk)), integral_add' h hswap,
    integral_add' (hk.mul_prod hE) (hE.mul_prod hk)] at key
  have h₁ := integral_fun_fst (μ := μ) (ν := μ) fun x ↦ exp (f x) * f x - exp (f x) + 1
  have h₂ := integral_fun_snd (μ := μ) (ν := μ) fun x ↦ exp (f x) * f x - exp (f x) + 1
  have h₃ := integral_prod_swap (μ := μ) (ν := μ) fun p : Ω × Ω ↦ dropLoss (f p.1) (f p.2)
  have h₄ := integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ multiplier (f x)) fun x ↦ exp (f x) - 1
  have h₅ := integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ exp (f x) - 1) fun x ↦ multiplier (f x)
  simp only [hL', hz, probReal_univ, one_smul, mul_zero, zero_mul, Prod.fst_swap,
    Prod.snd_swap] at h₁ h₂ h₃ h₄ h₅
  linarith

/-- **Entropy of an exponential through an independent copy.** Under a probability measure `μ`,
for an almost everywhere measurable `f`,
`Ent(exp f) ≤ ∫∫ exp (f x) φ(-(f x - f y)₊) dμ(y) dμ(x)` with `φ(u) = exp u - u - 1`.
The integrand is nonnegative and vanishes where `f x ≤ f y`; the right side may be infinite. -/
theorem ofReal_entropy_exp_le_lintegral_lintegral [IsProbabilityMeasure μ]
    (hf : AEMeasurable f μ) :
    ENNReal.ofReal (μ.entropy fun x ↦ exp (f x)) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (exp (f x) * (exp (-max (f x - f y) 0) + max (f x - f y) 0 - 1)) ∂μ ∂μ := by
  have hm : AEMeasurable (fun p : Ω × Ω ↦ dropLoss (f p.1) (f p.2)) (μ.prod μ) :=
    hf.comp_fst.dropLoss hf.comp_snd
  have hn : 0 ≤ᵐ[μ.prod μ] fun p : Ω × Ω ↦ dropLoss (f p.1) (f p.2) :=
    .of_forall fun _ ↦ dropLoss_nonneg _ _
  simp only [← dropLoss_def]
  rw [← lintegral_prod (fun p : Ω × Ω ↦ ENNReal.ofReal (dropLoss (f p.1) (f p.2)))
    hm.ennreal_ofReal]
  by_cases h : Integrable (fun p : Ω × Ω ↦ dropLoss (f p.1) (f p.2)) (μ.prod μ)
  swap
  · refine le_top.trans_eq (Eq.symm (not_lt_top_iff.1 fun hfin ↦ h ⟨hm.aestronglyMeasurable, ?_⟩))
    exact (hasFiniteIntegral_iff_ofReal hn).2 hfin
  obtain ⟨-, hexp, hmul⟩ := integrable_of_integrable_dropLoss hf h
  rw [← ofReal_integral_eq_lintegral_ofReal h hn]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Normalize `exp f` to have mean one.
  set M := ∫ x, exp (f x) ∂μ
  have hM : 0 < M := integral_exp_pos hexp
  have hc (u : ℝ) : exp u = M * exp (u - log M) := by
    rw [exp_sub, exp_log hM, mul_div_cancel₀ _ hM.ne']
  have hd (u v : ℝ) : dropLoss (u - log M) (v - log M) = M⁻¹ * dropLoss u v := by
    rw [dropLoss_sub, exp_neg, exp_log hM]
  have hg : Integrable (fun x ↦ exp (f x - log M)) μ := by
    simpa only [exp_sub] using hexp.div_const _
  have hone : ∫ x, exp (f x - log M) ∂μ = 1 := by
    simp only [exp_sub, exp_log hM, integral_div]
    exact div_self hM.ne'
  have hlog : Integrable (fun x ↦ exp (f x - log M) * log (exp (f x - log M))) μ := by
    refine ((hmul.sub (hexp.mul_const (log M))).const_mul M⁻¹).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply, log_exp]
    rw [exp_sub, exp_log hM]
    ring
  have key := entropy_exp_le_of_integral_eq_one (hf.sub_const (log M))
    (by simpa only [hd] using h.const_mul M⁻¹) hone
  simp only [hd, integral_const_mul] at key
  calc μ.entropy (fun x ↦ exp (f x))
      = M * μ.entropy (fun x ↦ exp (f x - log M)) := by
        rw [← entropy_const_mul μ M _ hg hlog]
        simp only [← hc]
    _ ≤ M * (M⁻¹ * ∫ p, dropLoss (f p.1) (f p.2) ∂(μ.prod μ)) :=
        mul_le_mul_of_nonneg_left key hM.le
    _ = _ := mul_inv_cancel_left₀ hM.ne' _

end MeasureTheory.Measure
