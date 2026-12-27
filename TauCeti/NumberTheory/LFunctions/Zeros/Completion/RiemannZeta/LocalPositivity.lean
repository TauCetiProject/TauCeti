/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.IntervalSupport
public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.WeilForm
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.Analysis.MellinTransform.Plancherel
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.LowerBound
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.ExplicitFormula
import TauCeti.Topology.Instances.Real.TSupport

/-!
# Local positivity of Weil's quadratic form

For `g` of class `C¹` on `(0,∞)` and supported in `[b, b exp a]` with `b > 0`, the critical-line
expression in Bombieri's formula (12.3) consists of two pole terms, a multiple of the energy
`E = ∫ ‖g‖²`, and the integral of `Re ψ(1/4 + iv/2)` against the Mellin energy density
`‖𝓜g(1/2 + iv)‖² / (2π)`. Here `ψ` is the digamma function. When
`0 < a ≤ log 2` their sum is at least `(log (1/a) - C) E` for an absolute constant `C`. The explicit
formula for the Mellin autocorrelation, whose transform decays quadratically, identifies this with
the real part of Weil's form. The autocorrelation vanishes outside `[1/2, 2]`, and its continuous
representative on `(0, ∞)` also at both endpoints, so the prime sum is zero even at `a = log 2`.

The argument uses the critical-line weights of Bombieri, §12, with a different estimate
at low frequencies. By Mellin Plancherel and Cauchy–Schwarz the unnormalized density
has mass `2π E` and is bounded by `a E`. The integral of `log |v|` against this density
is at least `log (1/a) · 2π E - 2 E`. Only `|v| ≤ 1/a` contributes to the deficit below
`log (1/a)`, and integrating the difference there gives the error bound `2 E`.
Thus no iterated logarithm is needed in the lower bound.

## Main results

* `ContDiffOn.re_weilForm_self_eq_pole_add_archimedean` gives Bombieri's (12.3)
  for `C¹` tests on the positive ray supported in `[b, 2b]` with `b > 0`. The two pole
  products in Mellin coordinates represent the integral against the hyperbolic cosine.
* `TauCeti.LFunctions.log_sub_mul_integral_norm_sq_le_re_weilForm_self` gives the bound above
  with `TauCeti.LFunctions.weilLocalPositivityConstant` equal to `log 2 + 22 + 1/π + log π`.
* `TauCeti.LFunctions.weilForm_re_ge_of_tsupport_subset_Icc` gives Bombieri's bound with
  the iterated logarithm for smooth tests and `0 < a < log 2`.
* `TauCeti.LFunctions.exists_pos_forall_re_weilForm_self_pos` gives strict positivity for
  nonzero `C¹` tests on the positive ray of sufficiently short logarithmic support,
  uniformly in `b > 0`.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), §12, Theorem 12 and (12.3)–(12.9), pp. 226–227.
* H. Yoshida, *On Hermitian forms attached to zeta functions* (1992), for local positivity
  as reported by Bombieri on p. 184.
-/

public section

open Complex ComplexConjugate MeasureTheory Set
open scoped ContDiff Real

namespace TauCeti.LFunctions

variable {g : ℝ → ℂ} {a b : ℝ}

/-- The digamma weight in the critical-line expression for Weil's form is absolutely
integrable against the Mellin energy of a compactly supported `C¹` test on `(0,∞)`. -/
theorem _root_.ContDiffOn.integrable_re_digamma_mul_norm_mellin_sq
    (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hc : IsCompact (tsupport g ∩ Ioi 0)) :
    Integrable fun v : ℝ ↦ (digamma (1 / 4 + v / 2 * I)).re *
      ‖mellin g (1 / 2 + v * I)‖ ^ 2 := by
  obtain ⟨C, hC, hψ⟩ := exists_norm_digamma_le_log (a := 1 / 4) (b := 1 / 4) (by norm_num)
  have hi := hg.integrable_one_add_abs_rpow_mul_norm_mellin_sq hc (1 / 2)
    (r := 1 / 2) (by norm_num)
  push_cast at hi
  have hd : Continuous fun v : ℝ ↦ digamma (1 / 4 + v / 2 * I) := by
    have h := continuous_digamma_ofReal_add_mul_I (σ := 1 / 4) (by norm_num)
    simpa [Function.comp_def] using h.comp (by fun_prop : Continuous fun v : ℝ ↦ v / 2)
  have hm : Continuous fun v : ℝ ↦ mellin g (1 / 2 + v * I) :=
    hc.differentiable_mellin_of_tsupport_inter_Ioi.continuous.comp (by fun_prop)
  refine (hi.const_mul (2 * C)).mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  have hv := hψ (1 / 4 + v / 2 * I) (by norm_num)
  have hl : Real.log (|v| / 2 + 2) ≤ 2 * (1 + |v|) ^ (1 / 2 : ℝ) := by
    have h := Real.log_add_one_le_rpow_div (by positivity : 0 ≤ 1 + |v|)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine (Real.log_le_log (by positivity) (by linarith [abs_nonneg v] :
      |v| / 2 + 2 ≤ 1 + |v| + 1)).trans ?_
    linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((abs_re_le_norm _).trans (hv.trans ?_)) (sq_nonneg _)
  rw [mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  simpa [abs_div] using hl

/-- On the critical line the gamma factor samples the digamma function at half
the height. Its real part lies above `log |v|` up to a uniform additive constant. -/
private theorem log_abs_sub_le_re_digamma_one_fourth_add_mul_I :
    ∀ᵐ v : ℝ, Real.log |v| - (Real.log 2 + 20) ≤ (digamma (1 / 4 + v / 2 * I)).re := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
  have h := log_abs_im_sub_le_re_digamma (z := 1 / 4 + v / 2 * I) (by norm_num)
    (by simp [hv])
  norm_num [abs_div, Real.log_div (abs_ne_zero.mpr hv) two_ne_zero] at h
  rw [Real.log_abs]
  linarith

/-- If `g` is supported in an interval of logarithmic length `a`, its normalized digamma
integral over all real frequencies is at least `(log (1/a) - C) ∫ ‖g‖²`. The constant is
independent of the location and length of the support interval. -/
theorem integral_re_digamma_mul_norm_mellin_sq_ge (ha : 0 < a) (hb : 0 < b)
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hs : tsupport g ⊆ Icc b (b * Real.exp a)) :
    (Real.log (1 / a) - (Real.log 2 + 20 + 1 / π)) * (∫ t, ‖g t‖ ^ 2) ≤
      1 / (2 * π) * ∫ v : ℝ, (digamma (1 / 4 + v / 2 * I)).re *
        ‖mellin g (1 / 2 + v * I)‖ ^ 2 := by
  have hsub : Icc b (b * Real.exp a) ⊆ Ioi 0 := Icc_subset_Ici_self.trans (Ici_subset_Ioi.mpr hb)
  have hpos := hs.trans hsub
  have h₂ := (hg.continuousOn.mono hsub).memLp_restrict_Icc (μ := volume) 2
  have hsupp := (subset_tsupport g).trans hs
  have hc : IsCompact (tsupport g ∩ Ioi 0) := by
    rw [inter_eq_self_of_subset_left hpos]
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hs
  obtain ⟨hi, hmass⟩ :=
    hg.continuousOn.integrable_and_integral_norm_mellin_one_half_add_mul_I_sq hc hpos
  have hbound := norm_mellin_one_half_add_mul_I_sq_le hb h₂ hsupp
  have h := log_sub_mul_integral_sub_le_integral_mul (one_div_pos.mpr ha)
    log_abs_sub_le_re_digamma_one_fourth_add_mul_I
    (ae_of_all _ fun v ↦ ⟨sq_nonneg _, hbound v⟩) hi
    (hg.integrable_re_digamma_mul_norm_mellin_sq hc)
  rw [hmass] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (2 * π)))
  apply le_of_eq
  field_simp
  ring

/-- **Local lower bound for the pole and archimedean terms** in Bombieri's (12.3).
For logarithmic support length at most `log 2`, the pole terms cost at most twice the
energy, leaving the leading `log (1/a)` of the digamma integral unchanged. -/
theorem log_sub_mul_integral_norm_sq_le_pole_add_archimedean (ha : 0 < a)
    (ha₂ : a ≤ Real.log 2) (hb : 0 < b) (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hs : tsupport g ⊆ Icc b (b * Real.exp a)) :
    (Real.log (1 / a) - (Real.log 2 + 22 + 1 / π + Real.log π)) * (∫ t, ‖g t‖ ^ 2) ≤
      (mellin g 0 * conj (mellin g 1) + mellin g 1 * conj (mellin g 0)).re -
        Real.log π * (∫ t, ‖g t‖ ^ 2) +
        1 / (2 * π) * ∫ v : ℝ, (digamma (1 / 4 + v / 2 * I)).re *
          ‖mellin g (1 / 2 + v * I)‖ ^ 2 := by
  have hmul : ‖mellin g 0‖ * ‖mellin g 1‖ ≤ ∫ t, ‖g t‖ ^ 2 := by
    refine (norm_mellin_zero_mul_norm_mellin_one_le hb ?_ ((subset_tsupport g).trans hs)).trans ?_
    · exact (hg.continuousOn.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ioi.mpr hb))).memLp_restrict_Icc 2
    refine mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) ?_
    rw [div_le_iff₀ hb]
    have h := Real.exp_le_exp.mpr ha₂
    rw [Real.exp_log (by norm_num)] at h
    nlinarith
  have hpole := neg_le_of_abs_le (abs_re_le_norm
    (mellin g 0 * conj (mellin g 1) + mellin g 1 * conj (mellin g 0)) |>.trans
    (norm_add_le _ _))
  simp only [norm_mul, norm_conj, mul_comm ‖mellin g 1‖] at hpole
  linarith only [hmul, hpole, integral_re_digamma_mul_norm_mellin_sq_ge ha hb hg hs]

/-! ### Weil's form on a short interval -/

/-- The constant part of the archimedean weight contributes `-log π ∫ ‖g‖²` after normalization. -/
private theorem integral_weilArchimedeanWeight_mul_norm_mellin_sq
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hc : IsCompact (tsupport g ∩ Ioi 0))
    (hs : tsupport g ⊆ Ioi 0) :
    (2 * π : ℂ)⁻¹ * (∫ v : ℝ, (weilArchimedeanWeight v : ℂ) *
      (↑(‖mellin g (1 / 2 + v * I)‖ ^ 2) : ℂ)) =
    ↑(1 / (2 * π) * (∫ v : ℝ, (digamma (1 / 4 + v / 2 * I)).re *
      ‖mellin g (1 / 2 + v * I)‖ ^ 2) - Real.log π * ∫ t, ‖g t‖ ^ 2 : ℝ) := by
  obtain ⟨hi, hmass⟩ :=
    hg.continuousOn.integrable_and_integral_norm_mellin_one_half_add_mul_I_sq hc hs
  simp_rw [weilArchimedeanWeight_apply, ← ofReal_mul, sub_mul]
  rw [integral_complex_ofReal, integral_sub (hg.integrable_re_digamma_mul_norm_mellin_sq hc)
    (hi.const_mul _), integral_const_mul, hmass]
  push_cast
  rw [mul_sub, one_div (2 * π : ℂ), mul_left_comm _ (Real.log π : ℂ),
    inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero] : (2 * π : ℂ) ≠ 0)]

/-- **Bombieri's (12.3)** in Mellin coordinates. For a `C¹` test on the positive ray supported in
`[b, 2b]`, the real part of Weil's form is the sum of the pole and archimedean contributions. -/
theorem _root_.ContDiffOn.re_weilForm_self_eq_pole_add_archimedean
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hs : tsupport g ⊆ Icc b (2 * b)) :
    (weilForm g g).re =
      (mellin g 0 * conj (mellin g 1) + mellin g 1 * conj (mellin g 0)).re -
        Real.log π * (∫ t, ‖g t‖ ^ 2) +
        1 / (2 * π) * ∫ v : ℝ, (digamma (1 / 4 + v / 2 * I)).re *
          ‖mellin g (1 / 2 + v * I)‖ ^ 2 := by
  by_cases hb : 0 < b
  case neg =>
    -- For a nonpositive endpoint the test can only be nonzero at zero.
    have hz (t : ℝ) (ht : t ≠ 0) : g t = 0 := by
      by_contra h
      obtain ⟨hl, hu⟩ := hs (subset_tsupport g h)
      grind
    have hm (s : ℂ) : mellin g s = 0 := by
      rw [mellin]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hz t (mem_Ioi.mp ht).ne']
    have he : (∫ t, ‖g t‖ ^ 2) = 0 := integral_eq_zero_of_ae (by
      filter_upwards [volume.ae_ne (0 : ℝ)] with t ht using by simp [hz t ht])
    simp [weilForm_def, hm, he]
  let φ := fun x ↦ ∫ t in Ioi 0, conj (g t) * g (x * t)
  have hpos : tsupport g ⊆ Ioi 0 := fun _ hx ↦ hb.trans_le (hs hx).1
  have hsg := (subset_tsupport g).trans hs
  have hc := isCompact_tsupport_inter_Ioi_of_support_inter_Ioi_subset_Icc hb
    (inter_subset_left.trans hsg)
  have hm := (hg.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    |>.mellinConvergent_of_isCompact_tsupport_inter_Ioi hc
  have hφ (s : ℂ) : mellin φ s = mellin g s * conj (mellin g (1 - conj s)) :=
    (hasMellin_integral_conj_mul_comp_mul (hm s) (hm _)).2
  have hsφ : Function.support φ ⊆ Icc (1 / 2) 2 := by
    have h := support_integral_conj_mul_comp_mul_subset_Icc hb hb.le
      (inter_subset_left.trans hsg) hsg
    rwa [div_mul_cancel_right₀ hb.ne', mul_div_cancel_right₀ _ hb.ne', ← one_div] at h
  obtain ⟨C, hC₀, hC⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le (N := 1) hg hc
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
  have hB (s : ℂ) (h : s.re ∈ Icc (-1 : ℝ) 2) : (1 + |s.im|) ^ 2 * ‖mellin φ s‖ ≤ C * C := by
    have h' := hC (1 - conj s) (by simp only [sub_re, one_re, conj_re, mem_Icc]; grind)
    rw [hφ, norm_mul, norm_conj, sq, mul_mul_mul_comm]
    simpa using mul_le_mul (hC s h) h' (by positivity) hC₀.le
  have hline (v : ℝ) : mellin φ (1 / 2 + v * I) = ↑(‖mellin g (1 / 2 + v * I)‖ ^ 2) := by
    have hv : 1 - conj (1 / 2 + v * I) = 1 / 2 + v * I := by simp [map_ofNat]; ring
    rw [hφ, hv, mul_conj', ofReal_pow]
  rw [weilForm_eq_tsum_mellin (fun s _ ↦ hm s) (fun s _ ↦ hm s),
    (riemannZeta_weilExplicitFormula_of_support_inter_Ioi_subset_Icc (φ := φ)
      (inter_subset_left.trans hsφ) hB).2,
    hφ 0, hφ 1]
  simp_rw [hline]
  rw [integral_weilArchimedeanWeight_mul_norm_mellin_sq hg hc hpos]
  simp only [_root_.map_zero, sub_zero, map_one, sub_self, add_re, ofReal_re]
  abel

/-- The uniform loss in the lower bound without an iterated logarithm for support of
logarithmic length at most `log 2`. -/
noncomputable def weilLocalPositivityConstant : ℝ := Real.log 2 + 22 + 1 / π + Real.log π

/-- Explicit value of the constant in the local positivity bound. -/
theorem weilLocalPositivityConstant_def :
    weilLocalPositivityConstant = Real.log 2 + 22 + 1 / π + Real.log π := (rfl)

/-- **Quantitative local positivity.** A test of class `C¹` on the positive ray, supported
in `[b, b exp a]` with `b > 0` and `a ≤ log 2`, satisfies the lower bound
`Re W(g, g) ≥ (log (1/a) - C) ∫ ‖g‖²`. For `a ≤ 0` only the zero test is possible. -/
theorem log_sub_mul_integral_norm_sq_le_re_weilForm_self (ha₂ : a ≤ Real.log 2)
    (hb : 0 < b) (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hs : tsupport g ⊆ Icc b (b * Real.exp a)) :
    (Real.log (1 / a) - weilLocalPositivityConstant) * (∫ t, ‖g t‖ ^ 2) ≤
      (weilForm g g).re := by
  rcases eq_or_ne g 0 with rfl | hne
  · simp [weilForm_def, mellin]
  have ha := hg.continuousOn.pos_of_tsupport_subset_Icc_mul_exp_of_ne_zero hb hs hne
  have h : Real.exp a ≤ 2 := (Real.exp_le_exp.mpr ha₂).trans_eq (Real.exp_log two_pos)
  have hs' := hs.trans (Icc_subset_Icc_right ((mul_le_mul_of_nonneg_left h hb.le).trans_eq
    (mul_comm b 2)))
  rw [weilLocalPositivityConstant_def, hg.re_weilForm_self_eq_pole_add_archimedean hs']
  exact log_sub_mul_integral_norm_sq_le_pole_add_archimedean ha ha₂ hb hg hs

/-- **Bombieri's Theorem 12.** A uniform lower bound for the real part of Weil's form on smooth
tests supported in an interval of logarithmic length `0 < a < log 2` on the positive ray. -/
theorem weilForm_re_ge_of_tsupport_subset_Icc :
    ∃ C : ℝ, ∀ a b : ℝ, 0 < a → a < Real.log 2 → 0 < b →
      ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → tsupport g ⊆ Icc b (b * Real.exp a) →
        (Real.log (1 / a) - Real.log (Real.log (1 / a)) - C) * (∫ t, ‖g t‖ ^ 2) ≤
          (weilForm g g).re := by
  refine ⟨weilLocalPositivityConstant - Real.log (Real.log (1 / Real.log 2)),
    fun a b ha ha₂ hb g hg hs ↦ ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _))
    (log_sub_mul_integral_norm_sq_le_re_weilForm_self ha₂.le hb
      (hg.of_le (by simp)).contDiffOn hs)
  have h₂ := Real.log_pos (one_lt_two (α := ℝ))
  have h₁ : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h := Real.log_le_log (Real.log_pos (one_lt_one_div h₂ h₁))
    (Real.log_le_log (one_div_pos.mpr h₂) (one_div_le_one_div_of_le ha ha₂.le))
  linarith

/-- **Yoshida's local positivity.** For sufficiently short logarithmic support, uniformly in its
location on the positive ray, `Re W(g, g) > 0` for every nonzero test `g` that is `C¹` there. -/
theorem exists_pos_forall_re_weilForm_self_pos :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, a < δ → 0 < b →
      ∀ g : ℝ → ℂ, ContDiffOn ℝ 1 g (Ioi 0) → tsupport g ⊆ Icc b (b * Real.exp a) →
        g ≠ 0 → 0 < (weilForm g g).re := by
  refine ⟨min (Real.log 2) (Real.exp (-weilLocalPositivityConstant)),
    lt_min (Real.log_pos one_lt_two) (Real.exp_pos _),
    fun a b hδ hb g hg hs hne ↦ ?_⟩
  have ha := hg.continuousOn.pos_of_tsupport_subset_Icc_mul_exp_of_ne_zero hb hs hne
  obtain ⟨ha₂, hsmall⟩ := lt_min_iff.mp hδ
  refine lt_of_lt_of_le (mul_pos ?_ ?_)
    (log_sub_mul_integral_norm_sq_le_re_weilForm_self ha₂.le hb hg hs)
  · rw [one_div, Real.log_inv]
    linarith only [(Real.log_lt_iff_lt_exp ha).mpr hsmall]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hcont := hg.continuousOn.continuous_of_tsupport_subset isOpen_Ioi
    (fun _ ht ↦ hb.trans_le (hs ht).1)
  have hc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hs
  exact (hcont.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (by rw [sq]; exact hc.norm.mul_right)
    (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

end TauCeti.LFunctions
