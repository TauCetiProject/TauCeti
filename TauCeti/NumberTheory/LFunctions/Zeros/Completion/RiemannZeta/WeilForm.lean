/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
public import TauCeti.Analysis.MellinTransform.SmoothCutoff
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.MellinTransform.Convolution.Basic
import TauCeti.Analysis.MellinTransform.Decay

/-!
# Weil's quadratic form on the zeros of the Riemann zeta function

For functions `g, h : ℝ → ℂ` on `(0, ∞)` with Mellin transforms `𝓜g = mellin g`, `𝓜h = mellin h`,
Weil's form in Bombieri's normalization is the sum over the nontrivial zeros `ρ` of `ζ`, counted
with their multiplicities `m_ρ = TauCeti.LFunctions.zetaZeroMult ρ`,
`W(g, h) = ∑_ρ m_ρ 𝓜g(ρ) conj (𝓜h(1 - conj ρ))`.
Weil's criterion says that the Riemann hypothesis holds exactly when `W(g, g) ≥ 0` for all smooth
`g` with compact support in `(0, ∞)`, and Yoshida's local positivity bounds `Re W(g, g)` from
below when the support of `g` is short.

The reflection `ρ ↦ 1 - conj ρ` in the critical line permutes the zeros with their multiplicities
and exchanges the two transforms, so `W` is Hermitian: `conj (W(h, g)) = W(g, h)`, and `W(g, g)` is
real. If `g` and `h` are of class `C^N` and `C^M` on `(0, ∞)` with compact closed support there and
`N + M ≥ 2`, the Mellin transforms decay on the critical strip fast enough that the family
defining `W(g, h)` is summable. Finally `𝓜g(s) conj (𝓜h(1 - conj s))` is the Mellin transform of the
autocorrelation `x ↦ ∫₀^∞ conj (h t) g(xt) dt`, so `W(g, h)` is the sum over the zeros of the Mellin
transform of a single function, the form in which it enters Weil's explicit formula.
If either argument is zero, the form vanishes.

Under the Riemann hypothesis every zero is fixed by `ρ ↦ 1 - conj ρ`, so `W(g, g)` is the sum of
the nonnegative terms `m_ρ ‖𝓜g(ρ)‖²`. These terms are summable for `C¹` functions with compact
positive closed support even without the Riemann hypothesis.

In the other direction, smoothing does not lose negative
values: Mellin convolution with the delta spikes `ν_ε` of `TauCeti.deltaSpike` multiplies the
transforms by `mellin ν (εs)`, which is bounded on the critical strip and tends to the
`dx/x`-mass `c` of `ν`, so `W(ν_ε ⋆ g, ν_ε ⋆ h) → c² W(g, h)` as `ε → 0⁺`, for `ν` vanishing on
`(0, ∞)` off some `[a, b]` with `0 < a` and with `x ↦ ν x / x` integrable on `(0, ∞)`, whenever
`g` and `h` are Mellin convergent on the open critical strip and the family defining `W(g, h)` is
summable.

## Main definitions

* `TauCeti.LFunctions.weilForm`: Weil's form `W(g, h)`.

## Main results

* `TauCeti.LFunctions.weilForm_conj_symm`: `conj (W(h, g)) = W(g, h)`.
* `TauCeti.LFunctions.weilForm_zero_left`, `TauCeti.LFunctions.weilForm_zero_right`:
  `W(0, g) = W(g, 0) = 0`.
* `TauCeti.LFunctions.weilForm_self_im`, `TauCeti.LFunctions.weilForm_self_ofReal_re`: `W(g, g)`
  is real.
* `TauCeti.LFunctions.summable_weilForm`: the family defining `W(g, h)` is summable for test
  functions of total smoothness at least `2` with compact support in `(0, ∞)`.
* `TauCeti.LFunctions.weilForm_eq_tsum_mellin`: `W(g, h)` is the sum over the zeros of the Mellin
  transform of the autocorrelation of `g` against `h`.
* `ContDiffOn.summable_zetaZeroMult_mul_norm_mellin_sq`: the squared norms of the Mellin
  transform of a `C¹` function with compact positive closed support are summable over the zeros
  with multiplicity.
* `TauCeti.LFunctions.weilForm_self_eq_tsum_of_riemannHypothesis`,
  `TauCeti.LFunctions.re_weilForm_self_nonneg_of_riemannHypothesis`: under the Riemann hypothesis
  `W(g, g) = ∑_ρ m_ρ ‖𝓜g(ρ)‖²`, so `Re W(g, g) ≥ 0`, for every `g`.
* `TauCeti.LFunctions.tendsto_weilForm_mellinConv_deltaSpike`: as `ε → 0⁺`, Weil's form at the
  Mellin convolutions of `g` and `h` with the delta spikes `ν_ε` tends to `c² W(g, h)`.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), 183–233, §3, (3.1), and the proof of Theorem 1,
  pp. 191–193.
* J. C. Lagarias, *Li coefficients for automorphic L-functions*, Ann. Inst. Fourier 57 (2007),
  arXiv:math/0404394, (3.1).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Set Topology

namespace TauCeti.LFunctions

/-- Weil's quadratic form in Bombieri's normalization:
`W(g, h) = ∑_ρ m_ρ 𝓜g(ρ) conj (𝓜h(1 - conj ρ))`, summed over the nontrivial zeros of `ζ` with
their multiplicities `m_ρ = zetaZeroMult ρ`, where `𝓜g = mellin g`. -/
noncomputable def weilForm (g h : ℝ → ℂ) : ℂ :=
  ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * (mellin g ρ * conj (mellin h (1 - conj ρ)))

/-- Unfolding of `weilForm`. -/
theorem weilForm_def (g h : ℝ → ℂ) :
    weilForm g h = ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * (mellin g ρ * conj (mellin h (1 - conj ρ))) :=
  (rfl)

/-- Weil's form is Hermitian: `conj (W(h, g)) = W(g, h)`, for all `g` and `h`. -/
@[simp]
theorem weilForm_conj_symm (g h : ℝ → ℂ) : conj (weilForm h g) = weilForm g h := by
  have h := tsum_zetaZeroMult_smul_one_sub_conj fun ρ ↦ mellin g ρ * conj (mellin h (1 - conj ρ))
  simp only [nsmul_eq_mul] at h
  rw [weilForm_def, weilForm_def, conj_tsum, ← h]
  refine tsum_congr fun ρ ↦ ?_
  simp only [map_mul, map_natCast, conj_conj, map_sub, map_one, sub_sub_cancel]
  ring

/-- Weil's form vanishes when its first argument is zero. -/
@[simp, to_fun (attr := simp) weilForm_fun_zero_left]
theorem weilForm_zero_left (g : ℝ → ℂ) : weilForm 0 g = 0 := by
  simp [weilForm_def]

/-- Weil's form vanishes when its second argument is zero. -/
@[simp, to_fun (attr := simp) weilForm_fun_zero_right]
theorem weilForm_zero_right (g : ℝ → ℂ) : weilForm g 0 = 0 := by
  rw [← weilForm_conj_symm, weilForm_zero_left, map_zero]

/-- The diagonal value `W(g, g)` of Weil's form is real. -/
@[simp]
theorem weilForm_self_im (g : ℝ → ℂ) : (weilForm g g).im = 0 :=
  conj_eq_iff_im.mp (weilForm_conj_symm g g)

/-- The diagonal value `W(g, g)` of Weil's form is the real number `Re W(g, g)`. -/
theorem weilForm_self_ofReal_re (g : ℝ → ℂ) : ((weilForm g g).re : ℂ) = weilForm g g :=
  conj_eq_iff_re.mp (weilForm_conj_symm g g)

/-- The family defining Weil's form `W(g, h)` is summable when `g` and `h` are of class `C^N` and
`C^M` on `(0, ∞)`, `N + M ≥ 2`, and the positive closed supports `tsupport g ∩ Ioi 0` and
`tsupport h ∩ Ioi 0` are compact. This covers smooth `g` and `h` with compact support in
`(0, ∞)`. -/
theorem summable_weilForm {g h : ℝ → ℂ} {N M : ℕ} (hNM : 2 ≤ N + M)
    (hg : ContDiffOn ℝ N g (Ioi 0)) (hgc : IsCompact (tsupport g ∩ Ioi 0))
    (hh : ContDiffOn ℝ M h (Ioi 0)) (hhc : IsCompact (tsupport h ∩ Ioi 0)) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) * (mellin g ρ * conj (mellin h (1 - conj ρ))) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le hg hgc (isCompact_Icc
    (a := (0 : ℝ)) (b := 1))
  obtain ⟨Ch, -, hCh⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le hh hhc (isCompact_Icc
    (a := (0 : ℝ)) (b := 1))
  refine (summable_zetaZeroMult_smul_of_one_add_abs_im_sq_mul_norm_le (C := Cg * Ch)
    fun ρ hρ ↦ ?_).congr fun ρ ↦ nsmul_eq_mul _ _
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hρ
  -- both transforms are evaluated on the critical strip, at points of ordinate `±Im ρ`
  have hgρ := hCg ρ ⟨h0.le, h1.le⟩
  have hhρ := hCh (1 - conj ρ) (by simp only [sub_re, one_re, conj_re, mem_Icc]; grind)
  simp only [sub_im, one_im, conj_im, zero_sub, neg_neg] at hhρ
  have hA : (1 + |ρ.im|) ^ 2 ≤ (1 + |ρ.im|) ^ (N + M) :=
    pow_le_pow_right₀ (by linarith [abs_nonneg ρ.im]) hNM
  rw [norm_mul, norm_conj]
  calc _ ≤ (1 + |ρ.im|) ^ (N + M) * (‖mellin g ρ‖ * ‖mellin h (1 - conj ρ)‖) := by gcongr
    _ = ((1 + |ρ.im|) ^ N * ‖mellin g ρ‖) * ((1 + |ρ.im|) ^ M * ‖mellin h (1 - conj ρ)‖) := by
      ring
    _ ≤ Cg * Ch := by gcongr

/-- Weil's form `W(g, h)` is the sum over the zeros of the Mellin transform of the autocorrelation
`x ↦ ∫₀^∞ conj (h t) g(xt) dt`, provided the Mellin transforms of `g` and `h` converge absolutely
on the open critical strip. -/
theorem weilForm_eq_tsum_mellin {g h : ℝ → ℂ}
    (hg : ∀ s : ℂ, s.re ∈ Ioo 0 1 → MellinConvergent g s)
    (hh : ∀ s : ℂ, s.re ∈ Ioo 0 1 → MellinConvergent h s) :
    weilForm g h = ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) *
      mellin (fun x ↦ ∫ t in Ioi 0, conj (h t) * g (x * t)) ρ := by
  refine tsum_congr fun ρ ↦ ?_
  rcases eq_or_ne (zetaZeroMult ρ) 0 with hρ | hρ
  · simp [hρ]
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hρ
  rw [(hasMellin_integral_conj_mul_comp_mul (hg ρ ⟨h0, h1⟩)
    (hh _ (by simp only [sub_re, one_re, conj_re, mem_Ioo]; grind))).2]

/-- For a `C¹` function on the positive ray with values in a normed complex space and compact
positive closed support, the Mellin transform is square summable over the nontrivial zeros,
counted with multiplicity. -/
theorem _root_.ContDiffOn.summable_zetaZeroMult_mul_norm_mellin_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℝ → E}
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hc : IsCompact (tsupport g ∩ Ioi 0)) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * ‖mellin g ρ‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le (N := 1) hg hc
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  simp only [← nsmul_eq_mul]
  refine summable_zetaZeroMult_smul_of_one_add_abs_im_sq_mul_norm_le (C := C ^ 2) fun ρ hρ ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa using hC ρ (Ioo_subset_Icc_self (re_mem_Ioo_of_zetaZeroMult_ne_zero hρ))) 2

/-- Under the Riemann hypothesis, Weil's form on the diagonal is the sum
`W(g, g) = ∑_ρ m_ρ ‖𝓜g(ρ)‖²` over the zeros, for every `g`: each zero is fixed by the reflection
`ρ ↦ 1 - conj ρ` in the critical line. -/
theorem weilForm_self_eq_tsum_of_riemannHypothesis (hRH : RiemannHypothesis) (g : ℝ → ℂ) :
    weilForm g g = ((∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * ‖mellin g ρ‖ ^ 2 : ℝ) : ℂ) := by
  rw [weilForm_def, ofReal_tsum]
  refine tsum_congr fun ρ ↦ ?_
  rcases eq_or_ne (zetaZeroMult ρ) 0 with hm | hm
  · simp [hm]
  rw [one_sub_conj_eq_of_riemannHypothesis hRH hm, mul_conj, normSq_eq_norm_sq]
  push_cast
  ring

/-- Under the Riemann hypothesis, `Re W(g, g) ≥ 0` for every `g`. -/
theorem re_weilForm_self_nonneg_of_riemannHypothesis (hRH : RiemannHypothesis) (g : ℝ → ℂ) :
    0 ≤ (weilForm g g).re := by
  rw [weilForm_self_eq_tsum_of_riemannHypothesis hRH, ofReal_re]
  exact tsum_nonneg fun ρ ↦ by positivity

/-- **Smoothing Weil's form by delta spikes.** Let `ν` vanish on `(0, ∞)` off `[a, b]` with
`0 < a`, with `x ↦ ν x / x` integrable on `(0, ∞)` and `dx/x`-mass `c = ∫_{(0,∞)} ν x / x dx`. Let
`g` and `h` be Mellin convergent on the open critical strip, with the family defining `W(g, h)`
summable. Then, as `ε → 0⁺`, Weil's form at the Mellin convolutions of `g` and `h` with the delta
spikes `ν_ε` tends to `c² W(g, h)`. -/
theorem tendsto_weilForm_mellinConv_deltaSpike {ν : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hνs : Function.support ν ∩ Ioi 0 ⊆ Icc a b) (hνi : IntegrableOn (fun x ↦ ν x / x) (Ioi 0))
    {g h : ℝ → ℂ} (hg : ∀ s : ℂ, s.re ∈ Ioo 0 1 → MellinConvergent g s)
    (hh : ∀ s : ℂ, s.re ∈ Ioo 0 1 → MellinConvergent h s)
    (hgh : Summable fun ρ : ℂ ↦
      (zetaZeroMult ρ : ℂ) * (mellin g ρ * conj (mellin h (1 - conj ρ)))) :
    Tendsto (fun ε ↦ weilForm (mellinConv (fun x ↦ (deltaSpike ν ε x : ℂ)) g)
        (mellinConv (fun x ↦ (deltaSpike ν ε x : ℂ)) h)) (𝓝[>] 0)
      (𝓝 (((∫ x in Ioi 0, ν x / x : ℝ) : ℂ) ^ 2 * weilForm g h)) := by
  set φ : ℝ → ℝ → ℂ := fun ε x ↦ (deltaSpike ν ε x : ℂ)
  have hrefl (ρ : ℂ) : (1 - conj ρ).re = 1 - ρ.re := by simp
  -- At a zero, the transforms of the convolutions factor through those of the spikes.
  have hfac : ∀ ε > 0, ∀ ρ : ℂ, zetaZeroMult ρ ≠ 0 →
      (zetaZeroMult ρ : ℂ) * (mellin (mellinConv (φ ε) g) ρ *
        conj (mellin (mellinConv (φ ε) h) (1 - conj ρ))) =
      mellin (φ ε) ρ * conj (mellin (φ ε) (1 - conj ρ)) *
        ((zetaZeroMult ρ : ℂ) * (mellin g ρ * conj (mellin h (1 - conj ρ)))) := by
    intro ε hε ρ hρ
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hρ
    have hφ (s : ℂ) : MellinConvergent (φ ε) s :=
      (mellinConvergent_deltaSpike_iff hε).mpr
        (mellinConvergent_ofReal_of_support_inter_Ioi_subset_Icc ha hνs hνi _)
    rw [(hasMellin_mellinConv (hφ ρ) (hg ρ ⟨h0, h1⟩)).2,
      (hasMellin_mellinConv (hφ _) (hh _ (by rw [hrefl]; constructor <;> linarith))).2, map_mul]
    ring
  simp only [weilForm_def]
  rw [← tsum_mul_left]
  -- Dominate each term by `C²` times the corresponding term of `W(g, h)`, with `C` the bound on
  -- the spikes.
  refine tendsto_tsum_of_dominated_convergence (bound := fun ρ ↦
      (max 1 b * ∫ x in Ioi 0, |ν x / x|) ^ 2 *
        ‖(zetaZeroMult ρ : ℂ) * (mellin g ρ * conj (mellin h (1 - conj ρ)))‖)
    ((summable_norm_iff.mpr hgh).mul_left _) (fun ρ ↦ ?_) ?_
  · rcases eq_or_ne (zetaZeroMult ρ) 0 with hm | hm
    · simp [hm]
    have hconj := (continuous_conj.tendsto _).comp
      (tendsto_mellin_deltaSpike ha hνs (1 - conj ρ))
    rw [conj_ofReal] at hconj
    rw [sq]
    refine (((tendsto_mellin_deltaSpike ha hνs ρ).mul hconj).mul_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Function.comp_apply, hfac ε hε ρ hm]
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε ρ
    rcases eq_or_ne (zetaZeroMult ρ) 0 with hm | hm
    · simp [hm]
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    have hC1 := norm_mellin_deltaSpike_le hνs hνi hε.1.le hε.2 h0.le h1.le
    have hC2 := norm_mellin_deltaSpike_le hνs hνi hε.1.le hε.2 (s := 1 - conj ρ)
      (by rw [hrefl]; linarith) (by rw [hrefl]; linarith)
    rw [hfac ε hε.1 ρ hm, norm_mul _ ((zetaZeroMult ρ : ℂ) * _), norm_mul, norm_conj, sq]
    gcongr

end TauCeti.LFunctions
