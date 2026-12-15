/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.MellinTransform.Convolution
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

## Main definitions

* `TauCeti.LFunctions.weilForm`: Weil's form `W(g, h)`.

## Main results

* `TauCeti.LFunctions.weilForm_conj_symm`: `conj (W(h, g)) = W(g, h)`.
* `TauCeti.LFunctions.weilForm_self_im`, `TauCeti.LFunctions.weilForm_self_ofReal_re`: `W(g, g)`
  is real.
* `TauCeti.LFunctions.summable_weilForm`: the family defining `W(g, h)` is summable for test
  functions of total smoothness at least `2` with compact support in `(0, ∞)`.
* `TauCeti.LFunctions.weilForm_eq_tsum_mellin`: `W(g, h)` is the sum over the zeros of the Mellin
  transform of the autocorrelation of `g` against `h`.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), 183–233, §3, (3.1).
* J. C. Lagarias, *Li coefficients for automorphic L-functions*, Ann. Inst. Fourier 57 (2007),
  arXiv:math/0404394, (3.1).
-/

public section

open Complex ComplexConjugate Set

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
  let e : ℂ ≃ ℂ := ⟨fun ρ ↦ 1 - conj ρ, fun ρ ↦ 1 - conj ρ, fun ρ ↦ by simp, fun ρ ↦ by simp⟩
  rw [weilForm_def, weilForm_def, conj_tsum,
    ← e.tsum_eq fun ρ ↦ (zetaZeroMult ρ : ℂ) * (mellin g ρ * conj (mellin h (1 - conj ρ)))]
  refine tsum_congr fun ρ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, zetaZeroMult_one_sub_conj, map_mul, map_natCast, conj_conj,
    map_sub, map_one, sub_sub_cancel]
  ring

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
  have hs : Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / (1 + ρ.im ^ 2) := by
    simpa only [← zetaZeroMult_def] using riemannZeta_zeros_summable_ordinate
  refine (hs.mul_left (Cg * Ch)).of_norm_bounded fun ρ ↦ ?_
  rcases eq_or_ne (zetaZeroMult ρ) 0 with hρ | hρ
  · simp [hρ]
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hρ
  -- both transforms are evaluated on the critical strip, at points of ordinate `±Im ρ`
  have hgρ := hCg ρ ⟨h0.le, h1.le⟩
  have hhρ := hCh (1 - conj ρ) (by simp only [sub_re, one_re, conj_re, mem_Icc]; grind)
  simp only [sub_im, one_im, conj_im, zero_sub, neg_neg] at hhρ
  have hA : 1 + ρ.im ^ 2 ≤ (1 + |ρ.im|) ^ (N + M) :=
    calc 1 + ρ.im ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by nlinarith [abs_nonneg ρ.im, sq_abs ρ.im]
      _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg ρ.im]) hNM
  have key : ‖mellin g ρ‖ * ‖mellin h (1 - conj ρ)‖ * (1 + ρ.im ^ 2) ≤ Cg * Ch :=
    calc _ ≤ ‖mellin g ρ‖ * ‖mellin h (1 - conj ρ)‖ * (1 + |ρ.im|) ^ (N + M) := by gcongr
      _ = ((1 + |ρ.im|) ^ N * ‖mellin g ρ‖) * ((1 + |ρ.im|) ^ M * ‖mellin h (1 - conj ρ)‖) := by
        ring
      _ ≤ Cg * Ch := by gcongr
  rw [norm_mul, norm_mul, norm_conj, Complex.norm_natCast, mul_div_assoc',
    le_div_iff₀ (by positivity)]
  calc (zetaZeroMult ρ : ℝ) * (‖mellin g ρ‖ * ‖mellin h (1 - conj ρ)‖) * (1 + ρ.im ^ 2) =
        zetaZeroMult ρ * (‖mellin g ρ‖ * ‖mellin h (1 - conj ρ)‖ * (1 + ρ.im ^ 2)) := by ring
    _ ≤ zetaZeroMult ρ * (Cg * Ch) := by gcongr
    _ = _ := by ring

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

end TauCeti.LFunctions
