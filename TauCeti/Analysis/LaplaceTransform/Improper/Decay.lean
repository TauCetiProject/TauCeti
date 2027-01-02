/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.LaplaceTransform.Improper.Abscissa
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Asymptotics.VectorPolynomial
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.LaplaceTransform.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The improper Laplace transform at infinity

Let `f : ℝ → E` take values in a complex Banach space, and suppose that its improper Laplace
integral converges at some point `s₀`. This file describes the size of `improperLaplace f s` as
`|s| → ∞`.

* In every sector `δ |s - z₀| ≤ Re (s - z₀)` with `δ > 0`, the transform tends to `0`. The vertex
  `z₀` is arbitrary: far out, the sector lies in a slightly wider sector with vertex `s₀`.
* On vertical lines, and uniformly in a closed half-plane `Re s ≥ Re s₀ + ε` with `ε > 0`, the
  transform is `o(|Im s|)`.
* If the integral converges absolutely at `s₀`, the transform tends to `0` in the whole closed
  half-plane `Re s ≥ Re s₀`.

For a conditionally convergent integral the sector in the first statement cannot be replaced by a
half-plane: the transform of `eᵗ sin (eᵗ)`, which has abscissa of convergence `0`, is unbounded on
the vertical lines `Re s = x` with `0 < x < 1/2`.

As a consequence, no nonzero polynomial is a Laplace transform.

The first two statements have a common proof. The truncated transform `∫₀^T e^{-st} f(t) dt` tends
to `0` in every closed half-plane, because `f` is integrable on `[0, T]`. With
`d = Re (s - s₀) > 0`, its distance to `improperLaplace f s` is at most
`C (1 + ‖s - s₀‖ / d) e^{-dT}`. In a sector the quotient `‖s - s₀‖ / d` is bounded and `d → ∞`, so
`T = 1` suffices. In the half-plane `d ≥ ε` the quotient is `O(|Im s|)`, and the constant is as
small as desired once `T` is large.

## Main results

* `TauCeti.ImproperLaplaceConvergent.isLittleO_sub_truncation_sector`: the truncation error decays
  faster than every power in sectors.
* `TauCeti.ImproperLaplaceConvergent.tendsto_improperLaplace_sector`: decay in sectors.
* `TauCeti.ImproperLaplaceConvergent.tendsto_improperLaplace_ofReal_atTop`: decay along the positive
  real axis.
* `TauCeti.HasLaplace.tendsto_improperLaplace_cocompact`: decay in a closed half-plane of absolute
  convergence.
* `TauCeti.ImproperLaplaceConvergent.eq_zero_of_eventually_improperLaplace_eq_eval`: a polynomial
  that agrees with a Laplace transform at all large real points is `0`.
* `TauCeti.ImproperLaplaceConvergent.exists_forall_norm_improperLaplace_le_mul_abs_im`: the bound
  `o(|Im s|)`, uniform in `Re s ≥ Re s₀ + ε`.
* `TauCeti.isLittleO_improperLaplace_vertical`: the bound `o(|y|)` on each vertical line in the
  half-plane of convergence.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §23, Theorem 23.2 and its Supplement, p. 141, Theorems 23.6–23.8, pp. 145–147. Doetsch
  splits the integral `∫₀^∞ e^{-st} f(t) dt` itself; the proof here uses the bound for the error of
  the truncated transforms.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>, commit `33d8c89`), file
  `SFIT/Laplace/Growth.lean`, also proves decay in sectors and in a half-plane of absolute
  convergence, the `o(|Im s|)` bound and the corollary on polynomials. Its proofs are different:
  they estimate the absolutely convergent transform of the primitive `t ↦ ∫₀^t e^{-s₀u} f(u) du`
  and use the Riemann–Lebesgue lemma, and the `o(|Im s|)` bound there uses the decay in sectors.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s₀ : ℂ} {F₀ : E}

/-! ### Decay in sectors -/

/-- In a sector `δ |s| ≤ Re s`, the improper transform differs from the transform truncated at
`T > 0` by less than every power of `|s|`. -/
theorem ImproperLaplaceConvergent.isLittleO_sub_truncation_sector
    (hf : ImproperLaplaceConvergent f s₀) {δ : ℝ} (hδ : 0 < δ) {T : ℝ} (hT : 0 < T) (p : ℝ) :
    (fun s : ℂ ↦ improperLaplace f s - ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t)
      =o[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}] fun s ↦ ‖s‖ ^ p := by
  have h := hf.hasImproperLaplace
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (C * (1 + 4 / δ)) ?_)
    ((isLittleO_exp_neg_mul_rpow_atTop (mul_pos (half_pos hδ) hT) p).comp_tendsto hnorm)
  filter_upwards [hnorm.eventually_gt_atTop 0, hnorm.eventually_ge_atTop ‖s₀‖,
    hnorm.eventually_ge_atTop (2 * ‖s₀‖ / δ), mem_inf_of_right (mem_principal_self _)]
    with s hs hs1 hs2 hsδ
  -- far out in the sector, `Re (s - s₀) ≥ δ |s| / 2` and `|s - s₀| ≤ 2 |s|`
  rw [div_le_iff₀ hδ] at hs2
  have hre : s₀.re + δ / 2 * ‖s‖ ≤ s.re := by
    linarith [hsδ, re_le_norm s₀]
  refine (h.norm_improperLaplace_sub_intervalIntegral_le hC (mul_pos (half_pos hδ) hs) hre
    (R := 2 * ‖s‖) ((norm_sub_le s s₀).trans (by linarith)) hT.le).trans_eq ?_
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 2
  · field_simp
    norm_num
  · ring

/-- **Decay in sectors** (Doetsch, Theorem 23.2 and its Supplement). If the improper Laplace
integral of `f` converges at some point, then `improperLaplace f s → 0` as `|s| → ∞` in every
sector `δ |s - z₀| ≤ Re (s - z₀)` with `δ > 0` and arbitrary vertex `z₀`. -/
theorem ImproperLaplaceConvergent.tendsto_improperLaplace_sector
    (hf : ImproperLaplaceConvergent f s₀) (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (improperLaplace f) (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s - z₀‖ ≤ (s - z₀).re})
      (𝓝 0) := by
  have h := hf.hasImproperLaplace
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  set l := cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s - z₀‖ ≤ (s - z₀).re}
  -- the sector lies in `|arg (s - z₀)| ≤ arccos (min δ 1)`, and `arccos (min δ 1) < π / 2`
  have hd : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨θ, hθ', hθ⟩ := exists_between (Real.arccos_lt_pi_div_two.mpr hd)
  have hz₀ : Tendsto (fun s : ℂ ↦ s - z₀) l
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ Real.arccos (min δ 1)}) := by
    simp only [l, ← Metric.cobounded_eq_cocompact]
    refine (tendsto_sub_const_cobounded z₀).inf (tendsto_principal_principal.mpr fun s hs ↦
      abs_le.mpr ((arg_mem_Icc_iff_norm_mul_cos_le_re
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩).mpr (le_trans ?_ hs)))
    rw [Real.cos_arccos (by linarith) (min_le_right _ _), mul_comm]
    gcongr
    exact min_le_left _ _
  -- far out, it lies in the wider sector `|arg (s - s₀)| ≤ θ` with vertex `s₀`
  have hs₀ : Tendsto (fun s : ℂ ↦ s - s₀) l (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ θ}) := by
    simpa [Function.comp_def] using
      (tendsto_add_const_cobounded_sector (z₀ - s₀) hθ').comp hz₀
  have hre : Tendsto (fun s : ℂ ↦ (s - s₀).re) l atTop :=
    (tendsto_re_cobounded_inf_principal_abs_arg_le hθ).comp hs₀
  -- there `‖s - s₀‖` is at most a constant multiple of `Re (s - s₀)`
  obtain ⟨K, hK⟩ := (((isTheta_re_norm_principal_abs_arg_le hθ).isBigO_symm.mono
    inf_le_right).comp_tendsto hs₀).bound
  have hpos := hre.eventually_gt_atTop 0
  -- the truncated transform at `T = 1` tends to `0`
  have htrunc : Tendsto (fun s : ℂ ↦ ∫ t in (0 : ℝ)..1, cexp (-s * t) • f t) l (𝓝 0) := by
    refine (tendsto_intervalIntegral_smul_cexp_neg_mul_cocompact zero_le_one
      (h.locallyIntegrableOn.integrableOn_Ioc_of_Ici 1) s₀.re).mono_left
        (le_inf inf_le_left (le_principal_iff.mpr ?_))
    filter_upwards [hpos] with s hs
    exact (sub_pos.mp (by simpa using hs)).le
  -- so does the error of the truncation
  have herr : Tendsto (fun s : ℂ ↦ C * (1 + K) * Real.exp (-(s - s₀).re)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hre).const_mul (C * (1 + K))
  have hdiff : Tendsto (fun s : ℂ ↦ improperLaplace f s -
      ∫ t in (0 : ℝ)..1, cexp (-s * t) • f t) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hK, hpos] with s hs hs0
    refine (h.norm_improperLaplace_sub_intervalIntegral_le hC hs0 (by simp)
      (R := K * (s - s₀).re) ?_ zero_le_one).trans_eq ?_
    · simpa [-sub_re, abs_of_pos hs0] using hs
    · rw [mul_div_cancel_right₀ _ hs0.ne', mul_one]
  simpa using hdiff.add htrunc

/-- **Decay along the positive real axis.** If the improper Laplace integral of `f` converges at
some point, then `improperLaplace f x → 0` as `x → +∞` through real values. -/
theorem ImproperLaplaceConvergent.tendsto_improperLaplace_ofReal_atTop
    (hf : ImproperLaplaceConvergent f s₀) :
    Tendsto (fun x : ℝ ↦ improperLaplace f x) atTop (𝓝 0) := by
  refine (hf.tendsto_improperLaplace_sector 0 one_pos).comp (tendsto_inf.mpr
    ⟨Metric.cobounded_eq_cocompact (α := ℂ) ▸ RCLike.tendsto_ofReal_atTop_cobounded ℂ,
      tendsto_principal.mpr ?_⟩)
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp [abs_of_nonneg hx]

/-- **Decay in a half-plane of absolute convergence** (Doetsch, Theorems 23.6 and 23.7). If the
Laplace integral of `f` converges absolutely at `s₀`, then `improperLaplace f s → 0` as `|s| → ∞`
in the whole closed half-plane `Re s₀ ≤ Re s`. -/
theorem HasLaplace.tendsto_improperLaplace_cocompact (h : HasLaplace f s₀ F₀) :
    Tendsto (improperLaplace f) (cocompact ℂ ⊓ 𝓟 {s : ℂ | s₀.re ≤ s.re}) (𝓝 0) :=
  h.tendsto_integral_Ioi_cocompact.congr' <| eventually_inf_principal.mpr <| .of_forall
    fun _ hs ↦ (h.integrableOn_of_re_le hs).hasLaplace.hasImproperLaplace.improperLaplace_eq.symm

/-- **Nonzero polynomials are not Laplace transforms.** If the improper Laplace integral of `f`
converges at some point and `improperLaplace f` agrees with a polynomial at all large real points,
then the polynomial is `0`. -/
theorem ImproperLaplaceConvergent.eq_zero_of_eventually_improperLaplace_eq_eval {f : ℝ → ℂ}
    (hf : ImproperLaplaceConvergent f s₀) {p : Polynomial ℂ}
    (hp : ∀ᶠ x : ℝ in atTop, improperLaplace f x = p.eval (x : ℂ)) : p = 0 := by
  have hlim : Tendsto (fun x : ℝ ↦ p.eval (x : ℂ)) atTop (𝓝 0) :=
    hf.tendsto_improperLaplace_ofReal_atTop.congr' hp
  refine Polynomial.leadingCoeff_eq_zero.mp (eq_zero_of_tendsto_sum_pow_smul
    (RCLike.tendsto_ofReal_atTop_cobounded ℂ) (a := p.coeff)
    (tendsto_map'_iff.mpr (hlim.congr fun x ↦ ?_)) _ p.natDegree.lt_succ_self)
  simp [Polynomial.eval_eq_sum_range, mul_comm]

/-! ### Growth on vertical lines -/

/-- In the half-plane `Re (s - s₀) ≥ ε`, the factor `1 + ‖s - s₀‖ / Re (s - s₀)` in the error of a
truncated transform is `O(|Im s|)`. -/
private theorem one_add_norm_sub_div_re_sub_le {s : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hd : ε ≤ (s - s₀).re) (hs : ε ≤ |s.im|) (hs₀ : |s₀.im| ≤ |s.im|) :
    1 + ‖s - s₀‖ / (s - s₀).re ≤ 4 / ε * |s.im| := by
  have hd0 : 0 < (s - s₀).re := hε.trans_le hd
  have hnorm : ‖s - s₀‖ ≤ (s - s₀).re + 2 * |s.im| := by
    have h1 := norm_le_abs_re_add_abs_im (s - s₀)
    have h2 : |(s - s₀).im| ≤ |s.im| + |s₀.im| := by rw [sub_im]; exact abs_sub _ _
    rw [abs_of_pos hd0] at h1
    linarith
  calc 1 + ‖s - s₀‖ / (s - s₀).re
      ≤ 1 + ((s - s₀).re + 2 * |s.im|) / (s - s₀).re := by gcongr
    _ = 2 + 2 * |s.im| / (s - s₀).re := by field_simp; ring
    _ ≤ 2 * (|s.im| / ε) + 2 * |s.im| / ε := by
      gcongr
      linarith [(one_le_div hε).mpr hs]
    _ = 4 / ε * |s.im| := by ring

/-- **Growth on vertical lines** (Doetsch, Theorem 23.8). If the improper Laplace integral of `f`
converges at `s₀`, then `improperLaplace f s = o(|Im s|)` as `|Im s| → ∞`, uniformly in the closed
half-plane `Re s ≥ Re s₀ + ε` for every `ε > 0`. -/
theorem ImproperLaplaceConvergent.exists_forall_norm_improperLaplace_le_mul_abs_im
    (hf : ImproperLaplaceConvergent f s₀) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ Y : ℝ, ∀ s : ℂ, s₀.re + ε ≤ s.re → Y ≤ |s.im| → ‖improperLaplace f s‖ ≤ η * |s.im| := by
  have h := hf.hasImproperLaplace
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  -- choose `T` such that the error of the truncation at `T` is at most `(η / 2) |Im s|`
  obtain ⟨T, hTη, hT⟩ := (((Real.tendsto_const_mul_exp_neg_mul_atTop (C * (4 / ε)) hε).eventually
    (gt_mem_nhds (half_pos hη))).and (eventually_ge_atTop 0)).exists
  -- the truncated transform is at most `η / 2` far out in the half-plane
  have htrunc := (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_intervalIntegral_smul_cexp_neg_mul_cocompact hT
      (h.locallyIntegrableOn.integrableOn_Ioc_of_Ici T) s₀.re)).eventually
        (gt_mem_nhds (half_pos hη))
  rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact,
    hasBasis_cobounded_norm.eventually_iff] at htrunc
  obtain ⟨r, -, hr⟩ := htrunc
  refine ⟨max (max r 1) (max ε |s₀.im|), fun s hs hY ↦ ?_⟩
  simp only [max_le_iff] at hY
  obtain ⟨⟨hYr, hY1⟩, hYε, hYs₀⟩ := hY
  have hd : ε ≤ (s - s₀).re := by rw [sub_re]; linarith
  have hd0 : 0 < (s - s₀).re := hε.trans_le hd
  have herr := h.norm_improperLaplace_sub_intervalIntegral_le (s := s) hC hd0 (by simp) le_rfl hT
  have hquot := one_add_norm_sub_div_re_sub_le hε hd hYε hYs₀
  have hmain := hr (hYr.trans (abs_im_le_norm s)) (by linarith : s₀.re ≤ s.re)
  calc ‖improperLaplace f s‖
      ≤ ‖improperLaplace f s - ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t‖ +
          ‖∫ t in (0 : ℝ)..T, cexp (-s * t) • f t‖ := norm_le_norm_sub_add _ _
    _ ≤ C * (4 / ε * |s.im|) * Real.exp (-ε * T) + η / 2 := by
        refine add_le_add (herr.trans ?_) hmain.le
        gcongr
    _ = C * (4 / ε) * Real.exp (-(ε * T)) * |s.im| + η / 2 := by rw [neg_mul]; ring
    _ ≤ η / 2 * |s.im| + η / 2 * |s.im| := by
        gcongr
        exact le_mul_of_one_le_right (half_pos hη).le hY1
    _ = η * |s.im| := by ring

/-- **Growth on a vertical line.** On each vertical line `Re s = x` in the half-plane of convergence
`x > σ_c(f)`, `improperLaplace f (x + iy) = o(|y|)` as `|y| → ∞`. -/
theorem isLittleO_improperLaplace_vertical {x : ℝ} (hx : laplaceAbscissaOfConv f < x) :
    (fun y : ℝ ↦ improperLaplace f (x + y * I)) =o[cocompact ℝ] fun y : ℝ ↦ y := by
  obtain ⟨x₀, hx₀, hlt⟩ := laplaceAbscissaOfConv_lt_iff.mp hx
  refine isLittleO_iff.mpr fun η hη ↦ ?_
  obtain ⟨Y, hY⟩ := hx₀.exists_forall_norm_improperLaplace_le_mul_abs_im
    (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hlt)) hη
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop Y] with y hy
  simpa using hY (x + y * I) (by simp) (by simpa using hy)

end TauCeti
