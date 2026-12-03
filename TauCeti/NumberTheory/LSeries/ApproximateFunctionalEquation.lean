/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.CutoffKernel
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Vertical
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.Topology.Instances.Real.TSupport

/-!
# The dual Mellin cutoff kernel of an approximate functional equation

A smoothed approximate functional equation weights the terms of a Dirichlet series with the Mellin
cutoff kernel `F₁(φ, x) = ∫_{(x,∞)} φ(y) dy/y` (`TauCeti.mellinCutoffKernel`) of a cutoff
`φ : ℝ → ℂ`, and the terms of its dual series with the *dual Mellin cutoff kernel*
`F₂(φ, G, β, x) = (2π)⁻¹ ∫_ℝ x^{-s} mellin φ (-s) G(β - s) / s dt` along the line `s = 2 + it`,
for a function `G` (in applications a ratio of gamma factors) and a parameter `β`. For `G = 1`
the dual kernel is the cutoff kernel of the reflected cutoff `y ↦ φ (1 / y)`, by
`mellin_comp_inv`.

When `φ` is smooth on `(0, ∞)` with compact positive closed support and `G` is holomorphic on a
half-plane `Re w < κ` with polynomial growth on its closed vertical strips, the integrand is
holomorphic on `Re s > Re β - κ` except for a simple pole at `s = 0` with residue
`mellin φ 0 * G β`, and it decays like `|Im s|⁻²` on vertical strips there. Moving the line of
integration to `Re s = c` then bounds the kernel: to the right of `0` by `C x^{-c}`, which gives
decay of every order as `x → ∞`, and to the left of `0` by `C (1 + x^{-c})`, which controls the
kernel as `x → 0`. The dual gamma quotient `γ^∨(1 - w) / γ(w)` of an analytic L-function record
satisfies these hypotheses on the half-plane free of its reflected poles.

## Main definitions

* `TauCeti.dualMellinCutoffKernel φ G β x`: the kernel `F₂(φ, G, β, x)`.

## Main results

* `TauCeti.dualMellinCutoffKernel_zero_right`, `TauCeti.dualMellinCutoffKernel_zero_left`: the
  dual kernel vanishes for `G = 0` and for `φ = 0`.
* `MellinConvergent.dualMellinCutoffKernel_one_right`,
  `ContDiffOn.dualMellinCutoffKernel_one_right`: for `G = 1` the dual kernel is the cutoff kernel
  of `y ↦ φ (1 / y)`.
* `TauCeti.dualMellinCutoffKernel_eq_mellinInv_add`: the dual kernel as an inverse Mellin integral
  on any admissible line `Re s = c ≠ 0`, plus the residue at `s = 0` when `c < 0`.
* `TauCeti.exists_norm_dualMellinCutoffKernel_le_rpow`,
  `TauCeti.exists_norm_dualMellinCutoffKernel_le_one_add_rpow`: the bounds `C x^{-c}` for every
  admissible `c ≥ 0` and `C (1 + x^{-c})` for every admissible `c`.
* `TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_dualMellinCutoffKernel_le_rpow`,
  `TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_dualMellinCutoffKernel_le_one_add_rpow`:
  the same bounds for the dual gamma quotient of an analytic L-function record.

## References

* W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401, equation (3.7) and Lemma 3.1 with its contour-shift proof.
-/

public section

open Set MeasureTheory Complex

namespace TauCeti

variable {φ : ℝ → ℂ} {x : ℝ}

/-- The *dual Mellin cutoff kernel*
`F₂(φ, G, β, x) = (2π)⁻¹ ∫_ℝ x^{-s} mellin φ (-s) G(β - s) / s dt`, `s = 2 + it`, of a cutoff
`φ`, a function `G` and a parameter `β`. No growth condition on `G` is imposed: when the integrand
is not integrable the Bochner integral is `0`. -/
noncomputable def dualMellinCutoffKernel (φ : ℝ → ℂ) (G : ℂ → ℂ) (β : ℂ) (x : ℝ) : ℂ :=
  mellinInv 2 (fun s ↦ mellin φ (-s) * G (β - s) / s) x

theorem dualMellinCutoffKernel_def (φ : ℝ → ℂ) (G : ℂ → ℂ) (β : ℂ) (x : ℝ) :
    dualMellinCutoffKernel φ G β x = mellinInv 2 (fun s ↦ mellin φ (-s) * G (β - s) / s) x :=
  (rfl)

/-- The dual kernel of the zero function `G = 0` vanishes. -/
@[simp]
theorem dualMellinCutoffKernel_zero_right (φ : ℝ → ℂ) (β : ℂ) (x : ℝ) :
    dualMellinCutoffKernel φ 0 β x = 0 := by
  simp [dualMellinCutoffKernel_def, mellinInv]

/-- The dual kernel of the zero cutoff `φ = 0` vanishes. -/
@[simp]
theorem dualMellinCutoffKernel_zero_left (G : ℂ → ℂ) (β : ℂ) (x : ℝ) :
    dualMellinCutoffKernel 0 G β x = 0 := by
  simp [dualMellinCutoffKernel_def, mellinInv, mellin]

/-- For `G = 1` the dual kernel is the cutoff kernel of the reflected cutoff `y ↦ φ (1 / y)`:
`F₂(φ, 1, β, x) = F₁(φ ∘ inv, x)` for `x > 0`, if `φ` is Mellin convergent at `-2` and
`s ↦ mellin φ (-s) / s` is integrable on the line `Re s = 2`. -/
theorem _root_.MellinConvergent.dualMellinCutoffKernel_one_right (hφ : MellinConvergent φ (-2))
    (hV : VerticalIntegrable (fun s ↦ mellin φ (-s) / s) 2) (β : ℂ) (hx : 0 < x) :
    dualMellinCutoffKernel φ 1 β x = mellinCutoffKernel (fun y ↦ φ y⁻¹) x := by
  have hφ' : MellinConvergent (fun y ↦ φ y⁻¹) (2 : ℝ) :=
    (mellinConvergent_comp_inv_iff φ _).mpr (by rwa [ofReal_ofNat])
  have hV' : VerticalIntegrable (fun s ↦ mellin (fun y ↦ φ y⁻¹) s / s) 2 := by
    simpa only [mellin_comp_inv] using hV
  rw [hφ'.mellinCutoffKernel_eq_mellinInv hV' two_pos hx, dualMellinCutoffKernel_def]
  simp only [Pi.one_apply, mul_one, mellin_comp_inv]

/-- For `G = 1` the dual kernel is the cutoff kernel of the reflected cutoff `y ↦ φ (1 / y)`:
`F₂(φ, 1, β, x) = F₁(φ ∘ inv, x)` for `φ` of class `C¹` on `(0, ∞)` with compact positive
closed support and `x > 0`. -/
theorem _root_.ContDiffOn.dualMellinCutoffKernel_one_right (hφ : ContDiffOn ℝ 1 φ (Ioi 0))
    (hc : IsCompact (tsupport φ ∩ Ioi 0)) (β : ℂ) (hx : 0 < x) :
    dualMellinCutoffKernel φ 1 β x = mellinCutoffKernel (fun y ↦ φ y⁻¹) x := by
  have hφ' : ContDiffOn ℝ 1 (fun y ↦ φ y⁻¹) (Ioi 0) :=
    hφ.comp ((contDiffOn_inv ℝ).mono fun y hy ↦ ne_of_gt hy) fun y hy ↦ inv_pos.mpr hy
  have hm := (hφ.continuousOn.locallyIntegrableOn
    measurableSet_Ioi).mellinConvergent_of_isCompact_tsupport_inter_Ioi hc (-2)
  exact hm.dualMellinCutoffKernel_one_right
    (by simpa only [mellin_comp_inv] using
      hφ'.verticalIntegrable_mellin_div hc.tsupport_comp_inv_inter_Ioi two_ne_zero) β hx

/-! ### Contour shifts and bounds

Throughout, `φ` is smooth on `(0, ∞)` with compact positive closed support, and `G` is holomorphic
on a half-plane `Re w < κ` and grows at most polynomially on each closed vertical strip inside it.
Then `s ↦ mellin φ (-s) * G (β - s) / s` is holomorphic on `Re s > Re β - κ` except for a simple
pole at `s = 0` with residue `mellin φ 0 * G β`, and decays like `|Im s|⁻²` on vertical strips
there. -/

section Bounds

open Filter
open scoped ContDiff Topology Real

variable {G : ℂ → ℂ} {β : ℂ} {κ : ℝ}

/-- On a closed strip `a ≤ Re s ≤ b` with `Re β - κ < a`, the numerator
`mellin φ (-s) * G (β - s)` of the dual kernel decays like `(1 + |Im s|)⁻²`. -/
private theorem exists_norm_mellin_neg_mul_le (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hG : ∀ a b, b < κ → ∃ C, ∃ M : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → ‖G w‖ ≤ C * (1 + |w.im|) ^ M)
    {a b : ℝ} (ha : β.re - κ < a) :
    ∃ K, ∀ s : ℂ, s.re ∈ Icc a b → ‖mellin φ (-s) * G (β - s)‖ * (1 + |s.im|) ^ 2 ≤ K := by
  obtain ⟨C, M, hCM⟩ := hG (β.re - b) (β.re - a) (by linarith)
  obtain ⟨D, -, hD⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le (N := M + 2)
    (hφ.of_le (by simp)) hφc (isCompact_Icc (a := -b) (b := -a))
  refine ⟨D * (max C 0 * (1 + |β.im|) ^ M), fun s hs ↦ ?_⟩
  have hD' : (1 + |s.im|) ^ (M + 2) * ‖mellin φ (-s)‖ ≤ D := by
    simpa using hD (-s) (by simp only [neg_re, mem_Icc]; constructor <;> linarith [hs.1, hs.2])
  have him : 1 + |(β - s).im| ≤ (1 + |β.im|) * (1 + |s.im|) := by
    rw [sub_im]
    nlinarith [abs_sub β.im s.im, abs_nonneg β.im, abs_nonneg s.im]
  have hG' : ‖G (β - s)‖ ≤ max C 0 * (1 + |β.im|) ^ M * (1 + |s.im|) ^ M := by
    calc ‖G (β - s)‖ ≤ C * (1 + |(β - s).im|) ^ M :=
          hCM (β - s) (by simp only [sub_re, mem_Icc]; constructor <;> linarith [hs.1, hs.2])
      _ ≤ max C 0 * ((1 + |β.im|) * (1 + |s.im|)) ^ M := by
          gcongr
          exact le_max_left _ _
      _ = _ := by rw [mul_pow, mul_assoc]
  calc ‖mellin φ (-s) * G (β - s)‖ * (1 + |s.im|) ^ 2
      ≤ ‖mellin φ (-s)‖ * (max C 0 * (1 + |β.im|) ^ M * (1 + |s.im|) ^ M) * (1 + |s.im|) ^ 2 := by
        rw [norm_mul]
        gcongr
    _ = ((1 + |s.im|) ^ (M + 2) * ‖mellin φ (-s)‖) * (max C 0 * (1 + |β.im|) ^ M) := by ring
    _ ≤ D * (max C 0 * (1 + |β.im|) ^ M) := by gcongr

/-- The numerator `mellin φ (-s) * G (β - s)` is analytic on `Re s > Re β - κ`. -/
private theorem analyticAt_mellin_neg_mul (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hGd : DifferentiableOn ℂ G {w | w.re < κ}) {s : ℂ} (hs : β.re - κ < s.re) :
    AnalyticAt ℂ (fun s ↦ mellin φ (-s) * G (β - s)) s := by
  have hG : AnalyticAt ℂ G (β - s) := hGd.analyticAt <|
    (isOpen_lt continuous_re continuous_const).mem_nhds
      (show (β - s).re < κ by rw [sub_re]; linarith)
  exact ((hφc.differentiable_mellin_of_tsupport_inter_Ioi.analyticAt (-s)).comp
    analyticAt_id.neg).mul (hG.comp (analyticAt_const.sub analyticAt_id))

/-- The integrand `mellin φ (-s) * G (β - s) / s` of the dual kernel is analytic on
`Re s > Re β - κ` away from `s = 0`. -/
private theorem analyticAt_mellin_neg_mul_div (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hGd : DifferentiableOn ℂ G {w | w.re < κ}) {s : ℂ} (hs : β.re - κ < s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ (fun s ↦ mellin φ (-s) * G (β - s) / s) s :=
  (analyticAt_mellin_neg_mul hφc hGd hs).div analyticAt_id hs0

/-- Off `s = 0`, a bound `‖N s‖ (1 + |Im s|)² ≤ K` for the numerator gives
`‖N s / s‖ ‖s‖ (1 + |Im s|)² ≤ K`. -/
private theorem norm_div_mul_norm_mul_le {N : ℂ → ℂ} {K : ℝ} {s : ℂ}
    (hK : ‖N s‖ * (1 + |s.im|) ^ 2 ≤ K) : ‖N s / s‖ * ‖s‖ * (1 + |s.im|) ^ 2 ≤ K := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using (by positivity : 0 ≤ ‖N 0‖ * (1 + |(0 : ℂ).im|) ^ 2).trans hK
  · rwa [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hs)]

/-- At height `|Im s| = T ≥ 1`, a bound `‖N s‖ (1 + |Im s|)² ≤ K` for the numerator gives
`‖N s / s‖ ≤ K / (1 + T)²`. -/
private theorem norm_div_le_div_one_add_sq {N : ℂ → ℂ} {K T : ℝ} {s : ℂ}
    (hK : ‖N s‖ * (1 + |s.im|) ^ 2 ≤ K) (hT : 1 ≤ T) (him : |s.im| = T) :
    ‖N s / s‖ ≤ K / (1 + T) ^ 2 := by
  have hb := norm_div_mul_norm_mul_le hK
  rw [him] at hb
  rw [le_div_iff₀ (by positivity)]
  calc ‖N s / s‖ * (1 + T) ^ 2 ≤ ‖N s / s‖ * ‖s‖ * (1 + T) ^ 2 := by
        gcongr
        exact le_mul_of_one_le_right (norm_nonneg _) (hT.trans (him ▸ abs_im_le_norm s))
    _ ≤ K := hb

/-- The residue of `x^{-s} mellin φ (-s) G(β - s) / s` at its simple pole `s = 0` is
`mellin φ 0 * G β`. -/
private theorem residue_cpow_neg_mul_mellin_neg_mul_div (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hGd : DifferentiableOn ℂ G {w | w.re < κ}) (hβ : β.re - κ < 0) (hx : 0 < x) :
    Contour.residue (fun z ↦ (x : ℂ) ^ (-z) * (mellin φ (-z) * G (β - z) / z)) 0 =
      mellin φ 0 * G β := by
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (-z)) 0 :=
    analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.mpr hx)
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (-z) * (mellin φ (-z) * G (β - z))) 0 :=
    hpow.mul (analyticAt_mellin_neg_mul hφc hGd (by simpa using hβ))
  have hfun : (fun z : ℂ ↦ (x : ℂ) ^ (-z) * (mellin φ (-z) * G (β - z) / z)) =
      fun z ↦ (x : ℂ) ^ (-z) * (mellin φ (-z) * G (β - z)) / (z - 0) ^ (0 + 1) := by
    funext z
    rw [sub_zero, zero_add, pow_one]
    ring
  rw [hfun, Contour.residue_div_sub_pow_of_analyticAt hg]
  simp

/-- The integrand of the dual kernel is integrable on every line `Re s = c ≠ 0` with
`Re β - κ < c`. -/
private theorem verticalIntegrable_dualMellinCutoffKernel (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hφc : IsCompact (tsupport φ ∩ Ioi 0)) (hGd : DifferentiableOn ℂ G {w | w.re < κ})
    (hG : ∀ a b, b < κ → ∃ C, ∃ M : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → ‖G w‖ ≤ C * (1 + |w.im|) ^ M)
    {c : ℝ} (hc₀ : β.re - κ < c) (hc0 : c ≠ 0) :
    VerticalIntegrable (fun s ↦ mellin φ (-s) * G (β - s) / s) c := by
  obtain ⟨K, hK⟩ := exists_norm_mellin_neg_mul_le hφ hφc hG (b := c) hc₀
  have hs0 (t : ℝ) : (c : ℂ) + t * I ≠ 0 := fun h ↦ hc0 (by simpa using congrArg re h)
  have hcont : Continuous fun t : ℝ ↦ mellin φ (-(c + t * I)) * G (β - (c + t * I)) /
      (c + t * I) := continuous_iff_continuousAt.2 fun t ↦
    ((analyticAt_mellin_neg_mul_div hφc hGd (by simpa using hc₀) (hs0 t)).continuousAt.comp
      (f := fun t : ℝ ↦ (c : ℂ) + t * I) (by fun_prop))
  refine (integrable_inv_one_add_sq.const_mul (K / |c|)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := c + t * I
  have hb := norm_div_mul_norm_mul_le (N := fun s ↦ mellin φ (-s) * G (β - s))
    (hK s (by simp [s]))
  have hre : |c| ≤ ‖s‖ := by simpa [s] using abs_re_le_norm s
  have hsq : 1 + t ^ 2 ≤ (1 + |s.im|) ^ 2 := by
    have him : s.im = t := by simp [s]
    rw [him]
    nlinarith [abs_nonneg t, sq_abs t]
  have hc' : 0 < |c| := abs_pos.mpr hc0
  rw [div_mul_eq_mul_div, le_div_iff₀ hc', mul_comm _ |c|, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc |c| * ‖mellin φ (-s) * G (β - s) / s‖ * (1 + t ^ 2)
      ≤ ‖mellin φ (-s) * G (β - s) / s‖ * ‖s‖ * (1 + |s.im|) ^ 2 := by
        rw [mul_comm |c|, mul_assoc, mul_assoc]
        gcongr
    _ ≤ K := hb

/-- **Moving the line of the dual kernel between two lines.** For `Re β - κ < σ₀ ≤ σ₁` with
`σ₀ ≠ 0 < σ₁`, the inverse Mellin integrals on the two lines differ by the residue
`mellin φ 0 * G β` at `s = 0` when that pole lies between them, that is when `σ₀ < 0`. -/
private theorem mellinInv_dualMellinCutoffKernel_eq (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hφc : IsCompact (tsupport φ ∩ Ioi 0)) (hGd : DifferentiableOn ℂ G {w | w.re < κ})
    (hG : ∀ a b, b < κ → ∃ C, ∃ M : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → ‖G w‖ ≤ C * (1 + |w.im|) ^ M)
    {σ₀ σ₁ : ℝ} (h₀ : β.re - κ < σ₀) (h₀₁ : σ₀ ≤ σ₁) (hσ₀ : σ₀ ≠ 0) (hσ₁ : 0 < σ₁)
    (hx : 0 < x) :
    mellinInv σ₁ (fun s ↦ mellin φ (-s) * G (β - s) / s) x =
      mellinInv σ₀ (fun s ↦ mellin φ (-s) * G (β - s) / s) x +
        if σ₀ < 0 then mellin φ 0 * G β else 0 := by
  obtain ⟨K, hK⟩ := exists_norm_mellin_neg_mul_le hφ hφc hG (b := σ₁) h₀
  set S : Finset ℂ := if σ₀ < 0 then {0} else ∅ with hSdef
  have hS (z : ℂ) (hz : z ∈ S) : z = 0 ∧ σ₀ < 0 := by
    by_cases h : σ₀ < 0 <;> simp_all
  have key := mellinInv_eq_mellinInv_add_sum_residue_of_norm_le
    (f := fun s ↦ mellin φ (-s) * G (β - s) / s) (S := S)
    (B := fun T ↦ K / (1 + T) ^ 2) h₀₁ hx.le
    (fun z hz hzS ↦ analyticAt_mellin_neg_mul_div hφc hGd (by linarith [hz.1])
      fun h0 ↦ hzS (by
        subst h0
        have : σ₀ < 0 := lt_of_le_of_ne (by simpa using hz.1) hσ₀
        simp [hSdef, this]))
    (fun z hz ↦ by
      obtain ⟨rfl, h⟩ := hS z hz
      exact (analyticAt_mellin_neg_mul hφc hGd (by simp; linarith)).meromorphicAt.div
        analyticAt_id.meromorphicAt)
    (fun z hz ↦ by obtain ⟨rfl, h⟩ := hS z hz; simpa using ⟨h, hσ₁⟩)
    (verticalIntegrable_dualMellinCutoffKernel hφ hφc hGd hG h₀ hσ₀)
    (verticalIntegrable_dualMellinCutoffKernel hφ hφc hGd hG (by linarith) hσ₁.ne')
    (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)))
    ((eventually_ge_atTop 1).mono fun T hT u hu ↦ ?_)
  · rw [key]
    congr 1
    split_ifs with h
    · simp only [hSdef, h, ↓reduceIte, Finset.sum_singleton]
      exact residue_cpow_neg_mul_mellin_neg_mul_div hφc hGd (by linarith) hx
    · simp [hSdef, h]
  · -- on the horizontal segments `|Im s| = T ≥ 1` the integrand is at most `K / (1 + T)²`
    have hT0 : |T| = T := abs_of_nonneg (zero_le_one.trans hT)
    exact ⟨norm_div_le_div_one_add_sq (N := fun s ↦ mellin φ (-s) * G (β - s))
        (hK _ (by simpa using hu)) hT (by simp [hT0]),
      norm_div_le_div_one_add_sq (N := fun s ↦ mellin φ (-s) * G (β - s))
        (hK _ (by simpa using hu)) hT (by simp [hT0])⟩

/-- **Moving the line of the dual kernel.** Let `φ` be smooth on `(0, ∞)` with compact positive
closed support, and let `G` be holomorphic on `Re w < κ` with polynomial growth on the closed
vertical strips `a ≤ Re w ≤ b`, `b < κ`. If `Re β - κ < 2`, then for every `c ≠ 0` with
`Re β - κ < c` and every `x > 0`,
`F₂(φ, G, β, x) = (2π)⁻¹ ∫_ℝ x^{-s} mellin φ (-s) G(β - s) / s dt` along `s = c + it`, plus the
residue `mellin φ 0 * G β` at `s = 0` when `c < 0`. -/
theorem dualMellinCutoffKernel_eq_mellinInv_add (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hφc : IsCompact (tsupport φ ∩ Ioi 0)) (hGd : DifferentiableOn ℂ G {w | w.re < κ})
    (hG : ∀ a b, b < κ → ∃ C, ∃ M : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → ‖G w‖ ≤ C * (1 + |w.im|) ^ M)
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) (hc0 : c ≠ 0) (hx : 0 < x) :
    dualMellinCutoffKernel φ G β x =
      mellinInv c (fun s ↦ mellin φ (-s) * G (β - s) / s) x +
        if c < 0 then mellin φ 0 * G β else 0 := by
  rw [dualMellinCutoffKernel_def]
  rcases le_or_gt c 2 with h | h
  · exact mellinInv_dualMellinCutoffKernel_eq hφ hφc hGd hG hc₀ h hc0 two_pos hx
  · rw [mellinInv_dualMellinCutoffKernel_eq hφ hφc hGd hG hβ h.le two_ne_zero (by linarith) hx]
    simp [show ¬c < 0 by linarith]

/-- The decay `‖F₂(φ, G, β, x)‖ ≤ C x^{-c}` on a line `Re s = c > 0`, read off from the inverse
Mellin integral on that line. -/
private theorem exists_norm_dualMellinCutoffKernel_le_rpow_of_pos
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hφc : IsCompact (tsupport φ ∩ Ioi 0)) (hGd : DifferentiableOn ℂ G {w | w.re < κ})
    (hG : ∀ a b, b < κ → ∃ C, ∃ M : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → ‖G w‖ ≤ C * (1 + |w.im|) ^ M)
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) (hc0 : 0 < c) :
    ∃ C, ∀ x, 0 < x → ‖dualMellinCutoffKernel φ G β x‖ ≤ C * x ^ (-c) := by
  refine ⟨(2 * π)⁻¹ * ∫ t : ℝ, ‖mellin φ (-(c + t * I)) * G (β - (c + t * I)) / (c + t * I)‖,
    fun x hx ↦ ?_⟩
  rw [dualMellinCutoffKernel_eq_mellinInv_add hφ hφc hGd hG hβ hc₀ hc0.ne' hx]
  simp only [hc0.not_gt, ↓reduceIte, add_zero]
  exact (norm_mellinInv_le c _ hx.le).trans_eq (by ring)

/-- **Size of the dual kernel near `0`.** Under the hypotheses of
`TauCeti.dualMellinCutoffKernel_eq_mellinInv_add`, for every `c` with `Re β - κ < c`,
`‖F₂(φ, G, β, x)‖ ≤ C (1 + x^{-c})` for all `x > 0`. The constant term accounts for the residue at
`s = 0` once the line passes to the left of `0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_one_add_rpow (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hφc : IsCompact (tsupport φ ∩ Ioi 0)) (hGd : DifferentiableOn ℂ G {w | w.re < κ})
    (hG : ∀ a b, b < κ → ∃ C, ∃ M : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → ‖G w‖ ≤ C * (1 + |w.im|) ^ M)
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) :
    ∃ C, ∀ x, 0 < x → ‖dualMellinCutoffKernel φ G β x‖ ≤ C * (1 + x ^ (-c)) := by
  -- a nonzero line `c₁` with `x^{-c₁} ≤ 1 + x^{-c}` on `(0, 1]`
  obtain ⟨c₁, hc₁₀, hc₁0, hc₁⟩ : ∃ c₁, β.re - κ < c₁ ∧ c₁ ≠ 0 ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ (-c₁) ≤ 1 + x ^ (-c) := by
    rcases eq_or_ne c 0 with rfl | hc0
    · refine ⟨(β.re - κ) / 2, by linarith, by linarith, fun x hx hx1 ↦ ?_⟩
      exact (Real.rpow_le_one hx.le hx1 (by linarith)).trans (by simp)
    · exact ⟨c, hc₀, hc0, fun x hx _ ↦ by linarith [Real.rpow_nonneg hx.le (-c)]⟩
  -- far from `0`, the decay on a line to the right of `0` and of `Re β - κ`
  obtain ⟨C₂, hC₂⟩ := exists_norm_dualMellinCutoffKernel_le_rpow_of_pos hφ hφc hGd hG hβ
    (c := max 1 (β.re - κ + 1)) (by linarith [le_max_right 1 (β.re - κ + 1)])
    (by linarith [le_max_left 1 (β.re - κ + 1)])
  set C₁ := (2 * π)⁻¹ *
    ∫ t : ℝ, ‖mellin φ (-(c₁ + t * I)) * G (β - (c₁ + t * I)) / (c₁ + t * I)‖
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + ‖mellin φ 0 * G β‖ + max C₂ 0, fun x hx ↦ ?_⟩
  have hone : 1 ≤ 1 + x ^ (-c) := by linarith [Real.rpow_nonneg hx.le (-c)]
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [dualMellinCutoffKernel_eq_mellinInv_add hφ hφc hGd hG hβ hc₁₀ hc₁0 hx]
    have hm := (norm_mellinInv_le c₁
      (fun s ↦ mellin φ (-s) * G (β - s) / s) hx.le).trans_eq (by ring : _ = C₁ * x ^ (-c₁))
    have hr : ‖(if c₁ < 0 then mellin φ 0 * G β else 0)‖ ≤ ‖mellin φ 0 * G β‖ := by
      split_ifs
      · exact le_rfl
      · simpa using norm_nonneg (mellin φ 0 * G β)
    calc _ ≤ C₁ * x ^ (-c₁) + ‖mellin φ 0 * G β‖ := (norm_add_le _ _).trans (add_le_add hm hr)
      _ ≤ C₁ * (1 + x ^ (-c)) +
          (‖mellin φ 0 * G β‖ * (1 + x ^ (-c)) + max C₂ 0 * (1 + x ^ (-c))) :=
        add_le_add (mul_le_mul_of_nonneg_left (hc₁ x hx hx1) hC₁)
          ((le_mul_of_one_le_right (norm_nonneg _) hone).trans
            (le_add_of_nonneg_right (by positivity)))
      _ = _ := by ring
  · have hpow : x ^ (-max 1 (β.re - κ + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith [le_max_left 1 (β.re - κ + 1)])
    calc _ ≤ C₂ * x ^ (-max 1 (β.re - κ + 1)) := hC₂ x hx
      _ ≤ max C₂ 0 * 1 := by
        gcongr
        · exact le_max_left _ _
      _ ≤ (C₁ + ‖mellin φ 0 * G β‖ + max C₂ 0) * (1 + x ^ (-c)) := by
        rw [mul_one]
        exact (le_add_of_nonneg_left (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) hone)

/-- **Decay of the dual kernel.** Under the hypotheses of
`TauCeti.dualMellinCutoffKernel_eq_mellinInv_add`, for every `c ≥ 0` with `Re β - κ < c`,
`‖F₂(φ, G, β, x)‖ ≤ C x^{-c}` for all `x > 0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_rpow (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hφc : IsCompact (tsupport φ ∩ Ioi 0)) (hGd : DifferentiableOn ℂ G {w | w.re < κ})
    (hG : ∀ a b, b < κ → ∃ C, ∃ M : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → ‖G w‖ ≤ C * (1 + |w.im|) ^ M)
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) (hc0 : 0 ≤ c) :
    ∃ C, ∀ x, 0 < x → ‖dualMellinCutoffKernel φ G β x‖ ≤ C * x ^ (-c) := by
  rcases hc0.eq_or_lt with rfl | hc0
  · obtain ⟨C, hC⟩ := exists_norm_dualMellinCutoffKernel_le_one_add_rpow hφ hφc hGd hG hβ hc₀
    exact ⟨2 * C, fun x hx ↦ (hC x hx).trans_eq (by norm_num [mul_comm])⟩
  · exact exists_norm_dualMellinCutoffKernel_le_rpow_of_pos hφ hφc hGd hG hβ hc₀ hc0

end Bounds

end TauCeti

namespace TauCeti.LFunctions.AnalyticLFunctionData

open scoped ContDiff

variable {φ : ℝ → ℂ} {β : ℂ} {κ : ℝ}

/-- **Decay of the dual kernel of an L-function.** For the dual gamma quotient
`G(w) = γ^∨(1 - w) / γ(w)` of an analytic L-function record whose shifts satisfy
`κ ≤ 1 + Re μ`, a smooth cutoff `φ` with compact positive closed support, `Re β - κ < 2` and every
`c ≥ 0` with `Re β - κ < c`, `‖F₂(φ, G, β, x)‖ ≤ C x^{-c}` for all `x > 0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_rpow (d : AnalyticLFunctionData)
    (hR : ∀ μ ∈ d.gammaR, κ ≤ 1 + μ.re) (hC : ∀ ν ∈ d.gammaC, κ ≤ 1 + ν.re)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) (hc0 : 0 ≤ c) :
    ∃ C, ∀ x, 0 < x →
      ‖dualMellinCutoffKernel φ (fun w ↦ d.dual.gammaFactor (1 - w) / d.gammaFactor w) β x‖ ≤
        C * x ^ (-c) :=
  TauCeti.exists_norm_dualMellinCutoffKernel_le_rpow hφ hφc
    (d.differentiableOn_dual_gammaFactor_one_sub_div hR hC)
    (fun _ _ hb ↦ d.exists_norm_dual_gammaFactor_div_le_one_add_pow hR hC hb) hβ hc₀ hc0

/-- **Size of the dual kernel of an L-function near `0`.** For the dual gamma quotient
`G(w) = γ^∨(1 - w) / γ(w)` of an analytic L-function record whose shifts satisfy
`κ ≤ 1 + Re μ`, a smooth cutoff `φ` with compact positive closed support, `Re β - κ < 2` and every
`c` with `Re β - κ < c`, `‖F₂(φ, G, β, x)‖ ≤ C (1 + x^{-c})` for all `x > 0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_one_add_rpow (d : AnalyticLFunctionData)
    (hR : ∀ μ ∈ d.gammaR, κ ≤ 1 + μ.re) (hC : ∀ ν ∈ d.gammaC, κ ≤ 1 + ν.re)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) :
    ∃ C, ∀ x, 0 < x →
      ‖dualMellinCutoffKernel φ (fun w ↦ d.dual.gammaFactor (1 - w) / d.gammaFactor w) β x‖ ≤
        C * (1 + x ^ (-c)) :=
  TauCeti.exists_norm_dualMellinCutoffKernel_le_one_add_rpow hφ hφc
    (d.differentiableOn_dual_gammaFactor_one_sub_div hR hC)
    (fun _ _ hb ↦ d.exists_norm_dual_gammaFactor_div_le_one_add_pow hR hC hb) hβ hc₀

end TauCeti.LFunctions.AnalyticLFunctionData
