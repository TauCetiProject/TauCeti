/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.NumberTheory.LSeries.Landau
public import TauCeti.Order.Northcott.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.LaplaceTransform.Landau
import all TauCeti.NumberTheory.LSeries.Landau -- for unfolding HasAnalyticExtensionAt
import TauCeti.NumberTheory.LSeries.SummatoryMellin

/-!
# Agreement of the Dirichlet-series and Laplace-transform forms of Landau's theorem

The summatory function along `id : ℕ → ℕ` uses the weight `Function.update c 0 0`, so that its
indices start at one, as in `LSeries.term`. At a positive real parameter, Tonelli identifies
the extended integral of its exponentially weighted pullback under `Real.exp` with the
nonnegative Dirichlet sum divided by the parameter. This identifies the abscissae even when
convergence holds at the boundary. Applying Landau's theorem for Laplace transforms to the
continuation divided by its parameter recovers the Dirichlet-series singularity.

## References

* E. Landau, *Über einen Satz von Tschebyschef*, Math. Ann. 61 (1905).
* [Positivity of Dirichlet Series with Kernels, §6.10][roadmap].

[roadmap]: https://github.com/TauCetiProject/TauCetiRoadmap/blob/ce47cf02e5b6ff2cabdaf727c13d091f6015ba1a/TauCetiRoadmap/RiemannHypothesisForDirichletLFunctions/PositivityOfDirichletSeriesWithKernels/README.md#610-agreement-with-landaus-theorem-for-dirichlet-series
-/

public section

namespace TauCeti.LSeries

open MeasureTheory Metric Set
open scoped ENNReal

variable {c : ℕ → ℝ} {σ σa : ℝ}

private lemma summatory_update_zero_eq_sum (x : ℝ) :
    summatory id (Function.update c 0 0) x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n := by
  -- The finite-sum lemma writes the identity height as a lambda.
  change summatory (fun n : ℕ ↦ n) (Function.update c 0 0) x = _
  rw [summatory_id_eq_sum_Icc (w := Function.update c 0 0) (by simp) x]
  refine Finset.sum_congr rfl fun n hn ↦ Function.update_of_ne ?_ _ _
  exact Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1

/-- The extended integral of the weighted summatory function equals the extended Dirichlet
sum divided by the positive parameter. The term at zero vanishes even when `c 0 ≠ 0`. -/
theorem lintegral_summatory_comp_exp_mul_exp (hc : ∀ n, 0 ≤ c n) (hσ : 0 < σ) :
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (summatory id (Function.update c 0 0) (Real.exp t) * Real.exp (-σ * t))) =
      ENNReal.ofReal σ⁻¹ * ∑' n, ENNReal.ofReal (c n * (n : ℝ) ^ (-σ)) := by
  let f (n : ℕ) : ℝ → ℝ≥0∞ :=
    if n = 0 then 0
    else (Ici (Real.log n)).indicator fun t ↦ ENNReal.ofReal (c n * Real.exp (-σ * t))
  have hmeas (n : ℕ) : Measurable (f n) := by
    by_cases hn : n = 0
    · simpa only [f, ite_eq_left hn] using (measurable_zero : Measurable (0 : ℝ → ℝ≥0∞))
    · simp only [f, ite_eq_right hn]
      exact (show Measurable (fun t : ℝ ↦ ENNReal.ofReal (c n * Real.exp (-σ * t))) by
        fun_prop).indicator measurableSet_Ici
  have hmem {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
      Real.log n ≤ t ↔ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊ := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hn), Finset.mem_Icc,
      Nat.le_floor_iff' hn, and_iff_right (show 1 ≤ n from Nat.pos_of_ne_zero hn)]
  have hsum (t : ℝ) : (∑' n, f n t) =
      ENNReal.ofReal (summatory id (Function.update c 0 0) (Real.exp t) * Real.exp (-σ * t)) := by
    rw [summatory_update_zero_eq_sum, Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ mul_nonneg (hc n) (Real.exp_nonneg _)),
      tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp t⌋₊)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1
      simp [f, hn0, (hmem hn0 t).mpr hn]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [f, hn0]
      · simp [f, hn0, (hmem hn0 t).not.mpr hn]
  simp_rw [← hsum]
  rw [lintegral_tsum (fun n ↦ (hmeas n).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst n
    simp [f, Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]
  -- The index contributes on the ray starting at `log n ≥ 0`. Singleton endpoints have zero mass.
  have hneg : -σ < 0 := neg_lt_zero.mpr hσ
  simp only [f, ite_eq_right hn]
  rw [lintegral_indicator measurableSet_Ici, restrict_Ioi_eq_restrict_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr (Real.log_natCast_nonneg n)),
    ← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hneg _).const_mul (c n))
      (.of_forall fun t ↦ mul_nonneg (hc n) (Real.exp_nonneg _)),
    integral_const_mul, integral_exp_mul_Ioi hneg, neg_div_neg_eq, div_eq_mul_inv,
    Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), mul_comm (Real.log _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
  congr 1
  ring

/-- At a positive real parameter, the weighted summatory function is Laplace integrable exactly
when the corresponding Dirichlet series is summable. -/
theorem integrableOn_summatory_comp_exp_iff (hc : ∀ n, 0 ≤ c n) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * t) *
      ((summatory id (Function.update c 0 0) (Real.exp t) : ℝ) : ℂ)) (Ioi 0) ↔
      LSeriesSummable (fun n ↦ (c n : ℂ)) σ := by
  let g (t : ℝ) := summatory id (Function.update c 0 0) (Real.exp t) * Real.exp (-σ * t)
  have hc₀ (n : ℕ) : 0 ≤ Function.update c 0 0 n := by
    by_cases hn : n = 0 <;> simp [Function.update, hn, hc]
  have hg : Measurable g :=
    ((summatory_mono id hc₀).measurable.comp Real.continuous_exp.measurable).mul (by fun_prop)
  have hg₀ (t : ℝ) : 0 ≤ g t :=
    mul_nonneg (summatory_nonneg id hc₀ _) (Real.exp_nonneg _)
  -- The complex weight at a real parameter is the cast of the nonnegative real weight.
  have hcast (t : ℝ) : (g t : ℂ) =
      Complex.exp (-(σ : ℂ) * t) *
        ((summatory id (Function.update c 0 0) (Real.exp t) : ℝ) : ℂ) := by
    simp [g, mul_comm]
  simp_rw [← hcast]
  have hi : IntegrableOn (fun t ↦ (g t : ℂ)) (Ioi 0) ↔ IntegrableOn g (Ioi 0) :=
    ⟨fun h ↦ by simpa using h.re, fun h ↦ h.ofReal⟩
  rw [hi, IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
    (.of_forall hg₀), show (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t)) = _ from
      lintegral_summatory_comp_exp_mul_exp hc hσ]
  have hterm (n : ℕ) : ENNReal.ofReal (c n * (n : ℝ) ^ (-σ)) =
      ‖LSeries.term (fun m ↦ (c m : ℂ)) (σ : ℂ) n‖ₑ := by
    rw [← ofReal_norm, LSeries.norm_term_eq]
    by_cases hn : n = 0
    · subst n
      simp [Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]
    · simp [hn, abs_of_nonneg (hc n), Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hfinite (u : ℝ≥0∞) : ENNReal.ofReal σ⁻¹ * u ≠ ∞ ↔ u ≠ ∞ := by
    simp [ne_eq, ENNReal.mul_eq_top, hσ]
  rw [hfinite]
  simp only [hterm, tsum_eNorm_ne_top_iff_summable_norm, summable_norm_iff, LSeriesSummable]

/-- The infimum of the real Laplace integrability parameters is the positive abscissa of
absolute convergence. Convergence at the infimum is allowed. -/
theorem sInf_integrableOn_summatory_comp_exp (hc : ∀ n, 0 ≤ c n) (hσa : 0 < σa)
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (c n : ℂ)) = (σa : EReal)) :
    sInf {x : ℝ | IntegrableOn (fun t : ℝ ↦ Complex.exp (-(x : ℂ) * t) *
      ((summatory id (Function.update c 0 0) (Real.exp t) : ℝ) : ℂ)) (Ioi 0)} = σa := by
  let S := {x : ℝ | IntegrableOn (fun t : ℝ ↦ Complex.exp (-(x : ℂ) * t) *
    ((summatory id (Function.update c 0 0) (Real.exp t) : ℝ) : ℂ)) (Ioi 0)}
  have hupper : Ioi σa ⊆ S := by
    intro x hx
    refine (integrableOn_summatory_comp_exp_iff hc (hσa.trans hx)).mpr ?_
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    simpa only [habsc, Complex.ofReal_re, EReal.coe_lt_coe_iff, mem_Ioi] using hx
  -- Convergence at any real parameter propagates to the positive parameter `max x (σa / 2)`.
  have hlower : S ⊆ Ici σa := by
    intro x hx
    have hy : 0 < max x (σa / 2) := lt_max_of_lt_right (half_pos hσa)
    have hL : HasLaplace (fun t ↦ ((summatory id (Function.update c 0 0) (Real.exp t) : ℝ) : ℂ))
        x _ := hasLaplace_iff.mpr ⟨by simp only [smul_eq_mul]; exact hx, rfl⟩
    have hint := hL.integrableOn_of_re_le (s := (max x (σa / 2) : ℝ)) (by simp)
    have h := ((integrableOn_summatory_comp_exp_iff hc hy).mp
      (by simpa only [smul_eq_mul] using hint)).abscissaOfAbsConv_le
    rw [habsc, Complex.ofReal_re, EReal.coe_le_coe_iff] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith
  have hbdd : BddBelow S := ⟨σa, hlower⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx ↦ csInf_le hbdd (hupper hx)) ?_
  exact le_csInf (nonempty_Ioi.mono hupper) hlower

/-- To the right of a positive abscissa of absolute convergence, the Laplace transform of the
summatory function in the log variable is the L-series divided by its parameter. -/
theorem hasLaplace_summatory_comp_exp_of_abscissa_lt (hσa : 0 < σa)
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (c n : ℂ)) = (σa : EReal))
    {s : ℂ} (hs : σa < s.re) :
    HasLaplace (fun t ↦ ((summatory id (Function.update c 0 0) (Real.exp t) : ℝ) : ℂ)) s
      (LSeries (fun n ↦ (c n : ℂ)) s / s) := by
  have h : LSeriesSummable (fun n ↦ (c n : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      simpa only [habsc, EReal.coe_lt_coe_iff] using hs)
  -- The positive-index finite sum is the one used by the Mellin-to-Laplace formula.
  simpa only [summatory_update_zero_eq_sum, Complex.ofReal_sum] using
    h.hasLaplace_summatory_comp_exp (hσa.trans hs)

/-- Landau's theorem for Laplace transforms implies that the Dirichlet series is singular at
its positive abscissa of absolute convergence when the coefficients are nonnegative. -/
theorem not_hasAnalyticExtensionAt_of_laplace (hc : ∀ n, 0 ≤ c n) (hσa : 0 < σa)
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (c n : ℂ)) = (σa : EReal)) :
    ¬ HasAnalyticExtensionAt (fun n ↦ (c n : ℂ)) σa := by
  rw [HasAnalyticExtensionAt]
  rintro ⟨r, hr, F, hF, heq⟩
  let ρ := min r σa / 2
  have hmin : 0 < min r σa := lt_min hr hσa
  have hρ : 0 < ρ := half_pos hmin
  have hρr : ρ ≤ r := (half_le_self hmin.le).trans (min_le_left r σa)
  have hρa : ρ < σa := (half_lt_self hmin).trans_le (min_le_right r σa)
  have hsub := ball_subset_ball (x := (σa : ℂ)) hρr
  have hquot : DifferentiableOn ℂ (fun z ↦ F z / z) (ball (σa : ℂ) ρ) := by
    refine (hF.mono hsub).div differentiableOn_id fun z hz ↦ ?_
    have hre : σa - ρ < z.re :=
      Complex.ball_subset_setOfPred_lt_re (by simp) hz
    exact fun hz₀ ↦ (ne_of_gt ((sub_pos.mpr hρa).trans hre)) (by simp [hz₀])
  have hmatch (z : ℂ) (hz : z ∈ ball (σa : ℂ) ρ) (hzre : σa < z.re) :
      HasLaplace (fun t ↦ ((summatory id (Function.update c 0 0) (Real.exp t) : ℝ) : ℂ)) z
        (F z / z) := by
    rw [heq z (hsub hz) hzre]
    exact hasLaplace_summatory_comp_exp_of_abscissa_lt hσa habsc hzre
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ summatory id (Function.update c 0 0) (Real.exp t) :=
    .of_forall fun t ↦ by
      rw [summatory_update_zero_eq_sum]
      exact Finset.sum_nonneg fun n _ ↦ hc n
  -- Choose a positive real point strictly below the abscissa in the enlarged convergence region.
  let x := σa - ρ / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hint := integrableOn_cexp_neg_mul_smul_ofReal_of_ae_nonneg hnonneg hρ hquot hmatch
    (s := (x : ℂ)) (by rw [Complex.ofReal_re]; dsimp [x]; linarith)
  have hsum := (integrableOn_summatory_comp_exp_iff hc hx).mp (by
    simpa only [smul_eq_mul] using hint)
  have hle := hsum.abscissaOfAbsConv_le
  rw [habsc, Complex.ofReal_re, EReal.coe_le_coe_iff] at hle
  dsimp [x] at hle
  linarith

end TauCeti.LSeries
