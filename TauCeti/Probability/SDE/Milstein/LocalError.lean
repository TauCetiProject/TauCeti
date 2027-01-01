/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.SDE.Milstein.Basic
import TauCeti.Analysis.Asymptotics.GlobalBound
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Integral.Ito.Moments
import TauCeti.Probability.BrownianMotion.Integral.Ito.Square
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Process.Gronwall

/-!
# The local error of the Milstein scheme

Let `X` solve the scalar stochastic differential equation `dX = f(X) dt + g(X) dW`, `X 0 = x₀`, on
`[0, T]`. One step of the Milstein scheme from `x₀`, with step `h ≤ T`, gives
`x₀ + f(x₀) h + g(x₀) W h + g'(x₀) g(x₀) ((W h) ^ 2 - h) / 2`. Its mean-square distance to `X h` is
at most `C h ^ 3`.

The error is the sum of the drift remainder `∫₀ʰ (f (X s) - f x₀) ds` and the Itô integral of
`g (X s) - g x₀ - g'(x₀) g(x₀) W s`. The maximum of `|X - x₀|` over `[0, s]` has second moment
`O(s)` and fourth moment `O(s ^ 2)`, so the drift remainder has mean square `O(h ^ 3)`. The
integrand of the stochastic remainder is the Taylor remainder of `g`, which is at most a multiple of
`|X s - x₀| ^ 2`, plus `g'(x₀)` times `X s - x₀ - g(x₀) W s`. Each has mean square `O(s ^ 2)`, and
the Itô isometry gives `O(h ^ 3)` again. No Itô–Taylor expansion and no derivative of `f` is used,
and `g` is only expanded at the starting point.

The solution enters through its integral equation on `[0, T]`, outside one null set. It need not be
adapted or continuous, and the paths of `W` need not be continuous; the paths of the Itô integral
are.

## Main results

* `TauCeti.Probability.IsItoIntegral.exists_lintegral_itoTaylor_remainder_sq_le`: the bound for
  measurable `f` and arbitrary `g` which are Lipschitz at `x₀`, where
  `g x = g x₀ + d (x - x₀) + O((x - x₀) ^ 2)` at `x₀`, with `d` in place of `g'(x₀)`.
* `TauCeti.Probability.exists_itoTaylor_local_remainder_bound`: the bound for
  `TauCeti.milsteinScheme` when `f` and `g` are Lipschitz and `g` is `C²` at `x₀`.

## References

* G. J. Lord, C. E. Powell, T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, Proposition 8.31, (8.56)–(8.57), p. 339.
* P. E. Kloeden, E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, §10.3, (3.1), p. 345.
* B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
  `NASC/StochasticEquations/TimeStepping.lean`: `NASC.exists_itoTaylor_local_remainder_bound`
  states a local error bound of this kind, without a proof. The proofs of this file are new.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X H I : ℝ≥0 → Ω → ℝ} {f g : ℝ → ℝ} {x₀ d : ℝ} {T L : ℝ≥0}

/-- The second and fourth moments of the running maximum of `|X - x₀|`. -/
private theorem exists_lintegral_iSup_sub_pow_le
    (hfL : ∀ x, |f x - f x₀| ≤ L * |x - x₀|) (hgL : ∀ x, |g x - g x₀| ≤ L * |x - x₀|)
    (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W X H I : ℝ≥0 → Ω → ℝ},
      IsItoIntegral ℱ P W H I → IsFilteredPreBrownianReal ℱ W P →
      (∀ᵐ q ∂(timeMeasure T).prod P, g (X q.1 q.2) = H q.1 q.2) →
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = x₀ + (∫ s, f (X s ω) ∂timeMeasure t) + I t ω) →
      ∀ t ≤ T, ∫⁻ ω, (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 2 ∂P ≤ C * t ∧
        ∫⁻ ω, (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 4 ∂P ≤ C * (t : ℝ≥0∞) ^ 2 := by
  let a : ℝ≥0 := max ‖f x₀‖₊ ‖g x₀‖₊
  obtain ⟨C₂, h₂⟩ := IsItoIntegral.exists_lintegral_iSup_eNorm_rpow_le_of_le_add_mul
    (p := 2) (by norm_num) T a L
  obtain ⟨C₄, h₄⟩ := IsItoIntegral.exists_lintegral_iSup_eNorm_rpow_le_of_le_add_mul
    (p := 4) (by norm_num) T a L
  refine ⟨max C₂ C₄, ?_⟩
  intro Ω mΩ ℱ P W X H I hI hW hH hX t ht
  have heq : ∀ᵐ ω ∂P, ∀ s ≤ T, X s ω - x₀ = (∫ r, f (X r ω) ∂timeMeasure s) + I s ω :=
    hX.mono fun ω hω s hs ↦ by rw [hω s hs]; ring
  have hβ : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure T, |f (X s ω)| ≤ a + L * |X s ω - x₀| :=
    .of_forall fun ω ↦ .of_forall fun s ↦
      norm_le_add_mul_norm_sub (u := f) (hfL (X s ω)) (by simp [a])
  have hg : ∀ᵐ q ∂(timeMeasure T).prod P, |H q.1 q.2| ≤ a + L * |X q.1 q.2 - x₀| :=
    hH.mono fun q hq ↦ hq ▸ norm_le_add_mul_norm_sub (u := g) (hgL (X q.1 q.2)) (by simp [a])
  specialize h₂ (Z := fun s ω ↦ X s ω - x₀) (β := fun s ω ↦ f (X s ω)) hI hW heq hβ hg t ht
  specialize h₄ (Z := fun s ω ↦ X s ω - x₀) (β := fun s ω ↦ f (X s ω)) hI hW heq hβ hg t ht
  constructor
  · refine le_trans (by simpa using h₂) (mul_le_mul_left ?_ _)
    exact_mod_cast le_max_left C₂ C₄
  · rw [show (4 : ℝ) / 2 = 2 by norm_num] at h₄
    refine le_trans (by simpa using h₄) (mul_le_mul_left ?_ _)
    exact_mod_cast le_max_right C₂ C₄

/-- The mean square of the stochastic integral of `g (X) - g x₀` is of second order in time. -/
private theorem lintegral_sub_mul_sq_le (hW : IsFilteredPreBrownianReal ℱ W P)
    {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral ℱ P W (fun t ω ↦ H t ω - g x₀) N)
    (hgL : ∀ x, |g x - g x₀| ≤ L * |x - x₀|)
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, g (X q.1 q.2) = H q.1 q.2) {C : ℝ≥0}
    (hC : ∀ t ≤ T, ∫⁻ ω, (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 2 ∂P ≤ C * t) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖N t ω‖ₑ ^ 2 ∂P ≤ (L ^ 2 * C : ℝ≥0) * (t : ℝ≥0∞) ^ 2 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine (hN.lintegral_eNorm_sq_le hW t).trans (lintegral_timeMeasure_prod_le (k := 1)
    (f := fun s ω ↦ ‖H s ω - g x₀‖ₑ ^ 2) ?_)
  filter_upwards [ae_mem_Ioc_timeMeasure t,
    Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono (timeMeasure_mono ht) le_rfl) hH)]
    with s hs hHs
  calc ∫⁻ ω, ‖H s ω - g x₀‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (L : ℝ≥0∞) ^ 2 * (⨆ r ≤ s, ‖X r ω - x₀‖ₑ) ^ 2 ∂P := by
        refine lintegral_mono_ae (hHs.mono fun ω hω ↦ ?_)
        rw [← hω, ← mul_pow]
        gcongr
        calc ‖g (X s ω) - g x₀‖ₑ ≤ L * ‖X s ω - x₀‖ₑ := by
              apply (enorm_le_coe_mul_enorm_iff _ _ _).2
              simpa only [Real.norm_eq_abs] using hgL (X s ω)
          _ ≤ _ := by
              gcongr
              exact le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖X r ω - x₀‖ₑ) s le_rfl
    _ ≤ (L : ℝ≥0∞) ^ 2 * (C * s) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
        exact hC s (hs.2.trans ht)
    _ = _ := by
        push_cast
        ring

/-- The pointwise estimate of the remainder of the integrand: `G` is the Taylor remainder of `g`
plus `d` times the drift and the stochastic integral `N` of `g (X) - g x₀`. -/
private theorem eNorm_sq_le_of_eq {G z D n : ℝ} {S : ℝ≥0∞} {M a s : ℝ≥0} (hs : s ≤ T)
    (hG : |G - d * (D + n)| ≤ M * |z| ^ 2) (hz : ‖z‖ₑ ≤ S) (hD : ‖D‖ₑ ≤ s * (a + L * S)) :
    ‖G‖ₑ ^ 2 ≤ (2 * M ^ 2 + 8 * ‖d‖₊ ^ 2 * T ^ 2 * L ^ 2 : ℝ≥0) * S ^ 4 +
      (8 * ‖d‖₊ ^ 2 * (a ^ 2 + L ^ 2) : ℝ≥0) * (s : ℝ≥0∞) ^ 2 +
        (4 * ‖d‖₊ ^ 2 : ℝ≥0) * ‖n‖ₑ ^ 2 := by
  have hS : S ^ 2 ≤ 1 + S ^ 4 := by
    rcases le_total S 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  have h₁ : ‖G - d * (D + n)‖ₑ ≤ M * S ^ 2 := by
    refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left₀ zero_le hz 2) _)
    rw [← eNorm_pow]
    apply (enorm_le_coe_mul_enorm_iff _ _ _).2
    simpa only [norm_pow, Real.norm_eq_abs] using hG
  have h₂ : ‖d * D‖ₑ ^ 2 ≤ ‖d‖ₑ ^ 2 * (s ^ 2 * (2 * (a ^ 2 + L ^ 2 * (1 + S ^ 4)))) := by
    rw [eNorm_mul, mul_pow]
    gcongr
    calc ‖D‖ₑ ^ 2 ≤ (s * (a + L * S)) ^ 2 := by gcongr
      _ = s ^ 2 * (a + L * S) ^ 2 := mul_pow _ _ _
      _ ≤ s ^ 2 * (2 * (a ^ 2 + (L * S) ^ 2)) := by gcongr; exact ENNReal.add_sq_le _ _
      _ ≤ _ := by rw [mul_pow]; gcongr
  calc ‖G‖ₑ ^ 2 = ‖G - d * (D + n) + (d * D + d * n)‖ₑ ^ 2 := by rw [← mul_add, sub_add_cancel]
    _ ≤ (‖G - d * (D + n)‖ₑ + (‖d * D‖ₑ + ‖d * n‖ₑ)) ^ 2 := by
        gcongr
        exact (eNorm_add_le _ _).trans (add_le_add_right (eNorm_add_le _ _) _)
    _ ≤ 2 * (‖G - d * (D + n)‖ₑ ^ 2 + 2 * (‖d * D‖ₑ ^ 2 + ‖d * n‖ₑ ^ 2)) := by
        refine (ENNReal.add_sq_le _ _).trans ?_
        gcongr
        exact ENNReal.add_sq_le _ _
    _ ≤ 2 * ((M * S ^ 2) ^ 2 + 2 * (‖d‖ₑ ^ 2 * (s ^ 2 * (2 * (a ^ 2 + L ^ 2 * (1 + S ^ 4)))) +
          ‖d‖ₑ ^ 2 * ‖n‖ₑ ^ 2)) := by
        rw [eNorm_mul d n, mul_pow ‖d‖ₑ]
        gcongr
    _ = 2 * M ^ 2 * S ^ 4 + 8 * ‖d‖ₑ ^ 2 * s ^ 2 * L ^ 2 * S ^ 4 +
          8 * ‖d‖ₑ ^ 2 * (a ^ 2 + L ^ 2) * s ^ 2 + 4 * ‖d‖ₑ ^ 2 * ‖n‖ₑ ^ 2 := by ring
    _ ≤ 2 * M ^ 2 * S ^ 4 + 8 * ‖d‖ₑ ^ 2 * T ^ 2 * L ^ 2 * S ^ 4 +
          8 * ‖d‖ₑ ^ 2 * (a ^ 2 + L ^ 2) * s ^ 2 + 4 * ‖d‖ₑ ^ 2 * ‖n‖ₑ ^ 2 := by gcongr
    _ = _ := by
        push_cast
        simp only [eNorm_eq_nnNorm]
        ring

/-- The mean square of the integrand `g (X) - g x₀ - d g x₀ W` of the remainder is of second order
in time. -/
private theorem exists_lintegral_integrand_sq_le {M : ℝ≥0}
    (hfL : ∀ x, |f x - f x₀| ≤ L * |x - x₀|) (hgL : ∀ x, |g x - g x₀| ≤ L * |x - x₀|)
    (hgd : ∀ x, |g x - g x₀ - d * (x - x₀)| ≤ M * |x - x₀| ^ 2)
    (T C : ℝ≥0) :
    ∃ C' : ℝ≥0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W X H I : ℝ≥0 → Ω → ℝ},
      IsItoIntegral ℱ P W H I → IsFilteredPreBrownianReal ℱ W P →
      (∀ᵐ ω ∂P, Continuous (W · ω)) →
      (∀ᵐ q ∂(timeMeasure T).prod P, g (X q.1 q.2) = H q.1 q.2) →
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = x₀ + (∫ s, f (X s ω) ∂timeMeasure t) + I t ω) →
      (∀ t ≤ T, ∫⁻ ω, (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 2 ∂P ≤ C * t ∧
        ∫⁻ ω, (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 4 ∂P ≤ C * (t : ℝ≥0∞) ^ 2) →
      ∀ᵐ s ∂timeMeasure T,
        ∫⁻ ω, ‖H s ω - g x₀ - d * g x₀ * W s ω‖ₑ ^ 2 ∂P ≤ C' * (s : ℝ≥0∞) ^ 2 := by
  set K₁ : ℝ≥0 := 2 * M ^ 2 + 8 * ‖d‖₊ ^ 2 * T ^ 2 * L ^ 2
  set K₂ : ℝ≥0 := 8 * ‖d‖₊ ^ 2 * (‖f x₀‖₊ ^ 2 + L ^ 2)
  set K₃ : ℝ≥0 := 4 * ‖d‖₊ ^ 2
  refine ⟨K₁ * C + K₂ + K₃ * (L ^ 2 * C), ?_⟩
  intro Ω mΩ ℱ P W X H I hI hW hWc hH hX hC
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hN : IsItoIntegral ℱ P W (fun t ω ↦ H t ω - g x₀) (fun t ω ↦ I t ω - g x₀ * W t ω) := by
    simpa [Pi.sub_def, Pi.smul_def] using
      hI.sub ((IsItoIntegral.one hWc hW.eval_zero_ae_eq_zero).smul (g x₀))
  filter_upwards [ae_mem_Ioc_timeMeasure T, Measure.ae_ae_of_ae_prod hH] with s hs hHs
  calc ∫⁻ ω, ‖H s ω - g x₀ - d * g x₀ * W s ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, K₁ * (⨆ r ≤ s, ‖X r ω - x₀‖ₑ) ^ 4 + K₂ * (s : ℝ≥0∞) ^ 2 +
          K₃ * ‖I s ω - g x₀ * W s ω‖ₑ ^ 2 ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hHs, hX] with ω hω hXω
        have hle {r : ℝ≥0} (hr : r ≤ s) : ‖X r ω - x₀‖ₑ ≤ ⨆ r ≤ s, ‖X r ω - x₀‖ₑ :=
          le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖X r ω - x₀‖ₑ) r hr
        refine eNorm_sq_le_of_eq (z := X s ω - x₀) (D := ∫ r, f (X r ω) ∂timeMeasure s) hs.2 ?_
          (hle le_rfl) ?_
        · convert hgd (X s ω) using 2
          rw [← hω]
          linear_combination d * hXω s hs.2
        · calc ‖∫ r, f (X r ω) ∂timeMeasure s‖ₑ ≤ ∫⁻ r, ‖f (X r ω)‖ₑ ∂timeMeasure s :=
                eNorm_integral_le_lintegral_eNorm _
            _ ≤ ∫⁻ _, (‖f x₀‖₊ + L * ⨆ r ≤ s, ‖X r ω - x₀‖ₑ) ∂timeMeasure s := by
                refine lintegral_mono_ae ((ae_mem_Ioc_timeMeasure s).mono fun r hr ↦ ?_)
                refine le_trans ?_ (add_le_add_right (mul_le_mul_right (hle hr.2) _) _)
                apply eNorm_le_add_mul_eNorm
                simpa only [coe_nnNorm, Real.norm_eq_abs] using
                  norm_le_add_mul_norm_sub (u := f) (hfL (X r ω)) (le_refl ‖f x₀‖)
            _ = _ := by rw [lintegral_const, timeMeasure_univ, mul_comm]
    _ = K₁ * ∫⁻ ω, (⨆ r ≤ s, ‖X r ω - x₀‖ₑ) ^ 4 ∂P + K₂ * (s : ℝ≥0∞) ^ 2 +
          K₃ * ∫⁻ ω, ‖I s ω - g x₀ * W s ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_right' _
            (((hN.aestronglyMeasurable hW.adapted s).eNorm.pow_const 2).const_mul _),
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ K₁ * (C * (s : ℝ≥0∞) ^ 2) + K₂ * (s : ℝ≥0∞) ^ 2 +
          K₃ * ((L ^ 2 * C : ℝ≥0) * (s : ℝ≥0∞) ^ 2) := by
        gcongr
        · exact (hC s hs.2).2
        · exact lintegral_sub_mul_sq_le hW hN hgL hH (fun t ht ↦ (hC t ht).1) hs.2
    _ = _ := by
        push_cast
        ring

/-- The mean square of the drift remainder `∫₀ᵗ (f (X) - f x₀) ds` is of third order in time. -/
private theorem lintegral_drift_sub_sq_le (hfL : ∀ x, |f x - f x₀| ≤ L * |x - x₀|) {C : ℝ≥0}
    {t : ℝ≥0} (hC : ∫⁻ ω, (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 2 ∂P ≤ C * t) :
    ∫⁻ ω, ‖∫ s, (f (X s ω) - f x₀) ∂timeMeasure t‖ₑ ^ 2 ∂P ≤
      (L ^ 2 * C : ℝ≥0) * (t : ℝ≥0∞) ^ 3 := by
  calc ∫⁻ ω, ‖∫ s, (f (X s ω) - f x₀) ∂timeMeasure t‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ((t : ℝ≥0∞) * L) ^ 2 * (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← mul_pow]
        gcongr
        calc ‖∫ s, (f (X s ω) - f x₀) ∂timeMeasure t‖ₑ
            ≤ ∫⁻ s, ‖f (X s ω) - f x₀‖ₑ ∂timeMeasure t := eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ _, L * (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ∂timeMeasure t := by
              refine lintegral_mono_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ ?_)
              refine le_trans ?_ (mul_le_mul_right
                (le_iSup₂ (f := fun r (_ : r ≤ t) ↦ ‖X r ω - x₀‖ₑ) s hs.2) _)
              apply (enorm_le_coe_mul_enorm_iff _ _ _).2
              simpa only [Real.norm_eq_abs] using hfL (X s ω)
          _ = _ := by rw [lintegral_const, timeMeasure_univ]; ring
    _ ≤ ((t : ℝ≥0∞) * L) ^ 2 * (C * t) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
    _ = _ := by
        push_cast
        ring

/-- The local error bound for a driver with a predictable version `V` of continuous paths. -/
private theorem exists_lintegral_sq_le_of_isStronglyPredictable (hf : Measurable f)
    (hfL : ∀ x, |f x - f x₀| ≤ L * |x - x₀|) (hgL : ∀ x, |g x - g x₀| ≤ L * |x - x₀|)
    (hgd : (fun x ↦ g x - g x₀ - d * (x - x₀)) =O[𝓝 x₀] fun x ↦ (x - x₀) ^ 2)
    (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {V X H I : ℝ≥0 → Ω → ℝ},
      IsFilteredPreBrownianReal ℱ V P → IsStronglyPredictable ℱ V →
      (∀ᵐ ω ∂P, Continuous (V · ω)) → IsItoIntegral ℱ P V H I →
      (∀ᵐ q ∂(timeMeasure T).prod P, g (X q.1 q.2) = H q.1 q.2) →
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = x₀ + (∫ s, f (X s ω) ∂timeMeasure t) + I t ω) →
      ∀ h ≤ T, ∫⁻ ω, ‖X h ω - x₀ - f x₀ * h - g x₀ * V h ω -
        d * g x₀ / 2 * (V h ω ^ 2 - h)‖ₑ ^ 2 ∂P ≤ C * (h : ℝ≥0∞) ^ 3 := by
  have htop := IsBigO.top_sub_sub_of_nhds (g := g) (x₀ := x₀) (L := L)
    (φ := d • ContinuousLinearMap.id ℝ ℝ)
    (by simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs] using hgd) (by simpa only [Real.norm_eq_abs] using hgL)
  obtain ⟨M, hM0, hM⟩ := htop.exists_nonneg
  have hbound (x : ℝ) : |g x - g x₀ - d * (x - x₀)| ≤ (⟨M, hM0⟩ : ℝ≥0) * |x - x₀| ^ 2 := by
    simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      norm_pow, Real.norm_eq_abs, abs_abs] using isBigOWith_top.1 hM x
  obtain ⟨C, hC⟩ := exists_lintegral_iSup_sub_pow_le hfL hgL T
  obtain ⟨C', hC'⟩ := exists_lintegral_integrand_sq_le hfL hgL hbound T C
  refine ⟨2 * (L ^ 2 * C + C'), ?_⟩
  intro Ω mΩ ℱ P V X H I hV hVp hVc hI hH hX h hh
  specialize hC hI hV hH hX
  specialize hC' hI hV hVc hH hX hC
  -- The stochastic part of the error is the Itô integral of `H - g x₀ - d g x₀ V`.
  have hR : IsItoIntegral ℱ P V (fun t ω ↦ H t ω - g x₀ - d * g x₀ * V t ω)
      fun t ω ↦ I t ω - g x₀ * V t ω - d * g x₀ * ((V t ω ^ 2 - t) / 2) := by
    have hsq := (hV.isItoIntegral_iff_indist_sq_sub hVc hVp fun T ↦ .rfl).2 .rfl
    simpa [Pi.sub_def, Pi.smul_def] using
      (hI.sub ((IsItoIntegral.one hVc hV.eval_zero_ae_eq_zero).smul (g x₀))).sub
        (hsq.smul (d * g x₀))
  have hRh := (hR.lintegral_eNorm_sq_le hV h).trans (lintegral_timeMeasure_prod_le (k := 2)
    (f := fun s ω ↦ ‖H s ω - g x₀ - d * g x₀ * V s ω‖ₑ ^ 2) (ae_mono (timeMeasure_mono hh) hC'))
  calc _ ≤ ∫⁻ ω, 2 * (‖∫ s, (f (X s ω) - f x₀) ∂timeMeasure h‖ₑ ^ 2 +
        ‖I h ω - g x₀ * V h ω - d * g x₀ * ((V h ω ^ 2 - h) / 2)‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hX, hI.ae_continuous] with ω hω hIω
        refine le_trans ?_ (ENNReal.add_sq_le _ _)
        have hint := integrable_comp_timeMeasure_of_eq_integral_add (a := ‖f x₀‖₊)
          (L := L) (c := x₀) hf (fun y ↦ by
            simpa only [coe_nnNorm, Real.norm_eq_abs] using
              norm_le_add_mul_norm_sub (u := f) (hfL y) (le_refl ‖f x₀‖)) hIω.continuousOn
              fun t ht ↦ hω t (ht.trans hh)
        rw [integral_sub hint (integrable_const _), hω h hh, integral_const, Measure.real,
          timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul]
        gcongr
        refine le_trans (le_of_eq ?_) (eNorm_add_le _ _)
        congr 1
        ring
    _ ≤ 2 * ((L ^ 2 * C : ℝ≥0) * (h : ℝ≥0∞) ^ 3 + C' * (h : ℝ≥0∞) ^ 3) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _
          ((hR.aestronglyMeasurable hV.adapted h).eNorm.pow_const 2)]
        gcongr
        exact lintegral_drift_sub_sq_le hfL (hC h hh).1
    _ = _ := by
        push_cast
        ring

/-- **The local mean-square error of one Milstein step.** Let `W` be a pre-Brownian motion relative
to the filtration `ℱ` and let `X` solve `X t = x₀ + ∫₀ᵗ f (X s) ds + ∫₀ᵗ g (X s) dW` on `[0, T]`,
the last term being an Itô integral `I` of a predictable process `H` that agrees with `g (X)`
almost everywhere on `(0, T] × Ω`. Suppose that `f` is measurable, that `f` and `g` satisfy the
Lipschitz bound `|u x - u x₀| ≤ L |x - x₀|` at `x₀`, and that
`g x = g x₀ + d (x - x₀) + O((x - x₀) ^ 2)` as `x → x₀`. Then one constant `C` depending only
on `f, g, x₀, d, L, T` gives, for all `h ≤ T`,
`E |X h - x₀ - f(x₀) h - g(x₀) W h - d g(x₀) / 2 ((W h) ^ 2 - h)| ^ 2 ≤ C h ^ 3`. -/
theorem IsItoIntegral.exists_lintegral_itoTaylor_remainder_sq_le
    (hf : Measurable f)
    (hfL : ∀ x, |f x - f x₀| ≤ L * |x - x₀|) (hgL : ∀ x, |g x - g x₀| ≤ L * |x - x₀|)
    (hgd : (fun x ↦ g x - g x₀ - d * (x - x₀)) =O[𝓝 x₀] fun x ↦ (x - x₀) ^ 2)
    (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W X H I : ℝ≥0 → Ω → ℝ},
      IsItoIntegral ℱ P W H I → IsFilteredPreBrownianReal ℱ W P →
      (∀ᵐ q ∂(timeMeasure T).prod P, g (X q.1 q.2) = H q.1 q.2) →
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = x₀ + (∫ s, f (X s ω) ∂timeMeasure t) + I t ω) →
      ∀ h ≤ T, ∫⁻ ω, ‖X h ω - x₀ - f x₀ * h - g x₀ * W h ω -
        d * g x₀ / 2 * (W h ω ^ 2 - h)‖ₑ ^ 2 ∂P ≤ C * (h : ℝ≥0∞) ^ 3 := by
  obtain ⟨C, hC⟩ := exists_lintegral_sq_le_of_isStronglyPredictable hf hfL hgL hgd T
  refine ⟨C, ?_⟩
  intro Ω mΩ ℱ P W X H I hI hW hH hX h hh
  obtain ⟨V, hVp, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_ae_eq
  refine (lintegral_congr_ae ?_).trans_le (hC hV hVp hVB.cont
    (hI.congr_integrator fun t ↦ (hVW t).symm) hH hX h hh)
  filter_upwards [hVW h] with ω hω
  rw [hω]

/-- **The local mean-square error of the Milstein scheme.** Let `W` be a pre-Brownian motion
relative to the filtration `ℱ`, and let `X` solve
`X t = x₀ + ∫₀ᵗ f (X s) ds + ∫₀ᵗ g (X s) dW` on `[0, T]`, the last term being an Itô integral `I` of
a predictable process `H` that agrees with `g (X)` almost everywhere on `(0, T] × Ω`. If `f` and `g`
are Lipschitz and `g` is `C²` at `x₀`, then the mean-square error of one step of the Milstein scheme
from `x₀` is at most `C h ^ 3` for all steps `h ≤ T`, with `C` depending only on `f, g, x₀, T`.
The bound holds for the lower integral even when the square of the error is not measurable,
and also for the Bochner integral. -/
theorem exists_itoTaylor_local_remainder_bound
    (hf : ∃ K, LipschitzWith K f) (hg : ∃ K, LipschitzWith K g) (hg₂ : ContDiffAt ℝ 2 g x₀)
    (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W X H I : ℝ≥0 → Ω → ℝ},
      IsFilteredPreBrownianReal ℱ W P →
      (uncurry (fun t ω ↦ g (X t ω)) =ᵐ[(timeMeasure T).prod P] uncurry H) →
      IsItoIntegral ℱ P W H I →
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = x₀ + (∫ s, f (X s ω) ∂timeMeasure t) + I t ω) →
      ∀ h ≤ T,
      ∫⁻ ω, ‖X h ω - milsteinScheme f g h W x₀ 1 ω‖ₑ ^ 2 ∂P ≤ C * (h : ℝ≥0∞) ^ 3 ∧
        ∫ ω, (X h ω - milsteinScheme f g h W x₀ 1 ω) ^ 2 ∂P ≤ C * (h : ℝ) ^ 3 := by
  obtain ⟨Kf, hKf⟩ := hf
  obtain ⟨Kg, hKg⟩ := hg
  have hL {u : ℝ → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (hK : K ≤ max Kf Kg) (x : ℝ) :
      |u x - u x₀| ≤ (max Kf Kg : ℝ≥0) * |x - x₀| := by
    simpa only [Real.dist_eq] using (hu.weaken hK).dist_le_mul x x₀
  have hgd : (fun x ↦ g x - g x₀ - deriv g x₀ * (x - x₀)) =O[𝓝 x₀] fun x ↦ (x - x₀) ^ 2 := by
    have h := hg₂.isBigO_sub_sub_fderiv.comp_tendsto
      ((continuous_id.prodMk continuous_const).tendsto' x₀ (x₀, x₀) rfl)
    simpa [Function.comp_def, mul_comm] using h
  obtain ⟨C, hC⟩ := IsItoIntegral.exists_lintegral_itoTaylor_remainder_sq_le
    hKf.continuous.measurable (hL hKf (le_max_left _ _)) (hL hKg (le_max_right _ _)) hgd T
  refine ⟨C, ?_⟩
  intro Ω mΩ ℱ P W X H I hW hH hI hX h hh
  have key :
      ∫⁻ ω, ‖X h ω - milsteinScheme f g h W x₀ 1 ω‖ₑ ^ 2 ∂P ≤ C * (h : ℝ≥0∞) ^ 3 := by
    refine (lintegral_congr_ae ?_).trans_le (hC hI hW hH hX h hh)
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    have hω' : W 0 ω = 0 := hω
    congr 2
    rw [milsteinScheme_one, hω', sub_zero]
    ring
  refine ⟨key, ?_⟩
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans ?_)
  refine (ENNReal.toReal_mono (by finiteness) (le_trans (le_of_eq ?_) key)).trans_eq
    (by simp)
  simp only [ofReal_norm, eNorm_pow]

end TauCeti.Probability
