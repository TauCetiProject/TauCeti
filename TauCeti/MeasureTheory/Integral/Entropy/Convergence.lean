/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Function.LpSeminorm.MomentTransfer
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm

/-!
# Passing entropy bounds to limits

For a family of nonnegative functions on a finite measure space whose entropy integrands
`g log g` are eventually integrable, an upper bound on entropy passes to an almost everywhere
limit when the integrals converge. The same holds for convergence in measure, by taking an almost
everywhere convergent subsequence. Integrability of the entropy integrand is assumed only for the
approximating functions. For the limit it is a conclusion, so these results apply when
approximation is used to establish a logarithmic Sobolev inequality beyond bounded functions.

The bounds may vary along the approximating family and converge to the asserted bound, and
they need only hold frequently, for example along a subsequence. The `L²` form concerns the
squared norms of functions with values in any normed additive commutative group.

The argument uses Fatou's lemma for the nonnegative functions `g log g + 1`; convergence of
the integrals controls the normalization term in entropy.

For a bounded function, entropy is moreover continuous under adding a constant that tends to zero
(`MeasureTheory.Measure.tendsto_entropy_add_const`). This removes the positive shift from
inequalities proved for `f² + a` with `a > 0`.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Entropy bounds pass to an almost everywhere limit of nonnegative functions if the integrals
converge and the `x log x` transforms of the approximating functions are eventually integrable.
The `x log x` transform of the limit is then integrable as well. No common integrable
dominating function is required. The approximating bounds may converge to the final bound, and
need only hold frequently. -/
theorem integrable_mul_log_and_entropy_le_of_tendsto_ae
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Ω → ℝ} {f : Ω → ℝ} {B : ι → ℝ} {C : ℝ}
    (hF : ∀ᶠ n in l, Integrable (fun x ↦ F n x * Real.log (F n x)) μ)
    (hF₀ : ∀ᶠ n in l, 0 ≤ᵐ[μ] F n)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) l (𝓝 (f x)))
    (hmass : Tendsto (fun n ↦ ∫ x, F n x ∂μ) l (𝓝 (∫ x, f x ∂μ)))
    (hbound : ∃ᶠ n in l, μ.entropy (F n) ≤ B n) (hB : Tendsto B l (𝓝 C)) :
    Integrable (fun x ↦ f x * Real.log (f x)) μ ∧ μ.entropy f ≤ C := by
  let G (n : ι) (x : Ω) := F n x * Real.log (F n x) + 1
  let g (x : Ω) := f x * Real.log (f x) + 1
  have hG : ∀ᶠ n in l, Integrable (G n) μ := hF.mono fun n hn ↦ hn.add (integrable_const 1)
  have hG₀ : ∀ᶠ n in l, 0 ≤ᵐ[μ] G n := hF₀.mono fun n hn ↦ hn.mono fun x hx ↦ by
    dsimp [G]
    have hx0 : (0 : ℝ) ≤ F n x := hx
    linarith only [hx0, Real.self_sub_one_le_mul_log hx0]
  have hGlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) l (𝓝 (g x)) :=
    hlim.mono fun x hx ↦ (Real.continuous_mul_log.continuousAt.tendsto.comp hx).add_const 1
  have hupper : Tendsto
      (fun n ↦ B n + (∫ x, F n x ∂μ) * Real.log (∫ x, F n x ∂μ) + μ.real Set.univ)
      l (𝓝 (C + (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) + μ.real Set.univ)) :=
    (hB.add (Real.continuous_mul_log.continuousAt.tendsto.comp hmass)).add_const _
  have hfatou (ε : ℝ) (hε : 0 < ε) : Integrable g μ ∧
      ∫ x, g x ∂μ ≤ C + (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) + μ.real Set.univ + ε := by
    have hb : ∃ᶠ n in l, ∫ x, G n x ∂μ ≤
        C + (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) + μ.real Set.univ + ε := by
      refine (hbound.and_eventually (hF.and
        (hupper.eventually_lt_const (lt_add_of_pos_right _ hε)))).mono fun n ⟨hbn, hn, hne⟩ ↦ ?_
      dsimp [G]
      rw [integral_add hn (integrable_const 1), integral_const]
      simp only [smul_eq_mul, mul_one]
      rw [entropy_def] at hbn
      linarith
    exact ⟨TauCeti.integrable_of_tendsto_of_integral_le hG hG₀ hGlim hb,
      TauCeti.integral_le_of_tendsto_of_integral_le hG hG₀ hGlim hb⟩
  have hg := (hfatou 1 zero_lt_one).1
  have hlog : Integrable (fun x ↦ f x * Real.log (f x)) μ :=
    (integrable_add_const_iff (c := (1 : ℝ))).mp hg
  refine ⟨hlog, ?_⟩
  have hle := le_of_forall_pos_le_add (fun ε hε ↦ (hfatou ε hε).2)
  dsimp [g] at hle
  rw [integral_add hlog (integrable_const 1), integral_const] at hle
  simp only [smul_eq_mul, mul_one] at hle
  rw [entropy_def]
  linarith

/-- Entropy bounds which hold frequently pass to a limit in measure of nonnegative functions when
the integrals converge and the entropy integrands of the approximating functions are eventually
integrable. Integrability of the limit's entropy integrand is a conclusion, rather than being
assumed. -/
theorem integrable_mul_log_and_entropy_le_of_tendstoInMeasure
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Ω → ℝ} {f : Ω → ℝ} {B : ι → ℝ} {C : ℝ}
    (hF : ∀ᶠ n in l, Integrable (fun x ↦ F n x * Real.log (F n x)) μ)
    (hF₀ : ∀ᶠ n in l, 0 ≤ᵐ[μ] F n) (hlim : TendstoInMeasure μ F l f)
    (hmass : Tendsto (fun n ↦ ∫ x, F n x ∂μ) l (𝓝 (∫ x, f x ∂μ)))
    (hbound : ∃ᶠ n in l, μ.entropy (F n) ≤ B n) (hB : Tendsto B l (𝓝 C)) :
    Integrable (fun x ↦ f x * Real.log (f x)) μ ∧ μ.entropy f ≤ C := by
  obtain ⟨u, hu, hbu⟩ := exists_seq_forall_of_frequently hbound
  obtain ⟨ns, hns, hae⟩ := (hlim.comp hu).exists_seq_tendsto_ae'
  have hv := hu.comp hns
  exact μ.integrable_mul_log_and_entropy_le_of_tendsto_ae
    (hv.eventually hF) (hv.eventually hF₀) hae (hmass.comp hv)
    (.of_forall fun n ↦ hbu (ns n)) (hB.comp hv)

/-- Entropy bounds on squared norms which hold frequently pass to an `L²` limit if the entropy
integrands of the approximating functions' squared norms are eventually integrable, and the
entropy integrand of the limit's squared norm is then integrable. The functions may take values
in any normed additive commutative group. This permits extending logarithmic Sobolev inequalities
from approximants without assuming entropy integrability of the limit. -/
theorem integrable_norm_sq_mul_log_norm_sq_and_entropy_le_of_tendsto_eLpNorm
    {E ι : Type*} [NormedAddCommGroup E] {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Ω → E} {f : Ω → E} {B : ι → ℝ} {C : ℝ}
    (hF : ∀ᶠ n in l, MemLp (F n) 2 μ)
    (hlog : ∀ᶠ n in l, Integrable (fun x ↦ ‖F n x‖ ^ 2 * Real.log (‖F n x‖ ^ 2)) μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (F n - f) 2 μ) l (𝓝 0))
    (hbound : ∃ᶠ n in l, μ.entropy (fun x ↦ ‖F n x‖ ^ 2) ≤ B n)
    (hB : Tendsto B l (𝓝 C)) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)) μ ∧
      μ.entropy (fun x ↦ ‖f x‖ ^ 2) ≤ C := by
  have := hbound.neBot
  have hf := memLp_of_tendsto_eLpNorm_sub two_ne_zero hF hlim
  have hs := tendsto_eLpNorm_norm_sq_sub hf hlim
  exact μ.integrable_mul_log_and_entropy_le_of_tendstoInMeasure hlog
    (.of_forall fun _ ↦ .of_forall fun _ ↦ sq_nonneg _)
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hs)
    (tendsto_integral_of_L1' _ (hF.mono fun _ hn ↦ hn.integrable_norm_pow' (p := 2)) hs)
    hbound hB

/-- The entropy of a bounded function `f` is the limit of the entropies of `f + a` as `a → 0`. The
function need not be nonnegative. -/
theorem tendsto_entropy_add_const {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {M : ℝ}
    (hM : ∀ᵐ x ∂μ, |f x| ≤ M) :
    Tendsto (fun a : ℝ ↦ μ.entropy fun x ↦ f x + a) (𝓝 0) (𝓝 (μ.entropy f)) := by
  have hbd : ∀ᶠ a : ℝ in 𝓝 0, ∀ᵐ x ∂μ, |f x + a| ≤ M + 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha
    have ha : |a| < 1 := by simpa using ha
    exact hM.mono fun x hx ↦ (abs_add_le _ _).trans (add_le_add hx ha.le)
  have hmeas (a : ℝ) : AEStronglyMeasurable (fun x ↦ f x + a) μ := hf.add_const a
  have hlim (x : Ω) : Tendsto (fun a : ℝ ↦ f x + a) (𝓝 0) (𝓝 (f x)) :=
    Continuous.tendsto' (by fun_prop) 0 _ (add_zero _)
  simp_rw [entropy_def]
  refine .sub ?_ (Real.continuous_mul_log.continuousAt.tendsto.comp ?_)
  · exact tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖(M + 1) * Real.log (M + 1)‖ + 1)
      (.of_forall fun a ↦ Real.continuous_mul_log.comp_aestronglyMeasurable (hmeas a))
      (hbd.mono fun a ha ↦ ha.mono fun x hx ↦ Real.norm_mul_log_le_of_abs_le hx)
      (integrable_const _)
      (.of_forall fun x ↦ Real.continuous_mul_log.continuousAt.tendsto.comp (hlim x))
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M + 1)
      (.of_forall hmeas) hbd (integrable_const _) (.of_forall hlim)

end MeasureTheory.Measure
