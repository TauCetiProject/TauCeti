/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Zigzag.Conditional
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Zigzag concavity along simple martingale transforms

A zigzag-concave function evaluated on a simple martingale and its predictable
unimodular transform has decreasing integrals on every finite-measure past event.
The martingale may be defined on an infinite measure space and need only be a
martingale on a cover. Neither continuity of the observable nor global
integrability of the paths is required for this local inequality.

When the observable is integrable and the conditioning levels are sigma-finite,
it is a supermartingale. A power majorant with nonpositive initial values gives
the corresponding terminal Lᵖ bound on each finite-measure initial event, and
exhaustion gives the same bound on a sigma-finite initial level.
The initial pair can be arbitrary; only the subsequent increments must be related
by predictable phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.5, pp. 329–336.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.ZigzagConcave

variable {𝕂 E Ω : Type*} [NormedField 𝕂] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Module 𝕂 E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {U : E → E → ℝ}
  {f g : (n : ℕ) → @SimpleFunc Ω (F n) E}
  {c : (n : ℕ) → @SimpleFunc Ω (F n) 𝕂}

private theorem setIntegral_succ_le (hU : ZigzagConcave 𝕂 U)
    (hf : MartingaleOnCover (fun n ↦ (f n : Ω → E)) F μ) (n : ℕ)
    (hc : ∀ᵐ ω ∂μ, ‖c n ω‖ = 1)
    (hstep : ∀ᵐ ω ∂μ,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω))
    {s : Set Ω} (hs : MeasurableSet[F n] s) (hμs : μ s < ∞) :
    ∫ ω in s, U (f (n + 1) ω) (g (n + 1) ω) ∂μ ≤
      ∫ ω in s, U (f n ω) (g n ω) ∂μ := by
  let d := (f (n + 1)).toLargerSpace (F.le (n + 1)) - (f n).toLargerSpace (F.le n)
  have hd (A : Set Ω) (hA : MeasurableSet[F n] A) (hμA : μ A < ∞) :
      ∫ ω in A, d ω ∂μ = 0 := by
    have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hμA⟩
    have hdint := d.integrable_of_isFiniteMeasure (μ := μ.restrict A)
    simpa only [Pi.zero_apply, integral_zero, Pi.sub_apply, d, _root_.sub_apply,
      SimpleFunc.coe_toLargerSpace_eq] using
      ((hf.isRelativeCondExp_sub n.le_succ).setIntegral_eq hA hdint
        (integrable_zero _ _ _)).symm
  have h := hU.setIntegral_simpleFunc_le (F.le n) (f n) (g n) (c n) d hd hc hs hμs
  have heq : (fun ω ↦ U (f n ω + d ω) (g n ω + c n ω • d ω)) =ᵐ[μ]
      fun ω ↦ U (f (n + 1) ω) (g (n + 1) ω) := by
    filter_upwards [hstep] with ω hω
    simp only [d, _root_.sub_apply, SimpleFunc.coe_toLargerSpace_eq, add_sub_cancel]
    rw [hω]
  rwa [integral_congr_ae (ae_restrict_of_ae heq)] at h

/-- Iterated conditional Jensen for a simple martingale and a predictable phase transform,
on any finite-measure event measurable at the earlier time. Only the increments between
the two observation times are constrained. No sigma-finiteness or global integrability
of the paths or the observable is needed. -/
theorem setIntegral_simple_martingale_le (hU : ZigzagConcave 𝕂 U)
    (hf : MartingaleOnCover (fun n ↦ (f n : Ω → E)) F μ)
    {a b : ℕ} (hab : a ≤ b)
    (hc : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ, ‖c n ω‖ = 1)
    (hstep : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω))
    {s : Set Ω} (hs : MeasurableSet[F a] s) (hμs : μ s < ∞) :
    ∫ ω in s, U (f b ω) (g b ω) ∂μ ≤ ∫ ω in s, U (f a ω) (g a ω) ∂μ := by
  have hle (j : ℕ) (hj : a ≤ j) (hjb : j ≤ b) :
      ∫ ω in s, U (f j ω) (g j ω) ∂μ ≤ ∫ ω in s, U (f a ω) (g a ω) ∂μ := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j haj ih =>
      exact (setIntegral_succ_le hU hf j (hc j haj (by omega))
        (hstep j haj (by omega)) (F.mono haj s hs) hμs).trans (ih (by omega))
  exact hle b hab le_rfl

/-- A zigzag-concave observable of a simple martingale and its predictable phase transform
is a supermartingale, provided its values are integrable. The underlying measure may be
infinite; sigma-finiteness is required only on the conditioning levels. -/
theorem supermartingale_simple_martingale [SigmaFiniteFiltration μ F]
    (hU : ZigzagConcave 𝕂 U)
    (hf : MartingaleOnCover (fun n ↦ (f n : Ω → E)) F μ)
    (hc : ∀ n, ∀ᵐ ω ∂μ, ‖c n ω‖ = 1)
    (hstep : ∀ n, ∀ᵐ ω ∂μ,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω))
    (hint : ∀ n, Integrable (fun ω ↦ U (f n ω) (g n ω)) μ) :
    Supermartingale (fun n ω ↦ U (f n ω) (g n ω)) F μ := by
  let obs (n : ℕ) := @SimpleFunc.map Ω (E × E) ℝ (F n)
    (fun z ↦ U z.1 z.2) (@SimpleFunc.pair Ω E E (F n) (f n) (g n))
  have hadp : StronglyAdapted F (fun n ω ↦ U (f n ω) (g n ω)) :=
    fun n ↦ (obs n).stronglyMeasurable
  apply supermartingale_nat_of_condExp_succ_le hadp hint
  intro n
  apply ae_le_of_ae_le_trim (hm := F.le n)
  apply ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim (F.le n) stronglyMeasurable_condExp)
    ((hint n).trim (F.le n) (hadp n))
  intro s hs hμs
  rw [← setIntegral_trim (F.le n) stronglyMeasurable_condExp hs,
    ← setIntegral_trim (F.le n) (hadp n) hs,
    setIntegral_condExp (F.le n) (hint (n + 1)) hs]
  exact setIntegral_succ_le hU hf n (hc n) (hstep n) hs
    (by simpa only [trim_measurableSet_eq (F.le n) hs] using hμs)

/-- A zigzag-concave power majorant gives a terminal Lᵖ bound for a simple predictable
phase transform on every finite-measure initial event. The initial observable must be
nonpositive on that event. The exponent is any finite extended exponent, including zero,
and the comparison constant is unchanged. -/
theorem eLpNorm_simple_martingale_restrict_le (hU : ZigzagConcave 𝕂 U)
    (hf : MartingaleOnCover (fun n ↦ (f n : Ω → E)) F μ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (C : ℝ≥0)
    (hmajorant : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y)
    {a b : ℕ} (hab : a ≤ b)
    (hc : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ, ‖c n ω‖ = 1)
    (hstep : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω))
    {s : Set Ω} (hs : MeasurableSet[F a] s) (hμs : μ s < ∞)
    (hinit : ∀ᵐ ω ∂μ.restrict s, U (f a ω) (g a ω) ≤ 0) :
    eLpNorm (g b) p (μ.restrict s) ≤ C * eLpNorm (f b) p (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
  let X := (f b).toLargerSpace (F.le b)
  let Y := (g b).toLargerSpace (F.le b)
  have hobs := ((X.pair Y).map (fun z ↦ U z.1 z.2)).integrable_of_isFiniteMeasure
    (μ := μ.restrict s)
  have hX := X.memLp_of_isFiniteMeasure p (μ.restrict s)
  exact hX.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos
    Y.stronglyMeasurable.aestronglyMeasurable hp hobs
    (.of_forall fun ω ↦ hmajorant _ _)
    ((hU.setIntegral_simple_martingale_le hf hab hc hstep hs hμs).trans
      (integral_nonpos_of_ae hinit))

/-- A zigzag-concave power majorant bounds a simple predictable phase transform on a
sigma-finite conditioning level, with the same constant as its power obstacle. No global
integrability or Lᵖ membership of either path is assumed. The initial observable may be
any nonpositive function, in particular the constant `U 0 0` for zero-start paths. -/
theorem eLpNorm_simple_martingale_le (hU : ZigzagConcave 𝕂 U)
    (hf : MartingaleOnCover (fun n ↦ (f n : Ω → E)) F μ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (C : ℝ≥0)
    (hmajorant : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y)
    {a b : ℕ} (hab : a ≤ b) [SigmaFinite (μ.trim (F.le a))]
    (hc : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ, ‖c n ω‖ = 1)
    (hstep : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω))
    (hinit : ∀ᵐ ω ∂μ, U (f a ω) (g a ω) ≤ 0) :
    eLpNorm (g b) p μ ≤ C * eLpNorm (f b) p μ := by
  let S := spanningSets (μ.trim (F.le a))
  have hS (k : ℕ) : MeasurableSet[F a] (S k) :=
    measurableSet_spanningSets (μ.trim (F.le a)) k
  apply eLpNorm_le_of_forall_eLpNorm_indicator_le
    ((g b).stronglyMeasurable.mono (F.le b)).aestronglyMeasurable
    (fun k ↦ F.le a _ (hS k))
  · intro k
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (F.le a _ (hS k)).nullMeasurableSet]
    exact (hU.eLpNorm_simple_martingale_restrict_le hf hp C hmajorant hab hc hstep
      (hS k) (measure_spanningSets_trim_lt_top (F.le a) μ k)
      (ae_restrict_of_ae hinit)).trans
      (mul_le_mul' le_rfl (eLpNorm_mono_measure (f b) Measure.restrict_le_self))
  · exact .of_forall fun ω _ ↦ eventually_mem_spanningSets (μ.trim (F.le a)) ω

end TauCeti.ZigzagConcave
