/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Zigzag.Conditional
public import TauCeti.Probability.Martingale.Transform.Simple
import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Zigzag concavity along simple martingale transforms

A zigzag-concave function evaluated on a simple martingale and its predictable
unimodular transform has decreasing integrals on every finite-measure past event.
The martingale may be defined on an infinite measure space and need only be a
martingale on a cover. More generally, only zero integrals of the adjacent
increments on finite-measure past events are required, and only on the observation
interval. Neither continuity of the observable nor global integrability of the paths
is required for this local inequality.

When the observable is integrable and the conditioning levels are sigma-finite,
it is a supermartingale. A power majorant with nonpositive initial values gives
the corresponding terminal Lᵖ bound on each finite-measure initial event, and
exhaustion gives the same bound on the whole space with respect to μ, assuming
sigma-finiteness of μ trimmed to the earlier observation level.
The initial pair can be arbitrary. The unimodularity and transform increment
conditions apply only between the observation times, and in the finite-event
estimates they need hold only on that event. The bundled simple transform and its
identification with `TauCeti.scalarTransform` are available from the imported
`TauCeti.Probability.Martingale.Transform.Simple` module.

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

private def increment (f : (n : ℕ) → @SimpleFunc Ω (F n) E) (n : ℕ) : SimpleFunc Ω E :=
  (f (n + 1)).toLargerSpace (F.le (n + 1)) - (f n).toLargerSpace (F.le n)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem coe_increment (n : ℕ) :
    ⇑(increment f n) = fun ω ↦ f (n + 1) ω - f n ω := by
  simp only [increment, FunLike.coe_sub, SimpleFunc.coe_toLargerSpace_eq, Pi.sub_def]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem observable_succ_eq (n : ℕ)
    (hstep : ∀ᵐ ω ∂μ,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω)) :
    (fun ω ↦ U (f n ω + increment f n ω) (g n ω + c n ω • increment f n ω)) =ᵐ[μ]
      fun ω ↦ U (f (n + 1) ω) (g (n + 1) ω) := by
  filter_upwards [hstep] with ω hω
  simp only [coe_increment, add_sub_cancel, ← hω]

private theorem setIntegral_succ_le (hU : ZigzagConcave 𝕂 U) (n : ℕ)
    (hf : ∀ A, MeasurableSet[F n] A → μ A < ∞ →
      ∫ ω in A, (f (n + 1) ω - f n ω) ∂μ = 0)
    {s : Set Ω} (hs : MeasurableSet[F n] s) (hμs : μ s < ∞)
    (hc : ∀ᵐ ω ∂μ.restrict s, ‖c n ω‖ = 1)
    (hstep : ∀ᵐ ω ∂μ.restrict s,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω)) :
    ∫ ω in s, U (f (n + 1) ω) (g (n + 1) ω) ∂μ ≤
      ∫ ω in s, U (f n ω) (g n ω) ∂μ := by
  have hd (A : Set Ω) (hA : MeasurableSet[F n] A) (_ : μ.restrict s A < ∞) :
      ∫ ω in A, increment f n ω ∂μ.restrict s = 0 := by
    rw [Measure.restrict_restrict (F.le n _ hA), coe_increment]
    exact hf _ (hA.inter hs) ((measure_mono inter_subset_right).trans_lt hμs)
  have h := hU.setIntegral_simpleFunc_le (μ := μ.restrict s) (F.le n)
    (f n) (g n) (c n) (increment f n) hd hc MeasurableSet.univ
    (by simpa only [Measure.restrict_apply_univ] using hμs)
  simpa only [setIntegral_univ, integral_congr_ae (observable_succ_eq n hstep)] using h

/-- Iterated conditional Jensen for a simple martingale and a predictable phase transform,
on any finite-measure event measurable at the earlier time. Centering of the increments
is required only between the observation times; unimodularity and the transform identity
need hold only on that event. No sigma-finiteness or global integrability is needed. -/
theorem setIntegral_simple_martingale_transform_le (hU : ZigzagConcave 𝕂 U)
    {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ n, a ≤ n → n < b → ∀ A, MeasurableSet[F n] A → μ A < ∞ →
      ∫ ω in A, (f (n + 1) ω - f n ω) ∂μ = 0)
    {s : Set Ω} (hs : MeasurableSet[F a] s) (hμs : μ s < ∞)
    (hc : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ.restrict s, ‖c n ω‖ = 1)
    (hstep : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ.restrict s,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω)) :
    ∫ ω in s, U (f b ω) (g b ω) ∂μ ≤ ∫ ω in s, U (f a ω) (g a ω) ∂μ := by
  have hle (j : ℕ) (hj : a ≤ j) (hjb : j ≤ b) :
      ∫ ω in s, U (f j ω) (g j ω) ∂μ ≤ ∫ ω in s, U (f a ω) (g a ω) ∂μ := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j haj ih =>
      exact (setIntegral_succ_le hU j (hf j haj (by omega)) (F.mono haj s hs) hμs
        (hc j haj (by omega)) (hstep j haj (by omega))).trans (ih (by omega))
  exact hle b hab le_rfl

/-- A zigzag-concave observable of a simple martingale and its predictable phase transform
is a supermartingale, provided its values are integrable. The underlying measure may be
infinite; sigma-finiteness is required only on the conditioning levels. -/
theorem supermartingale_simple_martingale_transform [SigmaFiniteFiltration μ F]
    (hU : ZigzagConcave 𝕂 U)
    (hf : ∀ n A, MeasurableSet[F n] A → μ A < ∞ →
      ∫ ω in A, (f (n + 1) ω - f n ω) ∂μ = 0)
    (hc : ∀ n, ∀ᵐ ω ∂μ, ‖c n ω‖ = 1)
    (hstep : ∀ n, ∀ᵐ ω ∂μ,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω))
    (hint : ∀ n, Integrable (fun ω ↦ U (f n ω) (g n ω)) μ) :
    Supermartingale (fun n ω ↦ U (f n ω) (g n ω)) F μ := by
  let obs (n : ℕ) := @SimpleFunc.map Ω (E × E) ℝ (F n)
    (fun z ↦ U z.1 z.2) (@SimpleFunc.pair Ω E E (F n) (f n) (g n))
  have hadp : StronglyAdapted F (fun n ω ↦ U (f n ω) (g n ω)) := by
    intro n
    simpa only [obs, SimpleFunc.coe_map, Function.comp_def, SimpleFunc.pair_apply] using
      (obs n).stronglyMeasurable
  apply supermartingale_nat_of_condExp_succ_le hadp hint
  intro n
  have heq := observable_succ_eq (U := U) n (hstep n)
  have hd : ∀ A, MeasurableSet[F n] A → μ A < ∞ →
      ∫ ω in A, increment f n ω ∂μ = 0 := by
    simpa only [coe_increment] using hf n
  have h := hU.condExp_simpleFunc_le (F.le n) (f n) (g n) (c n)
    (increment f n) hd (hc n) ((hint (n + 1)).congr heq.symm)
  exact (condExp_congr_ae heq).symm.le.trans h

/-- A zigzag-concave power majorant gives a terminal Lᵖ bound for a simple predictable
phase transform on every finite-measure initial event. The initial observable must
have nonpositive integral on that event. The exponent is any finite extended exponent,
including zero, and the comparison constant is unchanged. -/
theorem eLpNorm_simple_martingale_transform_restrict_le (hU : ZigzagConcave 𝕂 U)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (C : ℝ≥0)
    (hmajorant : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y)
    {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ n, a ≤ n → n < b → ∀ A, MeasurableSet[F n] A → μ A < ∞ →
      ∫ ω in A, (f (n + 1) ω - f n ω) ∂μ = 0)
    {s : Set Ω} (hs : MeasurableSet[F a] s) (hμs : μ s < ∞)
    (hc : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ.restrict s, ‖c n ω‖ = 1)
    (hstep : ∀ n, a ≤ n → n < b → ∀ᵐ ω ∂μ.restrict s,
      g (n + 1) ω = g n ω + c n ω • (f (n + 1) ω - f n ω))
    (hinit : (∫ ω in s, U (f a ω) (g a ω) ∂μ) ≤ 0) :
    eLpNorm (g b) p (μ.restrict s) ≤ C * eLpNorm (f b) p (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
  let X := (f b).toLargerSpace (F.le b)
  let Y := (g b).toLargerSpace (F.le b)
  have hobs : Integrable (fun ω ↦ U (f b ω) (g b ω)) (μ.restrict s) := by
    simpa only [X, Y, SimpleFunc.coe_map, Function.comp_def, SimpleFunc.pair_apply,
      SimpleFunc.coe_toLargerSpace_eq] using
      ((X.pair Y).map (fun z ↦ U z.1 z.2)).integrable_of_isFiniteMeasure
        (μ := μ.restrict s)
  have hX : MemLp (f b) p (μ.restrict s) := by
    simpa only [X, SimpleFunc.coe_toLargerSpace_eq] using
      X.memLp_of_isFiniteMeasure p (μ.restrict s)
  exact hX.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos
    ((g b).stronglyMeasurable.mono (F.le b)).aestronglyMeasurable hp hobs
    (.of_forall fun ω ↦ hmajorant _ _)
    ((hU.setIntegral_simple_martingale_transform_le hab hf hs hμs hc hstep).trans hinit)

/-- A zigzag-concave power majorant bounds a simple predictable phase transform on the
whole space with respect to μ, assuming sigma-finiteness of μ trimmed to the earlier
observation level, with the same constant as its power obstacle. No global
integrability or Lᵖ membership of either path is assumed. The initial observable
`U (f a) (g a)` need only be a.e. nonpositive. For paths starting at zero,
`U 0 0 ≤ 0` suffices. -/
theorem eLpNorm_simple_martingale_transform_le (hU : ZigzagConcave 𝕂 U)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (C : ℝ≥0)
    (hmajorant : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y)
    {a b : ℕ} (hab : a ≤ b) [SigmaFinite (μ.trim (F.le a))]
    (hf : ∀ n, a ≤ n → n < b → ∀ A, MeasurableSet[F n] A → μ A < ∞ →
      ∫ ω in A, (f (n + 1) ω - f n ω) ∂μ = 0)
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
    exact (hU.eLpNorm_simple_martingale_transform_restrict_le hp C hmajorant hab hf
      (hS k) (measure_spanningSets_trim_lt_top (F.le a) μ k)
      (fun n hn hnb ↦ ae_restrict_of_ae (hc n hn hnb))
      (fun n hn hnb ↦ ae_restrict_of_ae (hstep n hn hnb))
      (integral_nonpos_of_ae (ae_restrict_of_ae hinit))).trans
      (mul_le_mul' le_rfl (eLpNorm_mono_measure (f b) Measure.restrict_le_self))
  · exact .of_forall fun ω _ ↦ eventually_mem_spanningSets (μ.trim (F.le a)) ω

end TauCeti.ZigzagConcave
