/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
import TauCeti.Probability.LevyProcesses.LogLaplace
import TauCeti.Probability.LevyProcesses.Martingale
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# The Laplace exponent of a spectrally positive Lévy process

Let `X` be a spectrally positive Lévy process. Then `e^{-s X_t}` is integrable for all `s, t ≥ 0`.
The **Laplace exponent** of `X` is the function `ψ(s) = log E e^{-s X_1}`, `s ≥ 0`
(`TauCeti.logLaplace` of the law of `X 1`). If the law of `X 1` has the triplet `T`, then
`log E e^{-s X_t} = t ψ_T(s)` for all `s, t ≥ 0`, so that `ψ = ψ_T` on `[0, ∞)`, where `ψ_T` is
`TauCeti.tripletLogLaplace T`.

The exponent `ψ` is convex on `[0, ∞)`. Since the paths of `X` are not almost surely nondecreasing,
`X 1` is negative with positive probability, and therefore `ψ(s) → ∞` as `s → ∞`. Hence `ψ` has the
right inverse `Φ(q) = sup {s ≥ 0 | ψ(s) = q}`, `q ≥ 0` (`TauCeti.logLaplaceRightInv`). The functions
`ψ` and `Φ` are those through which the fluctuation theory of `X` is expressed.

## Main results

* `TauCeti.IsSpectrallyPositive.integrable_exp_neg_mul`: `e^{-s X_t}` is integrable for `s ≥ 0`.
* `TauCeti.IsSpectrallyPositive.logLaplace_map_eq`: `log E e^{-s X_t} = t ψ_T(s)` for `s ≥ 0`.
* `TauCeti.IsSpectrallyPositive.convexOn_logLaplace`: `ψ` is convex on `[0, ∞)` and tends to `∞`.
* `TauCeti.IsSpectrallyPositive.logLaplaceRightInv_spec`: for `q ≥ 0`, `ψ(Φ(q)) = q`; `Φ` is
  strictly increasing and continuous on `[0, ∞)`; `Φ(ψ(s)) = s` for `s ≥ Φ(0)`; and `Φ(0) > 0` if
  and only if `ψ` takes a negative value on `(0, ∞)`.
* `TauCeti.IsSpectrallyPositive.logLaplaceRightInv_pos`: `Φ` is positive on `(0, ∞)`.
* `TauCeti.IsSpectrallyPositive.martingale_exp_neg_logLaplaceRightInv_mul_sub_mul`: for `q ≥ 0`,
  `exp (-Φ(q) X_t - t q)` is a martingale for any filtration to which `X` is adapted and whose
  past at `s` is independent of every increment `X t - X s`, `s ≤ t`.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §8.1 and Theorem 3.12 (for the dual process `-X`).
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, §VII.1 (for the dual process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace TauCeti.IsSpectrallyPositive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : LevyTriplet}

/-- If `X` is a spectrally positive Lévy process, then `e^{-s X_t}` is integrable for all
`s, t ≥ 0`. -/
theorem integrable_exp_neg_mul (hX : IsSpectrallyPositive X P) (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * X t ω)) P := by
  obtain ⟨T, hT⟩ := hX.isLevyProcess.exists_hasLevyTriplet
  exact hX.isLevyProcess.integrable_exp_neg_mul hT (hX.ae_nonneg_levyMeasure hT) t hs

/-- If `X` is a spectrally positive Lévy process, then the law of `X t` integrates `e^{-s x}` for
every `s ≥ 0`. This is the hypothesis of the general results on `TauCeti.logLaplace` and
`TauCeti.logLaplaceRightInv`. -/
theorem integrable_exp_neg_mul_map (hX : IsSpectrallyPositive X P) (t : ℝ≥0) {s : ℝ}
    (hs : 0 ≤ s) : Integrable (fun x ↦ Real.exp (-s * x)) (P.map (X t)) :=
  (integrable_map_measure (by fun_prop) (hX.isLevyProcess.aemeasurable t)).2
    (hX.integrable_exp_neg_mul t hs)

/-- **The Laplace exponent of a spectrally positive Lévy process.** Let `T` be the triplet of the
law of `X 1`. For all `s, t ≥ 0`, `e^{-s X_t}` is integrable and `log E e^{-s X_t} = t ψ_T(s)`. -/
theorem logLaplace_map_eq (hX : IsSpectrallyPositive X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * X t ω)) P ∧
      logLaplace (P.map (X t)) s = t * tripletLogLaplace T s :=
  ⟨hX.integrable_exp_neg_mul t hs,
    hX.isLevyProcess.logLaplace_map hT (hX.ae_nonneg_levyMeasure hT) t hs⟩

/-- **Shape of the Laplace exponent.** The Laplace exponent `ψ(s) = log E e^{-s X_1}` of a
spectrally positive Lévy process is convex on `[0, ∞)` and tends to `∞` as `s → ∞`. -/
theorem convexOn_logLaplace (hX : IsSpectrallyPositive X P) :
    ConvexOn ℝ (Ici 0) (logLaplace (P.map (X 1))) ∧
      Tendsto (logLaplace (P.map (X 1))) atTop atTop :=
  have hint := fun s hs ↦ hX.integrable_exp_neg_mul_map 1 (s := s) hs
  ⟨TauCeti.convexOn_logLaplace hint,
    tendsto_logLaplace_atTop hint (hX.map_eval_Iio_zero_ne_zero one_ne_zero)⟩

/-- **The right inverse of the Laplace exponent.** Let `ψ(s) = log E e^{-s X_1}` be the Laplace
exponent of a spectrally positive Lévy process and `Φ(q) = sup {s ≥ 0 | ψ(s) = q}`. Then
`ψ(Φ(q)) = q` for `q ≥ 0`, `Φ` is strictly increasing and continuous on `[0, ∞)`, `Φ(ψ(s)) = s` for
`s ≥ Φ(0)`, and `Φ(0) > 0` if and only if `ψ(s) < 0` for some `s > 0`. -/
theorem logLaplaceRightInv_spec (hX : IsSpectrallyPositive X P) :
    (∀ q, 0 ≤ q → logLaplace (P.map (X 1)) (logLaplaceRightInv (P.map (X 1)) q) = q) ∧
    StrictMonoOn (logLaplaceRightInv (P.map (X 1))) (Ici 0) ∧
    ContinuousOn (logLaplaceRightInv (P.map (X 1))) (Ici 0) ∧
    (∀ s, logLaplaceRightInv (P.map (X 1)) 0 ≤ s →
      logLaplaceRightInv (P.map (X 1)) (logLaplace (P.map (X 1)) s) = s) ∧
    (0 < logLaplaceRightInv (P.map (X 1)) 0 ↔ ∃ s, 0 < s ∧ logLaplace (P.map (X 1)) s < 0) := by
  have := hX.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 1)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.isLevyProcess.aemeasurable 1)).2 ‹_›
  have hint := fun s hs ↦ hX.integrable_exp_neg_mul_map 1 (s := s) hs
  have hneg := hX.map_eval_Iio_zero_ne_zero one_ne_zero
  exact ⟨fun _ ↦ logLaplace_logLaplaceRightInv hint hneg,
    strictMonoOn_logLaplaceRightInv hint hneg, continuousOn_logLaplaceRightInv hint hneg,
    fun _ ↦ logLaplaceRightInv_logLaplace hint hneg, logLaplaceRightInv_zero_pos_iff hint hneg⟩

/-- The right inverse `Φ` of the Laplace exponent of a spectrally positive Lévy process is positive
on `(0, ∞)`. -/
theorem logLaplaceRightInv_pos (hX : IsSpectrallyPositive X P) {q : ℝ} (hq : 0 < q) :
    0 < logLaplaceRightInv (P.map (X 1)) q :=
  (logLaplaceRightInv_nonneg _ 0).trans_lt (hX.logLaplaceRightInv_spec.2.1 self_mem_Ici hq.le hq)

/-- For a spectrally positive Lévy process `X` and `q ≥ 0`, `exp (-Φ(q) X_t - t q)` is a
martingale in any filtration `ℱ` such that `X` is adapted and `X t - X s` is independent of `ℱ s`
for `s ≤ t`. Here `Φ` is the right inverse of the Laplace exponent of `X`. The case `q = 0`
uses the largest nonnegative zero of the exponent. -/
theorem martingale_exp_neg_logLaplaceRightInv_mul_sub_mul (hX : IsSpectrallyPositive X P)
    {ℱ : Filtration ℝ≥0 mΩ} (hℱ : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    {q : ℝ} (hq : 0 ≤ q) :
    Martingale (fun t ω ↦ Real.exp (-logLaplaceRightInv (P.map (X 1)) q * X t ω - t * q)) ℱ P := by
  let s := logLaplaceRightInv (P.map (X 1)) q
  have hs : 0 ≤ s := logLaplaceRightInv_nonneg (P.map (X 1)) q
  obtain ⟨T, hT⟩ := hX.isLevyProcess.exists_hasLevyTriplet
  have hψ : tripletLogLaplace T s = q := by
    have h := (hX.logLaplace_map_eq hT 1 hs).2
    simpa only [NNReal.coe_one, one_mul] using h.symm.trans (hX.logLaplaceRightInv_spec.1 q hq)
  have hmart := hX.isLevyProcess.martingale_exp_neg_mul_sub_mul_tripletLogLaplace
    hℱ.stronglyAdapted hindep hT (hX.ae_nonneg_levyMeasure hT) hs
  simpa only [hψ, s] using hmart

end TauCeti.IsSpectrallyPositive
