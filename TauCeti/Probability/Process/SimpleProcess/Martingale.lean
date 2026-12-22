/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.Probability.Martingale.Basic

/-!
# Martingales and expectations of elementary integrals

The elementary integral of a simple process against a martingale has expectation zero at every
time. Conversely this property characterizes martingales among adapted integrable processes: the
expectation of the elementary integral of the indicator of `(s, t] × A` at time `t` is
`∫_A (X t - X s)`, and these integrals vanish for all `s ≤ t` and all events `A` known at time `s`
exactly when `X` is a martingale. In terms of gambling, a game is fair exactly when no bounded
predictable strategy trading at finitely many deterministic dates has a nonzero expected gain at a
deterministic time.

## Main statements

* `TauCeti.SimpleProcess.integral_integral_eq_zero_of_martingale`: the elementary integral of a
  simple process against a Banach-valued martingale, for any continuous bilinear pairing, has
  expectation zero.
* `MeasureTheory.StronglyAdapted.martingale_iff_integral_integral_indicator_IocProd_eq_zero`: an
  adapted integrable Banach-valued process is a martingale if and only if the elementary integrals
  of the indicators of the rectangles `(s, t] × A` have expectation zero at time `t`.
* `MeasureTheory.StronglyAdapted.martingale_iff_integral_integral_eq_zero`: an adapted integrable
  Banach-valued process is a martingale if and only if the elementary integrals of all real simple
  processes have expectation zero, with the real case
  `MeasureTheory.StronglyAdapted.martingale_iff_integral_integral_real_eq_zero`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §16.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter II.
-/

public section

open MeasureTheory TauCeti
open scoped TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} [SigmaFiniteFiltration P 𝓕]

/-- The elementary integral of a simple process against a martingale has expectation zero. -/
theorem TauCeti.SimpleProcess.integral_integral_eq_zero_of_martingale {B : E →L[ℝ] F →L[ℝ] G}
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} (hX : Martingale X 𝓕 P) (t : ι) :
    ∫ ω, (V ●[B] X) t ω ∂P = 0 := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  simp only [SimpleProcess.integral_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases le_total p.1 t with h | h
    · rw [min_eq_left h]
      exact hX.integral_bilin_sub_eq_zero B (le_min (V.le_of_mem_support_value p hp) h)
        (V.stronglyMeasurable_value p).aestronglyMeasurable
    · simp [min_eq_right h, min_eq_right (h.trans (V.le_of_mem_support_value p hp))]
  · exact fun p _ ↦ B.integrable_of_bilin_of_bdd_left C
      ((V.stronglyMeasurable_value p).mono (𝓕.le _)).aestronglyMeasurable (ae_of_all _ (hC p))
      ((hX.integrable _).sub (hX.integrable _))

namespace MeasureTheory.StronglyAdapted

variable {X : ι → Ω → F}

/-- An adapted integrable process with values in a Banach space is a martingale if and only if, for
all times `s ≤ t` and every event `A` known at time `s`, the elementary integral of the indicator
of `(s, t] × A` has expectation zero at time `t`. -/
theorem martingale_iff_integral_integral_indicator_IocProd_eq_zero (hX : StronglyAdapted 𝓕 X)
    (hint : ∀ t, Integrable (X t) P) :
    Martingale X 𝓕 P ↔ ∀ s t, s ≤ t → ∀ A, ∀ hA : MeasurableSet[𝓕 s] A,
      ∫ ω, ((ElementaryPredictableSet.IocProd s t hA).indicator (1 : ℝ)
        ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω ∂P = 0 := by
  rw [hX.martingale_iff_setIntegral_eq hint]
  refine forall₅_congr fun s t hst A hA ↦ ?_
  rw [ElementaryPredictableSet.integral_integral_indicator _ _ fun u _ ↦ hint u,
    ElementaryPredictableSet.I_IocProd, ite_eq_left hst, Finset.sum_singleton]
  simp only [ElementaryPredictableSet.set_IocProd, hst, true_and, ite_true, min_self, min_eq_left,
    ContinuousLinearMap.lsmul_apply, one_smul]
  rw [integral_sub (hint t).integrableOn (hint s).integrableOn, sub_eq_zero, eq_comm]

/-- **Characterization of martingales by elementary integrals**: an adapted integrable process with
values in a Banach space is a martingale if and only if the elementary integrals of all real simple
processes against it have expectation zero at every time. -/
theorem martingale_iff_integral_integral_eq_zero (hX : StronglyAdapted 𝓕 X)
    (hint : ∀ t, Integrable (X t) P) :
    Martingale X 𝓕 P ↔ ∀ (V : SimpleProcess ℝ 𝓕) (t : ι),
      ∫ ω, (V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω ∂P = 0 :=
  ⟨fun h V ↦ V.integral_integral_eq_zero_of_martingale h, fun h ↦
    (hX.martingale_iff_integral_integral_indicator_IocProd_eq_zero hint).2 fun _ t _ _ _ ↦ h _ t⟩

/-- **Characterization of real martingales by elementary integrals**: an adapted integrable real
process is a martingale if and only if the elementary integrals of all real simple processes
against it have expectation zero at every time. -/
theorem martingale_iff_integral_integral_real_eq_zero {Y : ι → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hint : ∀ t, Integrable (Y t) P) :
    Martingale Y 𝓕 P ↔ ∀ (V : SimpleProcess ℝ 𝓕) (t : ι), ∫ ω, (V ● Y) t ω ∂P = 0 := by
  simpa only [ContinuousLinearMap.lsmul_eq_mul] using
    hY.martingale_iff_integral_integral_eq_zero hint

end MeasureTheory.StronglyAdapted
