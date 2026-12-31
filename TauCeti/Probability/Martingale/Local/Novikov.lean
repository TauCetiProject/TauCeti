/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.CountableStopping.Submartingale
import TauCeti.Probability.Martingale.Local.Exponential
import TauCeti.Probability.Martingale.Local.Nonnegative
import TauCeti.Probability.Martingale.Local.UniformIntegrable
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The criteria of Kazamaki and Novikov

Let `M` be a continuous local martingale and `A` a continuous nondecreasing adapted process such
that `M ^ 2 - A` is a local martingale, for example the quadratic variation of `M`. The exponential
`Z = exp (M - A / 2)` is a nonnegative local martingale, hence a supermartingale, but it can lose
mass. Two conditions on a finite horizon `[0, T]` exclude this:

* **Kazamaki's criterion**: the expectations of `exp (M_τ / 2)`, for stopping times `τ ≤ T`, are
  bounded;
* **Novikov's criterion**: `exp (A_T / 2)` is integrable.

Under either of them, `Z` is a martingale up to time `T`. Novikov's condition implies that of
Kazamaki.

The filtration need not be complete or right-continuous, and paths are only almost surely
continuous. Kazamaki's condition is only required for stopping times with countable range. The
processes `M` and `A` need not start at zero; instead, `exp (M_0 - A_0 / 2)` is assumed to be
integrable. The conclusion is stated for the process `Z` stopped at `T`.

## Main results

* `MeasureTheory.StronglyAdapted.supermartingale_exp`: without further conditions, `Z` is a
  supermartingale.
* `MeasureTheory.StronglyAdapted.martingale_stoppedProcess_exp_of_lintegral_exp_stoppedValue_le`:
  Kazamaki's criterion.
* `MeasureTheory.Martingale.martingale_stoppedProcess_exp_of_integrable_exp_half`: Kazamaki's
  criterion for a martingale `M`, where it is enough that `exp (M_T / 2)` is integrable.
* `MeasureTheory.StronglyAdapted.martingale_stoppedProcess_exp_of_integrable_exp`: Novikov's
  criterion.
* `MeasureTheory.StronglyAdapted.martingale_exp_of_forall_integrable_exp`: if Novikov's condition
  holds for every `T`, then `Z` is a martingale.

## Implementation notes

For `0 < α < 1` the exponential `Zᵅ = exp (α M - α ^ 2 A / 2)` is also a local martingale, and by
convexity of the exponential function a power of it with exponent larger than one is bounded by
`Z + exp (M / 2)`. So `Zᵅ` is uniformly integrable along stopping times, and it is a martingale up
to `T`. The limit `α → 1` is taken by dominated convergence, with the bound `Z + exp (M / 2) + 1`.

## References

* N. Kazamaki, *On a problem of Girsanov*, Tôhoku Math. J. 29 (1977), 597–600.
* A. A. Novikov, *On an identity for stochastic integrals*, Theory Probab. Appl. 17 (1972),
  717–720.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.D.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter VIII, §1.
-/

public section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.StronglyAdapted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- For `0 < α < 1`, the exponent `α m - α ^ 2 a / 2` is a multiple, with factor
`α (2 - α) ∈ (0, 1)`, of a number which is at most `m - a / 2` or at most `m / 2`. -/
private theorem inv_mul_exponent_le_max {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m a : ℝ) :
    (α * (2 - α))⁻¹ * (α * m - α ^ 2 / 2 * a) ≤ max (m - a / 2) (m / 2) := by
  have h2 : 0 < 2 - α := by linarith
  have h : (α * (2 - α))⁻¹ * (α * m - α ^ 2 / 2 * a) =
      α / (2 - α) * (m - a / 2) + (1 - α / (2 - α)) * (m / 2) := by
    field_simp
    ring
  have h3 : α / (2 - α) ≤ 1 := (div_le_one h2).2 (by linarith)
  rw [h]
  calc
    _ ≤ α / (2 - α) * max (m - a / 2) (m / 2) +
        (1 - α / (2 - α)) * max (m - a / 2) (m / 2) := by
      have := sub_nonneg.2 h3
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

/-- For `0 < α < 1`, a power of `exp (α m - α ^ 2 a / 2)` with exponent larger than one is at most
`exp (m - a / 2) + exp (m / 2)`. -/
private theorem exp_rpow_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m a : ℝ) :
    Real.exp (α * m - α ^ 2 / 2 * a) ^ (α * (2 - α))⁻¹ ≤
      Real.exp (m - a / 2) + Real.exp (m / 2) := by
  rw [← Real.exp_mul, mul_comm]
  refine (Real.exp_le_exp.2 (inv_mul_exponent_le_max h0 h1 m a)).trans ?_
  rw [Real.exp_monotone.map_max]
  exact max_le_add_of_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- The factor `α (2 - α)` is less than one for `α < 1`. -/
private theorem mul_two_sub_lt_one {α : ℝ} (h1 : α < 1) : α * (2 - α) < 1 := by
  nlinarith [sq_pos_of_pos (sub_pos.2 h1)]

/-- For `0 < α < 1`, a bound of `exp (α m - α ^ 2 a / 2)` which does not depend on `α`. -/
private theorem exp_le_add_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m a : ℝ) :
    Real.exp (α * m - α ^ 2 / 2 * a) ≤ Real.exp (m - a / 2) + Real.exp (m / 2) + 1 := by
  rcases le_total (Real.exp (α * m - α ^ 2 / 2 * a)) 1 with h | h
  · linarith [Real.exp_pos (m - a / 2), Real.exp_pos (m / 2)]
  · have hc : 0 < α * (2 - α) := mul_pos h0 (by linarith)
    exact ((Real.self_le_rpow_of_one_le h ((one_le_inv₀ hc).2 (mul_two_sub_lt_one h1).le)).trans
      (exp_rpow_le h0 h1 m a)).trans (le_add_of_nonneg_right zero_le_one)

/-- The processes `exp (α M - α ^ 2 A / 2)` are adapted. -/
private theorem stronglyAdapted_exp (hM : StronglyAdapted 𝓕 M) (hA : StronglyAdapted 𝓕 A) (α : ℝ) :
    StronglyAdapted 𝓕 fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω) := fun t ↦
  Real.continuous_exp.comp_stronglyMeasurable
    (((hM t).const_mul α).sub ((hA t).const_mul (α ^ 2 / 2)))

variable [IsFiniteMeasure P]

/-- The expectation of a nonnegative supermartingale at a countable-range stopping time bounded by
`T` is at most its initial expectation. -/
private theorem lintegral_stoppedValue_le {Z : ℝ≥0 → Ω → ℝ} (hZ : Supermartingale Z 𝓕 P)
    (hpos : ∀ t ω, 0 ≤ Z t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hc : (range τ).Countable) (hb : ∀ ω, τ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (stoppedValue Z τ ω) ∂P ≤ ENNReal.ofReal (∫ ω, Z 0 ω ∂P) := by
  have hstop := hZ.stoppedProcess_of_countable_range hτ hc
  have hT : MeasureTheory.stoppedProcess Z τ T = stoppedValue Z τ := by
    ext ω
    rw [stoppedProcess_eq_of_ge (hb ω)]
    rfl
  have hint := hstop.integrable T
  have hle := hstop.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
  rw [hT] at hint hle
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ hpos _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [stoppedProcess_eq_of_le] using hle

/-- The local martingales `exp (α M - α ^ 2 A / 2)`. -/
private theorem locally_martingale_exp (hM : StronglyAdapted 𝓕 M) (hA : StronglyAdapted 𝓕 A)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hAm : ∀ᵐ ω ∂P, Monotone (A · ω)) (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P) (α : ℝ) :
    Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω)) P := by
  have h := (hM.tfae_locally_martingale_exp hA hMc hAc hAm).out 1 3
  exact h.1 ⟨hMl, hNl⟩ α

/-- Let `M` be a continuous local martingale and `A` a continuous nondecreasing adapted process such
that `M ^ 2 - A` is a local martingale. If the initial value `exp (M_0 - A_0 / 2)` is integrable,
then `exp (M - A / 2)` is a supermartingale. -/
theorem supermartingale_exp (hM : StronglyAdapted 𝓕 M) (hA : StronglyAdapted 𝓕 A)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hAm : ∀ᵐ ω ∂P, Monotone (A · ω)) (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (h0 : Integrable (fun ω ↦ Real.exp (M 0 ω - A 0 ω / 2)) P) :
    Supermartingale (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) 𝓕 P := by
  refine supermartingale_of_locally_martingale_of_nonneg
    (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
      ((hM t).sub ((hA t).div stronglyMeasurable_const))) ?_
    (.of_forall fun ω t ↦ (Real.exp_pos _).le) h0
  convert hM.locally_martingale_exp hA hMc hAc hAm hMl hNl 1 using 4
  ring

/-- For `0 < α < 1`, the values of `exp (α M - α ^ 2 A / 2)` at the countable-range stopping times
bounded by `T` are uniformly integrable under Kazamaki's condition. -/
private theorem uniformIntegrable_stoppedValue_exp (hM : StronglyAdapted 𝓕 M)
    (hA : StronglyAdapted 𝓕 A)
    (hZ : Supermartingale (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) 𝓕 P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hK : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → (range τ).Countable → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (stoppedValue M τ ω / 2)) ∂P ≤ C)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    UniformIntegrable (fun τ : {τ : TauCeti.BoundedStoppingTime 𝓕 T // (range τ.val).Countable} ↦
      stoppedValue (fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω)) τ.val.val) 1 P := by
  have hc : 0 < α * (2 - α) := mul_pos h0 (by linarith)
  set q : ℝ := (α * (2 - α))⁻¹
  have hq : 1 < q := (one_lt_inv₀ hc).2 (mul_two_sub_lt_one h1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  let D : ℝ≥0∞ := ENNReal.ofReal (∫ ω, Real.exp (M 0 ω - A 0 ω / 2) ∂P) + C
  have hD : D ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hC⟩
  refine uniformIntegrable_of_eLpNorm_le (q := ENNReal.ofReal q) (C := D ^ (1 / q))
    (by simpa using hq) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hD) ?_
  rintro ⟨⟨τ, hτ, hb⟩, hcount⟩
  have hZm := (hZ.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hτ
    hcount).mono (hτ.measurableSpace_le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    (((hM.stronglyAdapted_exp hA α).stronglyMeasurable_stoppedValue_of_countable_range hτ
      hcount).mono hτ.measurableSpace_le).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  gcongr
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (stoppedValue (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) τ ω) +
        ENNReal.ofReal (Real.exp (stoppedValue M τ ω / 2))) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      rw [stoppedValue, stoppedValue, stoppedValue, Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (exp_rpow_le h0 h1 _ _)
    _ ≤ D := by
      rw [lintegral_add_left hZm.measurable.ennreal_ofReal]
      exact add_le_add (lintegral_stoppedValue_le hZ (fun _ _ ↦ (Real.exp_pos _).le) hτ hcount hb)
        (hK τ hτ hcount hb)

/-- Under Kazamaki's condition, `exp (α M - α ^ 2 A / 2)` stopped at `T` is a martingale for
`0 < α < 1`. -/
private theorem martingale_stoppedProcess_exp_of_lt_one (hM : StronglyAdapted 𝓕 M)
    (hA : StronglyAdapted 𝓕 A) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hAm : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (h0 : Integrable (fun ω ↦ Real.exp (M 0 ω - A 0 ω / 2)) P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hK : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → (range τ).Countable → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (stoppedValue M τ ω / 2)) ∂P ≤ C)
    {α : ℝ} (h0α : 0 < α) (h1α : α < 1) :
    Martingale (MeasureTheory.stoppedProcess
      (fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω)) fun _ ↦ T) 𝓕 P :=
  (hM.stronglyAdapted_exp hA α).martingale_stoppedProcess_of_uniformIntegrable_stoppedValue
    (by filter_upwards [hMc, hAc] with ω h h'; fun_prop)
    (.of_forall fun _ _ _ hst ↦ (not_covBy_of_denselyOrdered hst).elim)
    (hM.locally_martingale_exp hA hMc hAc hAm hMl hNl α) le_rfl ENNReal.one_ne_top
    (hM.uniformIntegrable_stoppedValue_exp hA (hM.supermartingale_exp hA hMc hAc hAm hMl hNl h0)
      hC hK h0α h1α)

/-- **Kazamaki's criterion.** Let `M` be a continuous local martingale and `A` a continuous
nondecreasing adapted process such that `M ^ 2 - A` is a local martingale. If the expectations of
`exp (M_τ / 2)`, for the countable-range stopping times `τ ≤ T`, are bounded, then
`exp (M - A / 2)` stopped at `T` is a martingale. The initial value `exp (M_0 - A_0 / 2)` is assumed
to be integrable, which holds if `M` and `A` start at zero. -/
theorem martingale_stoppedProcess_exp_of_lintegral_exp_stoppedValue_le (hM : StronglyAdapted 𝓕 M)
    (hA : StronglyAdapted 𝓕 A) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hAm : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (h0 : Integrable (fun ω ↦ Real.exp (M 0 ω - A 0 ω / 2)) P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hK : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → (range τ).Countable → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (stoppedValue M τ ω / 2)) ∂P ≤ C) :
    Martingale (MeasureTheory.stoppedProcess (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) fun _ ↦ T)
      𝓕 P := by
  have hZ := hM.supermartingale_exp hA hMc hAc hAm hMl hNl h0
  have hTc : (range fun _ : Ω ↦ (T : WithTop ℝ≥0)).Countable :=
    (countable_singleton _).mono range_const_subset
  obtain ⟨α, -, hα, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hmart (n : ℕ) := hM.martingale_stoppedProcess_exp_of_lt_one hA hMc hAc hAm hMl hNl h0 hC hK
    (hα n).1 (hα n).2
  have hval (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
      MeasureTheory.stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0)) t ω = Y (min t T) ω := by
    rw [stoppedProcess_apply, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
  refine martingale_of_tendsto_eLpNorm_one hmart
    (hZ.stronglyAdapted.stoppedProcess_of_countable_range (isStoppingTime_const 𝓕 T) hTc)
    fun t ↦ ?_
  have hhalf : Integrable (fun ω ↦ Real.exp (M (min t T) ω / 2)) P := by
    refine ⟨((Real.continuous_exp.comp_stronglyMeasurable
      ((hM _).div stronglyMeasurable_const)).mono (𝓕.le _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (Real.exp_pos _).le)]
    exact (hK (fun _ ↦ (min t T : ℝ≥0)) (isStoppingTime_const 𝓕 _)
      ((countable_singleton _).mono range_const_subset)
      fun _ ↦ WithTop.coe_le_coe.2 (min_le_right _ _)).trans_lt hC.lt_top
  have hint : Integrable (fun ω ↦ Real.exp (M (min t T) ω - A (min t T) ω / 2) +
      Real.exp (M (min t T) ω / 2) + 1) P :=
    ((hZ.integrable (min t T)).add hhalf).add (integrable_const 1)
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.one_ne_top
    (.of_forall fun n ↦ ((hmart n).integrable t).aestronglyMeasurable)
    (memLp_one_iff_integrable.2 hint).eNorm
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
  · refine eNorm_le_iff_norm_le.2 ?_
    rw [hval, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
    exact exp_le_add_one (hα n).1 (hα n).2 _ _
  · have h : Tendsto (fun β : ℝ ↦ Real.exp (β * M (min t T) ω - β ^ 2 / 2 * A (min t T) ω)) (𝓝 1)
        (𝓝 (Real.exp (M (min t T) ω - A (min t T) ω / 2))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring_nf)
    simpa only [hval, Function.comp_def] using h.comp hlim

/-- **Kazamaki's criterion for a martingale.** Let `M` be a continuous martingale and `A` a
continuous nondecreasing adapted process such that `M ^ 2 - A` is a local martingale. If
`exp (M_T / 2)` is integrable, then `exp (M - A / 2)` stopped at `T` is a martingale. The initial
value `exp (M_0 - A_0 / 2)` is assumed to be integrable, which holds if `M` and `A` start at
zero. -/
theorem _root_.MeasureTheory.Martingale.martingale_stoppedProcess_exp_of_integrable_exp_half
    (hM : Martingale M 𝓕 P) (hA : StronglyAdapted 𝓕 A) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hAm : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (h0 : Integrable (fun ω ↦ Real.exp (M 0 ω - A 0 ω / 2)) P)
    (hK : Integrable (fun ω ↦ Real.exp (M T ω / 2)) P) :
    Martingale (MeasureTheory.stoppedProcess (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) fun _ ↦ T)
      𝓕 P := by
  have hcvx : ConvexOn ℝ univ fun x : ℝ ↦ Real.exp (x / 2) := by
    simpa [Function.comp_def, div_eq_inv_mul] using
      convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (2⁻¹ : ℝ))
  refine hM.stronglyAdapted.martingale_stoppedProcess_exp_of_lintegral_exp_stoppedValue_le hA hMc
    hAc hAm (Locally.of_prop hM) hNl h0 ENNReal.ofReal_ne_top
    (C := ENNReal.ofReal (∫ ω, Real.exp (M T ω / 2) ∂P)) fun τ hτ hc hb ↦ ?_
  have hle := hτ.measurableSpace_le
  -- the conditional Jensen inequality for `M_τ = E[M_T | 𝓕_τ]`
  have hJ : ∀ᵐ ω ∂P, Real.exp (stoppedValue M τ ω / 2) ≤
      P[fun ω ↦ Real.exp (M T ω / 2) | hτ.measurableSpace] ω := by
    filter_upwards [hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hb hc,
      hcvx.map_condExp_le_univ hle (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (x / 2)).lowerSemicontinuous (hM.integrable T) hK] with ω h1 h2
    rw [h1]
    exact h2
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (P[fun ω ↦ Real.exp (M T ω / 2) | hτ.measurableSpace] ω) ∂P :=
      lintegral_mono_ae (hJ.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
        (hJ.mono fun ω h ↦ (Real.exp_pos _).le.trans h), integral_condExp hle]

/-- **Novikov's criterion.** Let `M` be a continuous local martingale and `A` a continuous
nondecreasing adapted process such that `M ^ 2 - A` is a local martingale. If `exp (A_T / 2)` is
integrable, then `exp (M - A / 2)` stopped at `T` is a martingale. The initial value
`exp (M_0 - A_0 / 2)` is assumed to be integrable, which holds if `M` and `A` start at zero. -/
theorem martingale_stoppedProcess_exp_of_integrable_exp (hM : StronglyAdapted 𝓕 M)
    (hA : StronglyAdapted 𝓕 A) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hAm : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (h0 : Integrable (fun ω ↦ Real.exp (M 0 ω - A 0 ω / 2)) P)
    (hN : Integrable (fun ω ↦ Real.exp (A T ω / 2)) P) :
    Martingale (MeasureTheory.stoppedProcess (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) fun _ ↦ T)
      𝓕 P := by
  have hZ := hM.supermartingale_exp hA hMc hAc hAm hMl hNl h0
  refine hM.martingale_stoppedProcess_exp_of_lintegral_exp_stoppedValue_le hA hMc hAc hAm hMl hNl
    h0 (C := ENNReal.ofReal (∫ ω, Real.exp (M 0 ω - A 0 ω / 2) ∂P) +
      ∫⁻ ω, ENNReal.ofReal (Real.exp (A T ω / 2)) ∂P)
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ?_⟩) fun τ hτ hc hb ↦ ?_
  · exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (Real.exp_pos _).le)).1 hN.2).ne
  have hZm := (StronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
    hZ.stronglyAdapted hτ hc).mono hτ.measurableSpace_le
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (stoppedValue (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) τ ω) +
        ENNReal.ofReal (Real.exp (A T ω / 2))) ∂P := by
      refine lintegral_mono_ae (hAm.mono fun ω h ↦ ?_)
      have hAT : A (τ ω).untopA ω ≤ A T ω := h (WithTop.untopA_le (hb ω))
      rw [stoppedValue, stoppedValue, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_
        (max_le_add_of_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      rw [← Real.exp_monotone.map_max, Real.exp_le_exp, le_max_iff]
      by_contra! hlt
      linarith [hlt.1, hlt.2]
    _ ≤ _ := by
      rw [lintegral_add_left hZm.measurable.ennreal_ofReal]
      gcongr
      exact lintegral_stoppedValue_le hZ (fun _ _ ↦ (Real.exp_pos _).le) hτ hc hb

/-- **Novikov's criterion on every horizon.** Let `M` be a continuous local martingale and `A` a
continuous nondecreasing adapted process such that `M ^ 2 - A` is a local martingale. If
`exp (A_t / 2)` is integrable for every `t`, then `exp (M - A / 2)` is a martingale. The initial
value `exp (M_0 - A_0 / 2)` is assumed to be integrable, which holds if `M` and `A` start at
zero. -/
theorem martingale_exp_of_forall_integrable_exp (hM : StronglyAdapted 𝓕 M)
    (hA : StronglyAdapted 𝓕 A) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hAm : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (h0 : Integrable (fun ω ↦ Real.exp (M 0 ω - A 0 ω / 2)) P)
    (hN : ∀ t, Integrable (fun ω ↦ Real.exp (A t ω / 2)) P) :
    Martingale (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) 𝓕 P := by
  refine ⟨(hM.supermartingale_exp hA hMc hAc hAm hMl hNl h0).stronglyAdapted, fun {s t} hst ↦ ?_⟩
  have h := (hM.martingale_stoppedProcess_exp_of_integrable_exp hA hMc hAc hAm hMl hNl h0
    (hN t)).condExp_ae_eq hst
  have hs {r : ℝ≥0} (hr : r ≤ t) : MeasureTheory.stoppedProcess
      (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) (fun _ ↦ t) r =
        fun ω ↦ Real.exp (M r ω - A r ω / 2) :=
    funext fun ω ↦ stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 hr)
  rwa [hs le_rfl, hs hst] at h

end MeasureTheory.StronglyAdapted
