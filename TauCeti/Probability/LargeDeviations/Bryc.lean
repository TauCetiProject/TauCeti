/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Probability.LargeDeviations.Weak
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.LargeDeviations.ExponentialChebyshev
import TauCeti.Probability.LargeDeviations.Varadhan

/-!
# Bryc's inverse Varadhan lemma

Varadhan's lemma computes the limits `Λ f = lim ε i * log ∫⁻ exp (f / ε i) dμ i` of the
normalized logarithms of the exponential moments of the bounded continuous functions `f` from a
large deviation principle at an inverse speed tending to `0`. Bryc's lemma is the converse:
if the family `μ i` is exponentially tight on a completely regular space with measurable open
sets, the inverse speed `ε` tends to `0` along a filter `l`, and the limit `Λ f` exists in `ℝ`
for every bounded continuous `f`, with
`Λ 0 ≤ 0`, then the family satisfies the large deviation principle with rate function

  `I x = sup_f (f x - Λ f)`,

the supremum over the bounded continuous `f`. Along a nontrivial filter `l`, this rate function
is good and `Λ f = sup_x (f x - I x)` for every `f`.

The rate function is `TauCeti.Probability.brycRate Λ`, defined as the supremum in `ℝ≥0∞` of the
truncated differences `ENNReal.ofReal (f x - Λ f)`. The total masses enter through the
hypothesis `Λ 0 ≤ 0`: the limit `Λ 0` is the rate of the total masses. For probability measures
the normalized log mass is identically zero, so convergence along a nontrivial filter forces
`Λ 0 = 0`. Under `Λ 0 ≤ 0` the term `f = 0` of the supremum is nonnegative, and
the truncation does not change the supremum (`TauCeti.Probability.coe_brycRate`).

The upper bound on compact sets is the exponential Chebyshev bound for the family of all bounded
continuous functions. The lower bound at a point `x` of an open set `G` uses a continuous function
with values in `[0, 1]` that vanishes at `x` and equals `1` off `G`. Exponential tightness turns
the resulting weak principle into the full one. Along a nontrivial filter the rate function is
also good, and Varadhan's lemma gives the identity for `Λ`.

## Main definitions

* `TauCeti.Probability.brycRate Λ`: the rate function `x ↦ ⨆ f, ENNReal.ofReal (f x - Λ f)`.

## Main results

* `TauCeti.Probability.lowerSemicontinuous_brycRate`: the rate function is lower semicontinuous.
* `TauCeti.Probability.coe_brycRate`: when `Λ 0 ≤ 0`, the rate function is the supremum of
  `f x - Λ f` in `EReal`.
* `TauCeti.Probability.hasWeakLDP_brycRate`: the weak large deviation principle, without
  exponential tightness.
* `TauCeti.Probability.IsExponentiallyTight.hasLDP_brycRate`: **Bryc's lemma**, the large
  deviation principle.
* `TauCeti.Probability.IsExponentiallyTight.isGoodRateFunction_brycRate`: the rate function is
  good along a nontrivial filter.
* `TauCeti.Probability.IsExponentiallyTight.coe_eq_iSup_sub_brycRate`:
  `Λ f = sup_x (f x - I x)` along a nontrivial filter.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 4.4.2.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021), Theorem 24.10.
* P. Dupuis, R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*, Wiley
  (1997), Theorem 1.3.8.
-/

public section

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.Probability

variable {ι X : Type*} [TopologicalSpace X] {Λ : (X →ᵇ ℝ) → ℝ}

/-- **Bryc's rate function** of a functional `Λ` on the bounded continuous functions: the supremum
over the bounded continuous `f` of the truncated differences `ENNReal.ofReal (f x - Λ f)`. When
`Λ 0 ≤ 0` it is the supremum of `f x - Λ f` in `EReal` (`TauCeti.Probability.coe_brycRate`). -/
noncomputable def brycRate (Λ : (X →ᵇ ℝ) → ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ f : X →ᵇ ℝ, ENNReal.ofReal (f x - Λ f)

/-- Unfolding of `brycRate`. -/
theorem brycRate_def (Λ : (X →ᵇ ℝ) → ℝ) (x : X) :
    brycRate Λ x = ⨆ f : X →ᵇ ℝ, ENNReal.ofReal (f x - Λ f) :=
  (rfl)

/-- Each truncated difference `ENNReal.ofReal (f x - Λ f)` is at most the rate function. -/
theorem ofReal_sub_le_brycRate (Λ : (X →ᵇ ℝ) → ℝ) (f : X →ᵇ ℝ) (x : X) :
    ENNReal.ofReal (f x - Λ f) ≤ brycRate Λ x := by
  rw [brycRate_def]
  exact le_iSup (fun f : X →ᵇ ℝ => ENNReal.ofReal (f x - Λ f)) f

/-- The rate function is at most `c` exactly when every difference is at most `c` in `EReal`. -/
theorem brycRate_le_iff {x : X} {c : ℝ≥0∞} :
    brycRate Λ x ≤ c ↔ ∀ f : X →ᵇ ℝ, (f x : EReal) - Λ f ≤ (c : EReal) := by
  rw [brycRate_def, iSup_le_iff]
  refine forall_congr' fun f => ?_
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
    EReal.coe_strictMono.monotone.map_max, EReal.coe_zero, max_le_iff,
    and_iff_left (EReal.coe_ennreal_nonneg c), EReal.coe_sub]

/-- The rate function vanishes exactly when every test function is bounded at `x` by `Λ`. -/
@[simp]
theorem brycRate_eq_zero_iff {x : X} :
    brycRate Λ x = 0 ↔ ∀ f : X →ᵇ ℝ, f x ≤ Λ f := by
  rw [← nonpos_iff_eq_zero, brycRate_le_iff]
  simp only [EReal.coe_ennreal_zero, ← EReal.coe_sub, EReal.coe_nonpos, sub_nonpos]

/-- Bryc's rate function is lower semicontinuous: it is a supremum of continuous functions. -/
theorem lowerSemicontinuous_brycRate (Λ : (X →ᵇ ℝ) → ℝ) : LowerSemicontinuous (brycRate Λ) := by
  have h : brycRate Λ = fun x => ⨆ f : X →ᵇ ℝ, ENNReal.ofReal (f x - Λ f) :=
    funext (brycRate_def Λ)
  rw [h]
  exact lowerSemicontinuous_iSup fun f =>
    (ENNReal.continuous_ofReal.comp (f.continuous.sub continuous_const)).lowerSemicontinuous

/-- Each difference `f x - Λ f` is at most the rate function, in `EReal`. -/
theorem coe_sub_le_coe_brycRate (Λ : (X →ᵇ ℝ) → ℝ) (f : X →ᵇ ℝ) (x : X) :
    ((f x - Λ f : ℝ) : EReal) ≤ (brycRate Λ x : EReal) :=
  calc ((f x - Λ f : ℝ) : EReal) ≤ (ENNReal.ofReal (f x - Λ f) : EReal) := by
        rw [EReal.coe_ennreal_ofReal]
        exact le_max_left ((f x - Λ f : ℝ) : EReal) 0
    _ ≤ (brycRate Λ x : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (ofReal_sub_le_brycRate Λ f x)

/-- For every bounded continuous `f` and every point `x`, `f x - I x ≤ Λ f` in `EReal`, for the
rate function `I = brycRate Λ`. -/
theorem coe_sub_coe_brycRate_le (Λ : (X →ᵇ ℝ) → ℝ) (f : X →ᵇ ℝ) (x : X) :
    (f x : EReal) - (brycRate Λ x : EReal) ≤ (Λ f : EReal) := by
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ne_bot _))]
  calc (f x : EReal) = (Λ f : EReal) + ((f x - Λ f : ℝ) : EReal) := by
        rw [← EReal.coe_add, add_sub_cancel]
    _ ≤ (Λ f : EReal) + (brycRate Λ x : EReal) :=
        add_le_add le_rfl (coe_sub_le_coe_brycRate Λ f x)

/-- When `Λ 0 ≤ 0`, Bryc's rate function is the supremum of the differences `f x - Λ f` in
`EReal`: the term `f = 0` is nonnegative, so the truncation at `0` does not change the
supremum. -/
theorem coe_brycRate (hΛ0 : Λ 0 ≤ 0) (x : X) :
    ((brycRate Λ x : ℝ≥0∞) : EReal) = ⨆ f : X →ᵇ ℝ, ((f x : EReal) - (Λ f : EReal)) := by
  have hnonneg : (0 : EReal) ≤ ⨆ f : X →ᵇ ℝ, ((f x : EReal) - (Λ f : EReal)) := by
    refine le_iSup_of_le (0 : X →ᵇ ℝ) ?_
    rw [FunLike.coe_zero, Pi.zero_apply, EReal.coe_zero, zero_sub]
    exact EReal.neg_nonneg.2 (EReal.coe_nonpos.2 hΛ0)
  refine le_antisymm ?_ (iSup_le fun f => ?_)
  · rw [← EReal.coe_toENNReal hnonneg, EReal.coe_ennreal_le_coe_ennreal_iff,
      brycRate_le_iff, EReal.coe_toENNReal hnonneg]
    exact fun f => le_iSup (fun f : X →ᵇ ℝ => (f x : EReal) - Λ f) f
  · rw [← EReal.coe_sub]
    exact coe_sub_le_coe_brycRate Λ f x

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompletelyRegularSpace X] {l : Filter ι}
  {ε : ι → ℝ≥0} {μ : ι → Measure X}

/-- **The weak principle in Bryc's lemma.** On a completely regular space whose open sets are
measurable, at an eventually positive inverse speed tending to `0`, suppose that the normalized
logarithms `ε i * log ∫⁻ exp (f / ε i) dμ i` tend to a real limit `Λ f` for every bounded
continuous `f`, with `Λ 0 ≤ 0`. Then the family `μ i` satisfies the weak large deviation principle
with the rate function `brycRate Λ`. -/
theorem hasWeakLDP_brycRate (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l (𝓝 (Λ f : EReal))) :
    HasWeakLDP l ε μ (brycRate Λ) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨lowerSemicontinuous_brycRate Λ, by simp, by simp⟩
  refine ⟨lowerSemicontinuous_brycRate Λ, fun G hG => ?_, fun K hK => ?_⟩
  · refine le_liminf_coe_mul_log_measure_of_le_liminf_lintegral_exp hε ?_ (fun f x => ?_) hG
    -- The total masses have the real rate `Λ 0`.
    · have h0 := hΛ 0
      simp only [FunLike.coe_zero, Pi.zero_apply, zero_div, Real.exp_zero,
        ENNReal.ofReal_one, lintegral_one] at h0
      exact h0.limsup_eq.trans_lt (EReal.coe_lt_top _)
    · rw [(hΛ f).liminf_eq]
      exact coe_sub_coe_brycRate_le Λ f x
  -- The exponential Chebyshev bound for the family of all bounded continuous functions.
  · have h := limsup_coe_mul_log_measure_le_of_isCompact hε hpos (fun f : X →ᵇ ℝ => (f : X → ℝ))
      (fun f => f.continuous.lowerSemicontinuous) (fun f => (Λ f : EReal))
      (fun f => (hΛ f).limsup_eq.le) hK
    simpa only [EReal.coe_ennreal_iInf, coe_brycRate hΛ0] using h

namespace IsExponentiallyTight

/-- **Bryc's inverse Varadhan lemma.** On a completely regular space whose open sets are
measurable, at an inverse speed tending to `0`, let the family `μ i` be exponentially tight, and
suppose that the normalized logarithms `ε i * log ∫⁻ exp (f / ε i) dμ i` tend to a real limit
`Λ f` for every bounded continuous `f`, with `Λ 0 ≤ 0`. For probability measures the normalized
log mass is identically zero, so convergence along a nontrivial filter forces `Λ 0 = 0`. Then
the family satisfies the large deviation principle with the rate function `brycRate Λ`. -/
theorem hasLDP_brycRate (ht : IsExponentiallyTight l ε μ) (hε : Tendsto ε l (𝓝 0))
    (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l (𝓝 (Λ f : EReal))) :
    HasLDP l ε μ (brycRate Λ) :=
  (hasWeakLDP_brycRate hε ht.eventually_pos hΛ0 hΛ).hasLDP ht hε

/-- The rate function of Bryc's lemma is good, along a nontrivial filter. -/
theorem isGoodRateFunction_brycRate [l.NeBot] (ht : IsExponentiallyTight l ε μ)
    (hε : Tendsto ε l (𝓝 0)) (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l (𝓝 (Λ f : EReal))) :
    IsGoodRateFunction (brycRate Λ) :=
  (hasWeakLDP_brycRate hε ht.eventually_pos hΛ0 hΛ).isGoodRateFunction ht

/-- In Bryc's lemma, along a nontrivial filter, the limit `Λ f` is recovered from the rate
function `I = brycRate Λ` by Varadhan's formula `Λ f = sup_x (f x - I x)`. -/
theorem coe_eq_iSup_sub_brycRate [l.NeBot] (ht : IsExponentiallyTight l ε μ)
    (hε : Tendsto ε l (𝓝 0)) (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l (𝓝 (Λ f : EReal)))
    (f : X →ᵇ ℝ) : (Λ f : EReal) = ⨆ x, ((f x : EReal) - (brycRate Λ x : EReal)) :=
  tendsto_nhds_unique (hΛ f) (((ht.hasLDP_brycRate hε hΛ0 hΛ).laplacePrinciple hε).tendsto f)

end IsExponentiallyTight

end TauCeti.Probability
