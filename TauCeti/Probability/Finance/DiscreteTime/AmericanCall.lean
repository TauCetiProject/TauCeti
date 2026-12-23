/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.SnellEnvelope
public import TauCeti.Probability.Martingale.Basic

/-!
# The American call

Under a finite measure making the discounted prices stopped at the horizon a martingale, take a
call on one asset with a nonnegative strike `K` and a positive nondecreasing deterministic
numéraire `B`. The discounted strike `K / B t` does not increase, so the discounted payoff at
each date lies below the conditional expectation of the discounted terminal payoff. Then the
continuation value wins at every step of the Snell recursion, and the envelope is the
conditional expectation of the terminal payoff: early exercise has no value, and the American
call is worth the European call. No finiteness of the sample space is needed.

## Main results

* `MeasureTheory.Martingale.snellEnvelope_call_eq_condExp`: the Snell envelope of the discounted
  call payoff is the conditional expectation of the discounted terminal payoff.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, Proposition 4.2.5 and Remark 4.2.6.
* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, §5.3.
-/

public section

noncomputable section

open MeasureTheory

namespace MeasureTheory.Martingale

variable {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}

/-- **The American call is worth the European call.** Under a finite measure making the
discounted prices stopped at `T` a martingale, for a nonnegative strike `K` and a positive
nondecreasing deterministic numéraire `B`, the Snell envelope of the discounted call payoff
`(X s i - K / B s)⁺` is, at every date up to `T`, the conditional expectation of the discounted
terminal payoff. -/
theorem snellEnvelope_call_eq_condExp {Q : Measure Ω} [IsFiniteMeasure Q]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin d → ℝ} {T : ℕ}
    (hQ : Martingale (fun t ↦ X (min t T)) ℱ Q) {B : ℕ → ℝ} (hB : ∀ t ≤ T, 0 < B t)
    (hBm : ∀ t < T, B t ≤ B (t + 1)) {K : ℝ} (hK : 0 ≤ K) (i : Fin d) :
    ∀ t ≤ T, TauCeti.snellEnvelope Q ℱ (fun s ω ↦ max (X s ω i - K / B s) 0) T t =ᵐ[Q]
      Q[fun ω ↦ max (X T ω i - K / B T) 0 | ℱ t] := by
  -- The coordinate `i` of the stopped prices is a real martingale.
  have hXi : Martingale (fun t ω ↦ X (min t T) ω i) ℱ Q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).martingale_comp hQ
  have hXTi := hXi.integrable T
  simp only [min_self] at hXTi
  refine MeasureTheory.Integrable.snellEnvelope_ae_eq_condExp_of_le_condExp
    ((hXTi.sub (integrable_const _)).sup (integrable_const 0)) fun t ht ↦ ?_
  -- The payoff now lies below the conditional expectation of the terminal payoff.
  have hmono : MonotoneOn B (Set.Iic T) :=
    monotoneOn_of_le_add_one Set.ordConnected_Iic fun s _ _ hs ↦
      hBm s ((Nat.lt_succ_self s).trans_le (Set.mem_Iic.mp hs))
  have h := hXi.submartingale.max_sub_le_condExp ht
    (div_le_div_of_nonneg_left hK (hB t ht)
      (hmono (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht))
  simpa only [min_eq_left ht, min_self] using h

end MeasureTheory.Martingale
