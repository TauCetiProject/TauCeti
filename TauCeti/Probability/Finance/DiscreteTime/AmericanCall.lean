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

Under a martingale measure for the discounted prices, the discounted payoff of a call on an
asset with a nonnegative strike and a positive nondecreasing deterministic numéraire is a
submartingale up to the horizon: the discounted strike `K / B t` does not increase, and the
positive part of a submartingale is one. The Snell envelope of a submartingale is the
conditional expectation of its terminal value, so early exercise has no value: the American call
is worth the European call. No finiteness of the sample space is needed.

## Main results

* `TauCeti.Finance.max_sub_le_condExp`: the call payoff now lies below the conditional
  expectation of the terminal payoff.
* `TauCeti.Finance.snellEnvelope_call_eq_condExp`: the Snell envelope of the discounted call
  payoff is the conditional expectation of the discounted terminal payoff.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, §3.2.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Finance

variable {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}

/-- A positive numéraire that does not decrease up to `T` discounts a nonnegative strike to at
least its value at `T`. -/
theorem div_le_div_of_le_succ {B : ℕ → ℝ} {T : ℕ} (hB : ∀ t ≤ T, 0 < B t)
    (hBm : ∀ t < T, B t ≤ B (t + 1)) {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : t ≤ T) :
    K / B T ≤ K / B t := by
  have hmono : ∀ s, t ≤ s → s ≤ T → B t ≤ B s := by
    intro s hts
    induction s, hts using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ s _ ih => exact fun hs ↦ (ih (by omega)).trans (hBm s (by omega))
  exact div_le_div_of_nonneg_left hK (hB t ht) (hmono T ht le_rfl)

/-- For a real price stopped at `T` that is a martingale and a strike that does not increase
up to `T`, the call payoff now lies below the conditional expectation of the terminal payoff. -/
theorem max_sub_le_condExp {Q : Measure Ω} [IsFiniteMeasure Q] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {T : ℕ} (hY : Martingale (fun t ↦ Y (min t T)) ℱ Q) {c : ℕ → ℝ}
    (hc : ∀ t ≤ T, c T ≤ c t) {t : ℕ} (ht : t ≤ T) :
    (fun ω ↦ max (Y t ω - c t) 0) ≤ᵐ[Q] Q[fun ω ↦ max (Y T ω - c T) 0 | ℱ t] := by
  have hYT : Integrable (Y T) Q := by simpa using hY.integrable T
  have hYc : Q[Y T | ℱ t] =ᵐ[Q] Y t := by
    have h := hY.condExp_ae_eq ht
    simp only [min_eq_left ht, min_self] at h
    exact h
  have hlow : Q[fun ω ↦ Y T ω - c T | ℱ t] ≤ᵐ[Q] Q[fun ω ↦ max (Y T ω - c T) 0 | ℱ t] :=
    condExp_mono (hYT.sub (integrable_const _))
      ((hYT.sub (integrable_const (c T))).sup (integrable_const (0 : ℝ)))
      (ae_of_all _ fun ω ↦ le_max_left _ _)
  have hnn : 0 ≤ᵐ[Q] Q[fun ω ↦ max (Y T ω - c T) 0 | ℱ t] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ le_max_right _ _)
  have hlin : Q[fun ω ↦ Y T ω - c T | ℱ t] =ᵐ[Q] fun ω ↦ Y t ω - c T := by
    refine (condExp_sub (m := ℱ t) hYT (integrable_const (c T))).trans ?_
    rw [condExp_const (ℱ.le t)]
    filter_upwards [hYc] with ω hω
    simp [hω]
  filter_upwards [hlow, hnn, hlin] with ω h1 h2 h3
  simp only [Pi.zero_apply] at h1 h2 h3 ⊢
  refine max_le ?_ h2
  linarith [hc t ht]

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
  set Z : ℕ → Ω → ℝ := fun s ω ↦ max (X s ω i - K / B s) 0
  -- The coordinate `i` of the stopped prices is a real martingale.
  have hXi : Martingale (fun t ω ↦ X (min t T) ω i) ℱ Q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).martingale_comp hQ
  have hmeas : ∀ s ≤ T, StronglyMeasurable[ℱ s] (Z s) := fun s hs ↦ by
    have h := hXi.stronglyAdapted s
    simp only [min_eq_left hs] at h
    exact ((continuous_id.sub continuous_const).max continuous_const).comp_stronglyMeasurable h
  have hint : ∀ s ≤ T, Integrable (Z s) Q := fun s hs ↦ by
    have h := hXi.integrable s
    simp only [min_eq_left hs] at h
    exact (h.sub (integrable_const (K / B s))).sup (integrable_const (0 : ℝ))
  -- The payoff now lies below the conditional expectation of the terminal payoff.
  have hsub : ∀ t ≤ T, Z t ≤ᵐ[Q] Q[Z T | ℱ t] := fun t ht ↦
    max_sub_le_condExp (Y := fun s ω ↦ X s ω i) hXi
      (c := fun s ↦ K / B s) (fun t ht ↦ div_le_div_of_le_succ hB hBm hK ht) ht
  -- Backward induction from the horizon.
  suffices h : ∀ k t, t + k = T →
      TauCeti.snellEnvelope Q ℱ Z T t =ᵐ[Q] Q[Z T | ℱ t] from
    fun t ht ↦ h (T - t) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    obtain rfl : t = T := by omega
    rw [TauCeti.snellEnvelope_self, condExp_of_stronglyMeasurable (ℱ.le t) (hmeas t le_rfl)
      (hint t le_rfl)]
  | succ k ih =>
    intro t ht
    have htT : t < T := by omega
    have hnext := ih (t + 1) (by omega)
    have htower : Q[TauCeti.snellEnvelope Q ℱ Z T (t + 1) | ℱ t] =ᵐ[Q] Q[Z T | ℱ t] :=
      (condExp_congr_ae hnext).trans
        (condExp_condExp_of_le (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1)))
    filter_upwards [htower, hsub t htT.le] with ω h1 h2
    rw [TauCeti.snellEnvelope_apply_of_lt htT, h1]
    exact max_eq_right h2

end TauCeti.Finance
