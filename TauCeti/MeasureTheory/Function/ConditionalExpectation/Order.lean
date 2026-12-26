/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Order properties of conditional expectations

For a nonnegative integrable real random variable, its conditional expectation is
strictly positive almost everywhere on the event where the variable is strictly positive.
This applies to terminal densities, including conditioning at a bounded stopping time.

If nonnegative functions `D N` have integrals tending to `0`, then by Markov's inequality almost
everywhere some conditional expectation `μ[D N | m]` is below any given `ε > 0`
(`MeasureTheory.ae_exists_condExp_lt_of_tendsto_integral`).

Let `g` be an integrable real function, and let `f` be an `m`-measurable real function which is
integrable on every `m`-measurable set of finite measure. Then `f ≤ μ[g | m]` almost everywhere as
soon as the integral of `f` over each of these sets is at most that of `g`
(`MeasureTheory.ae_le_condExp_of_forall_setIntegral_le`).
-/

public section

open Filter Set Topology

namespace MeasureTheory

/-- The conditional expectation of a nonnegative integrable real random variable
is strictly positive almost everywhere on the event where the variable is strictly positive. -/
theorem Integrable.ae_pos_imp_condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf₀ : 0 ≤ᵐ[μ] f) : ∀ᵐ ω ∂μ, 0 < f ω → 0 < μ[f | m] ω := by
  let A := {ω | μ[f | m] ω = 0}
  have hA : MeasurableSet[m] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hint : ∫ ω in A, f ω ∂μ = 0 := by
    rw [← setIntegral_condExp hm hf hA]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hω
  have hz : f =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf₀) hf.integrableOn).mp hint
  filter_upwards [ae_imp_of_ae_restrict hz, condExp_nonneg (m := m) hf₀] with ω hzero hnonneg hpos
  exact lt_of_le_of_ne hnonneg fun heq ↦ hpos.ne' (hzero heq.symm)

/-- The conditional expectation of an integrable strictly positive real random variable
is strictly positive almost everywhere. -/
theorem Integrable.condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hpos : ∀ᵐ ω ∂μ, 0 < f ω) : ∀ᵐ ω ∂μ, 0 < μ[f | m] ω :=
  hpos.mp (hf.ae_pos_imp_condExp_pos hm (hpos.mono fun _ h ↦ h.le))

/-- If nonnegative functions `D N` have integrals tending to `0`, then almost everywhere some
conditional expectation `μ[D N | m]` is below any given `ε > 0`, by Markov's inequality. -/
theorem ae_exists_condExp_lt_of_tendsto_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ N, 0 ≤ᵐ[μ] D N)
    (hD : Tendsto (fun N ↦ ∫ y, D N y ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ N, μ[D N | m] x < ε := by
  rw [ae_iff]
  simp only [not_exists, not_lt]
  have hbound (N : ℕ) : μ.real {x | ∀ N, ε ≤ μ[D N | m] x} ≤ (∫ y, D N y ∂μ) / ε := by
    rw [le_div_iff₀ hε, mul_comm, ← integral_condExp hm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono
      (Set.ofPred_subset_ofPred.2 fun _ hx ↦ hx N)) hε.le).trans
      (mul_meas_ge_le_integral_of_nonneg (condExp_nonneg (hD_nonneg N)) integrable_condExp ε)
  have h0 : μ.real {x | ∀ N, ε ≤ μ[D N | m] x} ≤ 0 :=
    ge_of_tendsto' (by simpa using hD.div_const ε) hbound
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

/-- Let `g` be integrable, and let `f` be almost everywhere strongly measurable for a sub-σ-algebra
`m` and integrable on every `m`-measurable set of finite measure. If the integral of `f` over each
of these sets is at most the integral of `g`, then `f ≤ μ[g | m]` almost everywhere. This is the
inequality version of `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`. -/
theorem ae_le_condExp_of_forall_setIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {f g : Ω → ℝ}
    (hg : Integrable g μ) (hf : ∀ s, MeasurableSet[m] s → μ s < ⊤ → IntegrableOn f s μ)
    (h : ∀ s, MeasurableSet[m] s → μ s < ⊤ → ∫ ω in s, f ω ∂μ ≤ ∫ ω in s, g ω ∂μ)
    (hfm : AEStronglyMeasurable[m] f μ) : f ≤ᵐ[μ] μ[g | m] := by
  -- Compare `μ[g | m]` with an `m`-measurable version of `f`, for the restriction of `μ` to `m`.
  have hmk : StronglyMeasurable[m] (μ[g | m] - hfm.mk f) :=
    stronglyMeasurable_condExp.sub hfm.stronglyMeasurable_mk
  have hint (s : Set Ω) (hs : MeasurableSet[m] s) (hμs : μ s < ⊤) :
      IntegrableOn (hfm.mk f) s μ :=
    (hf s hs hμs).congr (ae_restrict_of_ae hfm.ae_eq_mk)
  have hle : 0 ≤ᵐ[μ.trim hm] μ[g | m] - hfm.mk f := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite (fun s hs hμs ↦ ?_)
      fun s hs hμs ↦ ?_ <;> rw [trim_measurableSet_eq hm hs] at hμs
    · rw [IntegrableOn, restrict_trim hm _ hs]
      exact (integrable_condExp.integrableOn.sub (hint s hs hμs)).trim hm hmk
    · rw [← setIntegral_trim hm hmk hs,
        integral_sub' integrable_condExp.integrableOn (hint s hs hμs), sub_nonneg,
        setIntegral_condExp hm hg hs, ← integral_congr_ae (ae_restrict_of_ae hfm.ae_eq_mk)]
      exact h s hs hμs
  filter_upwards [ae_le_of_ae_le_trim hle, hfm.ae_eq_mk] with ω h₁ h₂
  rw [h₂]
  exact sub_nonneg.1 h₁

end MeasureTheory
