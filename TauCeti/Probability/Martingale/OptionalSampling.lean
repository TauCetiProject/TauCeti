/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Martingale.Basic

/-!
# Conditional optional sampling for supermartingales and norms of stopped martingales

`MeasureTheory.Supermartingale.stoppedProcess` shows that stopping a real supermartingale
at a stopping time preserves the supermartingale property for a sigma-finite filtration.
`MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le` compares the conditional
expectation of a bounded stopped value with the process at a deterministic lower time.
The bounds on the stopping time need only hold almost surely, and no sigma-finiteness
assumption is needed.
`MeasureTheory.IsStoppingTime.integrable_stoppedValue_of_ae_le` gives integrability
of a stopped value using only integrability up to its almost-sure bound.
`MeasureTheory.Martingale.setLIntegral_eNorm_stoppedValue_le` shows that, on every set of the
stopped σ-algebra, the integrated norm of a Banach-valued martingale at a bounded stopping time
is at most the integrated norm at the bound.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m} {V : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {n N : ℕ}

/-- For a sigma-finite filtration, stopping a real supermartingale `V` at a stopping time `τ`
preserves the supermartingale property. -/
protected theorem Supermartingale.stoppedProcess [SigmaFiniteFiltration μ ℱ]
    (hV : Supermartingale V ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    Supermartingale (stoppedProcess V τ) ℱ μ := by
  have hneg : stoppedProcess (-V) τ = -stoppedProcess V τ :=
    stoppedProcess_comp (τ := τ) (u := V) Neg.neg
  simpa only [hneg, neg_neg] using (hV.neg.stoppedProcess hτ).neg

/-- If a stopping time `τ` lies almost surely between deterministic times `n` and `N`,
then the conditional expected stopped value of a supermartingale `V` given `ℱ n`
is almost surely at most `V n`.

See Bingham, *M3A22 Mathematical Finance*, Lecture 13, §6, Proposition (ii),
for the stopped-supermartingale property on a finite sample space. -/
theorem Supermartingale.condExp_stoppedValue_ae_le (hV : Supermartingale V ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hn : ∀ᵐ ω ∂μ, (n : WithTop ℕ) ≤ τ ω)
    (hN : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) :
    μ[stoppedValue V τ | ℱ n] ≤ᵐ[μ] V n := by
  by_cases hfin : SigmaFinite (μ.trim (ℱ.le n))
  · -- Sample at `max n i`, since sigma-finiteness is only needed from time `n` onward.
    have hmono : Monotone (fun i : ℕ ↦ max n i) := fun _ _ hij ↦ max_le_max_left n hij
    let 𝒢 := ℱ.comp hmono
    let W : ℕ → Ω → ℝ := fun i ↦ V (max n i)
    have : SigmaFiniteFiltration μ 𝒢 :=
      Filtration.sigmaFiniteFiltration_comp_of_le hmono fun i ↦ le_max_left n i
    have hW : Supermartingale W 𝒢 μ := hV.comp hmono
    have hleft : stoppedProcess W τ n =ᵐ[μ] V n := by
      filter_upwards [hn] with ω hω
      simpa only [W, max_self] using stoppedProcess_eq_of_le (i := n) (u := W) hω
    have hright : stoppedProcess W τ (max n N) =ᵐ[μ] stoppedValue V τ := by
      filter_upwards [hn, hN] with ω hlo hhi
      have hcap : τ ω ≤ (max n N : ℕ) := hhi.trans (WithTop.coe_le_coe.mpr (le_max_right n N))
      have hw : n ≤ (τ ω).untopA :=
        (WithTop.le_untopA_iff (ne_top_of_le_ne_top WithTop.coe_ne_top hhi)).2 hlo
      rw [stoppedProcess_eq_of_ge (i := max n N) (u := W) hcap, stoppedValue]
      simp only [W, max_eq_right hw]
    have hle : μ[stoppedProcess W τ (max n N) | ℱ n] ≤ᵐ[μ] stoppedProcess W τ n := by
      simpa only [𝒢, Filtration.comp_apply, max_self] using
        (hW.stoppedProcess (hτ.comp_of_le hmono (le_max_right n))).condExp_ae_le (le_max_left n N)
    filter_upwards [hle, condExp_congr_ae (m := ℱ n) hright, hleft] with ω hω hEq hVal using
      hEq ▸ hVal ▸ hω
  · simpa only [condExp_of_not_sigmaFinite (ℱ.le n) hfin] using hV.condExp_ae_le (le_refl n)

/-- The value at a stopping time `τ` almost surely bounded by `N` is integrable if
the process `u` is integrable at every time up to `N`. -/
theorem IsStoppingTime.integrable_stoppedValue_of_ae_le {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → Ω → E} (hτ : IsStoppingTime ℱ τ) (hint : ∀ k ≤ N, Integrable (u k) μ)
    (hN : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) : Integrable (stoppedValue u τ) μ := by
  -- Freeze the process at `N` to apply integrability of the stopped process.
  refine (integrable_stoppedProcess hτ (u := fun k ↦ u (min k N))
    (fun k ↦ hint _ (min_le_right k N)) N).congr ?_
  filter_upwards [hN] with ω hω
  rw [stoppedProcess_eq_of_ge (i := N) hω, stoppedValue]
  exact congrArg (fun k ↦ u k ω) (min_eq_left (WithTop.untopA_le hω))

/-- On a set `s` of the σ-algebra of a stopping time `τ` bounded by `n`, the integrated norm of a
martingale at `τ` is at most its integrated norm at time `n`. -/
theorem Martingale.setLIntegral_eNorm_stoppedValue_le {ι E : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [Countable ι] [Nonempty ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]
    {f : ι → Ω → E} {τ : Ω → WithTop ι} {n : ι} (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ n)
    [SigmaFinite (μ.trim (hτ.measurableSpace_le_of_le hτ_le))] {s : Set Ω}
    (hs : MeasurableSet[hτ.measurableSpace] s) :
    ∫⁻ ω in s, ‖stoppedValue f τ ω‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω‖ₑ ∂μ := by
  have hae := hf.stoppedValue_ae_eq_condExp_of_le_const hτ hτ_le
  rw [setLIntegral_congr_fun_ae (hτ.measurableSpace_le_of_le hτ_le _ hs)
      (hae.mono fun ω hω _ ↦ by rw [hω]),
    ← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp.integrableOn,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable n).integrableOn]
  exact ENNReal.ofReal_le_ofReal (setIntegral_norm_condExp_le hs _)

end MeasureTheory
