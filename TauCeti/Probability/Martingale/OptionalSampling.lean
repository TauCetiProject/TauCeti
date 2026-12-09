/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Martingale.Basic

/-!
# Conditional optional sampling for supermartingales

`MeasureTheory.Supermartingale.stoppedProcess` shows that stopping a real supermartingale
at a stopping time preserves the supermartingale property for a sigma-finite filtration.
`MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le` compares the conditional
expectation of a bounded stopped value with the process at a deterministic lower time.
The bounds on the stopping time need only hold almost surely, and no sigma-finiteness
assumption is needed.
`MeasureTheory.IsStoppingTime.integrable_stoppedValue_of_ae_le` gives integrability
of a stopped value using only integrability up to its almost-sure bound.
`MeasureTheory.Martingale.integral_norm_stoppedValue_min_le` shows that stopping a
Banach-valued martingale at a bounded stopping time does not increase its `L¹` norm.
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

/-- For a sigma-finite filtration, stopping a Banach-valued martingale `f` at a stopping time `τ`
capped at `n` does not increase the `L¹` norm at time `n`:
`∫ ‖f_{τ ∧ n}‖ ≤ ∫ ‖f_n‖`. -/
theorem Martingale.integral_norm_stoppedValue_min_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → E}
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω, ‖stoppedValue f (fun ω ↦ min (τ ω) n) ω‖ ∂μ ≤ ∫ ω, ‖f n ω‖ ∂μ := by
  have key := hf.norm.expected_stoppedValue_mono (hτ.min_const n) (isStoppingTime_const ℱ n)
    (fun ω ↦ min_le_right _ _) (N := n) fun _ ↦ le_rfl
  rwa [stoppedValue_const, stoppedValue_norm] at key

end MeasureTheory
