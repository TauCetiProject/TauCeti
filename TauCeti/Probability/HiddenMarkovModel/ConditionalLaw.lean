/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Filter
public import TauCeti.Probability.HiddenMarkovModel.PathLaw
import TauCeti.Probability.HiddenMarkovModel.PrefixLaw
import TauCeti.Probability.Kernel.CondDistrib.RadonNikodym

/-!
# The conditional law of the current hidden state

For a hidden Markov model with a nonempty countable discrete state space,
`TauCeti.HMM.condDistrib_state_ae_eq_filter` identifies each filter weight with the conditional
probability of the corresponding state given the observations through the current time.
The equality holds almost surely under the path law for any measurable observation space
and any emission reference measure.

The reduction to a σ-finite reference in
`TauCeti.HMM.exists_sigmaFinite_ref_jointLaw_eq_jointDensity_eq` preserves the path law and
all joint densities, hence also the forward weights and likelihoods.

The emission densities may vanish. At zero or infinite likelihood the filter is the zero
vector, while the conditional distribution still has total mass one.

## References

* `ProbabilityTheory.condDistrib_apply_ae_eq_rnDeriv` and
  `MeasureTheory.Measure.rnDeriv_eq_div` give the density ratio for a conditional probability.
* R. van Handel, *Hidden Markov models*, Princeton University lecture notes (2008),
  Theorem 2.9 and Corollary 2.10, for strictly positive emission densities and a reference
  probability measure.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]

/-- A density for the observations restricted to an event gives the conditional probability
of that event after division by the likelihood. The reference may come from any model
with the same path law and joint densities. -/
theorem condDistrib_ae_eq_div_likelihood {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] (N : HMM S Y) [SigmaFinite N.ref]
    (hjoint : N.jointLaw = M.jointLaw) (hd : N.jointDensity = M.jointDensity)
    (t : ℕ) {g : (ℕ → S × Y) → T} (hg : AEMeasurable g M.jointLaw)
    {A : Set T} (hA : MeasurableSet A) {f : (Fin (t + 1) → Y) → ℝ≥0∞}
    (hf : AEMeasurable f (Measure.pi fun _ : Fin (t + 1) ↦ N.ref))
    (hnum : (M.jointLaw.restrict (g ⁻¹' A)).map (fun ω (i : Fin (t + 1)) ↦ (ω i).2) =
      (Measure.pi fun _ : Fin (t + 1) ↦ N.ref).withDensity f) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib g (fun ω (i : Fin (t + 1)) ↦ (ω i).2) M.jointLaw (fun i ↦ (ω i).2) A =
        f (fun i ↦ (ω i).2) / M.likelihood (fun i ↦ (ω i).2) t := by
  let obs := fun (ω : ℕ → S × Y) (i : Fin (t + 1)) ↦ (ω i).2
  let extend := fun (w : Fin (t + 1) → Y) (i : ℕ) ↦ w (Fin.clamp i t)
  let ρ := Measure.pi fun _ : Fin (t + 1) ↦ N.ref
  have hobs : Measurable obs := by fun_prop
  have hlaw : M.jointLaw.map obs = ρ.withDensity fun w ↦ M.likelihood (extend w) t := by
    rw [← hjoint, ← N.likelihood_eq_of_jointDensity_eq hd]
    exact N.jointLaw_map_obs t
  -- Compute the derivative under the observation law by dividing the two densities.
  have hac : M.jointLaw.map obs ≪ ρ :=
    hlaw.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hratio : (fun w ↦ condDistrib g obs M.jointLaw w A) =ᵐ[M.jointLaw.map obs]
      fun w ↦ f w / M.likelihood (extend w) t := by
    refine (condDistrib_apply_ae_eq_rnDeriv _ hobs.aemeasurable hg hA).trans ?_
    have hsub := hnum.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    refine (Measure.rnDeriv_eq_div hsub hac).trans (hac.ae_eq ?_)
    simp only [hnum, hlaw]
    exact (Measure.rnDeriv_withDensity₀ ρ hf).fun_div (Measure.rnDeriv_withDensity ρ (by fun_prop))
  filter_upwards [ae_of_ae_map hobs.aemeasurable hratio] with ω hω
  refine hω.trans (congrArg (f (obs ω) / ·) (M.likelihood_congr ?_))
  intro i hi
  simp only [extend, obs, Fin.val_clamp, min_eq_left hi]

/-- The conditional probability that the state at time `t` is `s` given the observations
from time `0` through `t` is almost surely the filter weight of `s`. -/
theorem condDistrib_state_ae_eq_filter [Nonempty S] (t : ℕ) (s : S) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω t).1) (fun ω (i : Fin (t + 1)) ↦ (ω i).2) M.jointLaw
          (fun i ↦ (ω i).2) {s} =
        M.filter (fun i ↦ (ω i).2) t s := by
  obtain ⟨N, hσ, hjoint, hd⟩ := M.exists_sigmaFinite_ref_jointLaw_eq_jointDensity_eq
  let obs := fun (ω : ℕ → S × Y) (i : Fin (t + 1)) ↦ (ω i).2
  let state := fun ω : ℕ → S × Y ↦ (ω t).1
  let extend := fun (w : Fin (t + 1) → Y) (i : ℕ) ↦ w (Fin.clamp i t)
  let ρ := Measure.pi fun _ : Fin (t + 1) ↦ N.ref
  have hobs : Measurable obs := by fun_prop
  -- Restrict to the state event before passing to observation records.
  have hstate : (M.jointLaw.restrict (state ⁻¹' {s})).map obs =
      ρ.withDensity fun w ↦ M.forward (extend w) t s := by
    ext B hB
    rw [Measure.map_apply hobs hB, Measure.restrict_apply (hobs hB), Set.inter_comm,
      withDensity_apply _ hB]
    rw [← hjoint, ← N.forward_eq_of_jointDensity_eq hd]
    exact N.jointLaw_state_obs_eq_lintegral_forward t s hB
  have h := M.condDistrib_ae_eq_div_likelihood N hjoint hd t (g := state)
    (measurable_pi_apply t).fst.aemeasurable (measurableSet_singleton s)
    (by fun_prop) hstate
  filter_upwards [h] with ω hω
  rw [hω, filter_def]
  have heq : ∀ i ≤ t, extend (obs ω) i = (ω i).2 := fun i hi ↦ by
    simp only [extend, obs, Fin.val_clamp, min_eq_left hi]
  rw [M.forward_congr heq]

end TauCeti.HMM
