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

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]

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
  have hlaw : M.jointLaw.map obs = ρ.withDensity fun w ↦ M.likelihood (extend w) t := by
    rw [← hjoint, ← N.likelihood_eq_of_jointDensity_eq hd]
    exact N.jointLaw_map_obs t
  -- Compute the derivative under the observation law by dividing the two densities.
  have hac : M.jointLaw.map obs ≪ ρ :=
    hlaw.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hfilter : (fun w ↦ condDistrib state obs M.jointLaw w {s}) =ᵐ[M.jointLaw.map obs]
      fun w ↦ M.filter (extend w) t s := by
    refine (condDistrib_apply_ae_eq_rnDeriv (g := state) _ hobs.aemeasurable
      (measurable_pi_apply t).fst.aemeasurable (measurableSet_singleton s)).trans ?_
    have hsub := hstate.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    refine (Measure.rnDeriv_eq_div hsub hac).trans (hac.ae_eq ?_)
    simp only [hstate, hlaw, filter_def]
    exact (Measure.rnDeriv_withDensity ρ (by fun_prop)).fun_div
      (Measure.rnDeriv_withDensity ρ (by fun_prop))
  -- The clamped record agrees with the path through time `t`, which suffices for the filter.
  filter_upwards [ae_of_ae_map hobs.aemeasurable hfilter] with ω hω
  refine hω.trans (congrFun (M.filter_congr ?_) s)
  intro i hi
  simp only [extend, obs, Fin.val_clamp, min_eq_left hi]

end TauCeti.HMM
