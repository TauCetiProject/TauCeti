/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.HiddenMarkovModel.ConditionalLaw
import Mathlib.Probability.HasCondDistrib
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Prediction and the time-zero posterior in hidden Markov models

For a hidden Markov model `M : HMM S Y` with a countable discrete state space,
`TauCeti.HMM.condDistrib_state_ae_eq_filter` identifies the filter at time `t` with the conditional
law of the state at time `t` given the observations up to time `t`. This file establishes the
companion prediction laws and the Bayes interpretation at time `0`:

* **`k`-step state prediction** (`TauCeti.HMM.condDistrib_state_eq_predict`): the conditional law
  of the state at time `t + k` given the observations up to time `t` is the filter at time `t`
  propagated `k` steps by `M.transKernel ^ k`. At `k = 1`
  (`TauCeti.HMM.condDistrib_state_add_one_eq_predict`) this is the one-step predictive vector
  `s' ↦ ∑' s, M.filter y t s * M.trans s s'` weighted by `M.dens` in the normalized filter
  recursion.
* **Normalizer as conditional density** (`TauCeti.HMM.condDistrib_obs_succ_ae_eq_withDensity`,
  `TauCeti.HMM.condDistrib_obs_succ_apply_ae_eq_lintegral`,
  `TauCeti.HMM.condDistrib_obs_succ_apply_ae_eq_lintegral_normalizer`): given the observations up
  to time `t`, the conditional law of the next observation has density
  `v ↦ ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v` with respect to `M.ref`.
* **Time-zero posterior** (`TauCeti.HMM.posterior_emitKernel_apply_singleton`,
  `TauCeti.HMM.posterior_emitKernel_ae_eq_withDensity`): at time `0`, the filter coincides almost
  surely with Mathlib's posterior kernel `(M.emitKernel)†(M.init.toMeasure)` of the emission kernel
  with prior `M.init`.

None of these results assumes that the reference measure `M.ref` is σ-finite, nor measurability of
the observation sets in the set-evaluation identities. The prediction laws follow from the `k`-step
Markov property of the pair chain
(`MeasureTheory.Measure.markovChainLaw_map_prefix_eval_add_eq_compProd` and
`MeasureTheory.Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd`), the hidden-state
integration identity `MeasureTheory.Measure.map_prodMap_compProd_comap_prodMk`, and
`TauCeti.HMM.condDistrib_state_ae_eq_filter`. The time-zero posterior identity follows from
`TauCeti.HMM.jointLaw_map_eval_zero`, `ProbabilityTheory.ae_eq_posterior_of_compProd_eq`, and
`ProbabilityTheory.HasCondDistrib.measurableEquiv_comp_right`.

## References

* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Theorems 2.7, 2.9, 2.14 and Corollary 2.10.
* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (18)–(21) and (91)–(103).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti.HMM

section Main

variable {S Y : Type*} [MeasurableSpace Y] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [Countable S] (M : HMM S Y)

/-! ### Multi-step state prediction -/

/-- Projecting the `k`-step pair kernel onto the hidden state gives the `k`-step transition
kernel evaluated at the initial state. -/
private theorem pairKernel_pow_map_fst (k : ℕ) :
    (M.pairKernel ^ k).map Prod.fst = (M.transKernel ^ k).comap Prod.fst measurable_fst := by
  ext p : 1
  rw [Kernel.map_apply _ measurable_fst, Kernel.comap_apply]
  exact Kernel.map_pow_apply_of_map_apply measurable_fst
    (fun q ↦ by rw [M.pairKernel_apply, ← Measure.fst, Measure.fst_compProd]) k p

/-- Given the state-observation pairs up to time `t`, the hidden state at time `t + k` has the
`k`-step transition law out of the state at time `t`. -/
private theorem jointLaw_map_prefix_state_add (t k : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i), (ω (t + k)).fst)) =
      (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ ω i) ⊗ₘ
        (M.transKernel ^ k).comap (fun w : Fin (t + 1) → S × Y ↦ (w (Fin.last t)).fst)
          (measurable_pi_apply _).fst := by
  have h := congrArg (Measure.map (Prod.map id Prod.fst))
    (Measure.markovChainLaw_map_prefix_eval_add_eq_compProd
      (M.init.toMeasure ⊗ₘ M.emitKernel) M.pairKernel t k)
  rw [← M.jointLaw_def, Measure.map_map (measurable_id.prodMap measurable_fst) (by fun_prop),
    ← Measure.compProd_comap_map _ _ _ measurable_fst, M.pairKernel_pow_map_fst k,
    ← Kernel.comap_comp_right] at h
  exact h

/-- Conditional on the hidden state at time `t` being `s`, the prefix through time `t` and the
strictly future path from time `t + 1` onwards are independent under the pair-chain path law. -/
private theorem markovChainLaw_pairKernel_restrict_map_prefixSplitEquiv
    (μ : PMF S) (t : ℕ) (s : S) :
    ((markovChainLaw (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel).restrict
        ((fun ω ↦ (ω t).fst) ⁻¹' {s})).map (prefixSplitEquiv (t + 1)) =
      (((markovChainLaw (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel).map
          fun ω (i : Fin (t + 1)) ↦ ω i).restrict
        ((fun w : Fin (t + 1) → S × Y ↦ (w (Fin.last t)).fst) ⁻¹' {s})).prod
        (markovChainLaw (M.transKernel s ⊗ₘ M.emitKernel) M.pairKernel) := by
  set P := markovChainLaw (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel
  set F : Set (Fin (t + 1) → S × Y) := (fun w ↦ (w (Fin.last t)).fst) ⁻¹' {s}
  have hF : MeasurableSet F := (measurableSet_singleton s).preimage (by fun_prop)
  have hsplit : P.map (prefixSplitEquiv (t + 1)) =
      (P.map fun ω (i : Fin (t + 1)) ↦ ω i) ⊗ₘ
        (M.pairKernel.markovChainKernel.map (shift (S × Y))).comap
          (fun w : Fin (t + 1) → S × Y ↦ w (Fin.last t)) (measurable_pi_apply _) := by
    have h := congrArg (Measure.map (Prod.map id (shift (S × Y))))
      (Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
        (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel t)
    rw [Measure.map_map (measurable_id.prodMap measurable_shift)
        ((by fun_prop : Measurable fun x : ℕ → S × Y ↦ fun i : Fin (t + 1) ↦ x i).prodMk
          (measurable_shift_iterate t)),
      ← Measure.compProd_comap_map _ _ _ measurable_shift] at h
    convert h using 2
    funext ω
    refine Prod.ext (by simp [prefixSplitEquiv_apply]) (funext fun j ↦ ?_)
    simp only [prefixSplitEquiv_apply, Function.comp_apply, Prod.map_apply, shift_apply,
      shift_iterate_apply]
    congr 1
    omega
  have hpre : (prefixSplitEquiv (t + 1)) ⁻¹' (F ×ˢ Set.univ) = (fun ω ↦ (ω t).fst) ⁻¹' {s} := by
    ext ω
    simp [F, prefixSplitEquiv_apply]
  rw [← hpre, ← Measure.restrict_map (prefixSplitEquiv (t + 1)).measurable (hF.prod .univ),
    hsplit, ← Measure.compProd_restrict_left _ _ hF, ← Measure.compProd_const]
  refine Measure.compProd_congr ?_
  filter_upwards [ae_restrict_mem hF] with w hw
  rw [Kernel.comap_apply, Kernel.map_apply _ measurable_shift, Kernel.markovChainKernel_apply,
    Kernel.const_apply]
  have h1 := Measure.markovChainLaw_map_shift_iterate
    (Measure.dirac (w (Fin.last t))) M.pairKernel 1
  have hws : (w (Fin.last t)).fst = s := hw
  rw [Function.iterate_one, pow_one, Measure.dirac_bind M.pairKernel.measurable,
    M.pairKernel_apply, hws] at h1
  exact h1

/-- Restricting the pair-chain path law to `{ω | (ω t).fst = s}` matches the restricted prefix
law on any prefix event `A`, without assuming `A` is measurable. -/
private theorem markovChainLaw_pairKernel_preimage_prefix_inter
    (μ : PMF S) (t : ℕ) (s : S) (A : Set (Fin (t + 1) → S × Y)) :
    markovChainLaw (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel
        ((fun ω (i : Fin (t + 1)) ↦ ω i) ⁻¹' A ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s}) =
      ((markovChainLaw (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel).map
          fun ω (i : Fin (t + 1)) ↦ ω i).restrict
        ((fun w : Fin (t + 1) → S × Y ↦ (w (Fin.last t)).fst) ⁻¹' {s}) A := by
  have h := congrArg (fun ρ ↦ ρ (A ×ˢ Set.univ))
    (M.markovChainLaw_pairKernel_restrict_map_prefixSplitEquiv μ t s)
  rw [MeasurableEquiv.map_apply,
    Measure.restrict_apply' ((measurableSet_singleton s).preimage (by fun_prop)),
    Measure.prod_prod, measure_univ, mul_one] at h
  convert h using 2
  ext ω
  simp [prefixSplitEquiv_apply]

/-- Fixing the hidden state at time `t` to `s` factors the probability of any prefix event and any
strictly future event, without measurability assumptions on either event. -/
private theorem markovChainLaw_pairKernel_inter_prefixSplit_apply
    (μ : PMF S) (t : ℕ) (s : S) (A : Set (Fin (t + 1) → S × Y)) (D : Set (ℕ → S × Y)) :
    markovChainLaw (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel
        ((fun ω (i : Fin (t + 1)) ↦ ω i) ⁻¹' A ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s} ∩
          (fun ω n ↦ ω (t + 1 + n)) ⁻¹' D) =
      markovChainLaw (μ.toMeasure ⊗ₘ M.emitKernel) M.pairKernel
        ((fun ω (i : Fin (t + 1)) ↦ ω i) ⁻¹' A ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s}) *
        markovChainLaw (M.transKernel s ⊗ₘ M.emitKernel) M.pairKernel D := by
  have h := congrArg (fun ρ ↦ ρ (A ×ˢ D))
    (M.markovChainLaw_pairKernel_restrict_map_prefixSplitEquiv μ t s)
  rw [MeasurableEquiv.map_apply,
    Measure.restrict_apply' ((measurableSet_singleton s).preimage (by fun_prop)),
    Measure.prod_prod, ← M.markovChainLaw_pairKernel_preimage_prefix_inter μ t s A] at h
  convert h using 2
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, prefixSplitEquiv_apply]
  tauto

/-- The probability that the observations up to time `t` lie in `B` and the hidden state at time
`t + k` is `s'` is the sum over `s` of the probability of `B` with state `s` at time `t`, weighted
by the `k`-step transition probability from `s` to `s'`. No measurability of `B` is needed. -/
theorem jointLaw_obs_state_add_apply (t k : ℕ) (B : Set (Fin (t + 1) → Y)) (s' : S) :
    M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
        (fun ω ↦ (ω (t + k)).fst) ⁻¹' {s'}) =
      ∑' s, M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
          (fun ω ↦ (ω t).fst) ⁻¹' {s}) * (M.transKernel ^ k) s {s'} := by
  cases k with
  | zero =>
    classical
    simp only [add_zero, pow_zero, Kernel.one_apply,
      Measure.dirac_apply' _ (measurableSet_singleton s'), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  | succ k =>
    rw [← tsum_measure_inter_preimage_singleton (μ := M.jointLaw) (measurable_pi_apply t).fst]
    refine tsum_congr fun s ↦ ?_
    have hset : (fun (ω : ℕ → S × Y) (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
        (fun ω ↦ (ω (t + (k + 1))).fst) ⁻¹' {s'} ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s} =
        (fun (ω : ℕ → S × Y) (i : Fin (t + 1)) ↦ ω i) ⁻¹'
          ((fun (w : Fin (t + 1) → S × Y) i ↦ (w i).snd) ⁻¹' B) ∩
          (fun ω ↦ (ω t).fst) ⁻¹' {s} ∩
          (fun ω n ↦ ω (t + 1 + n)) ⁻¹' ((fun η : ℕ → S × Y ↦ (η k).fst) ⁻¹' {s'}) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, add_assoc, add_comm 1 k]
      tauto
    rw [hset, M.jointLaw_def, M.markovChainLaw_pairKernel_inter_prefixSplit_apply M.init t s]
    congr 1
    have hst : (markovChainLaw (M.transKernel s ⊗ₘ M.emitKernel) M.pairKernel).map
        (fun η n ↦ (η n).fst) = markovChainLaw (M.transKernel s) M.transKernel := by
      have h := Measure.markovChainLaw_map_comp (M.transKernel s ⊗ₘ M.emitKernel) M.pairKernel
        M.transKernel measurable_fst
        (fun p ↦ by rw [M.pairKernel_apply, ← Measure.fst, Measure.fst_compProd])
      rwa [← Measure.fst, Measure.fst_compProd] at h
    rw [← Measure.map_apply (measurable_pi_apply k).fst (measurableSet_singleton s'),
      show (fun η : ℕ → S × Y ↦ (η k).fst) = (fun x : ℕ → S ↦ x k) ∘ fun η n ↦ (η n).fst from rfl,
      ← Measure.map_map (measurable_pi_apply k) (by fun_prop), hst,
      Measure.markovChainLaw_map_eval, ← Kernel.comp_apply, ← Kernel.mul_def, ← pow_succ]

/-- The joint law of the observations up to time `t` and the state at time `t + k` is the law of
the observations composed with the `k`-step transition kernel applied to the conditional law of the
state at time `t`. -/
theorem jointLaw_map_obs_state_add [Nonempty S] (t k : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (ω i).snd), (ω (t + k)).fst)) =
      (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⊗ₘ
        ((M.transKernel ^ k) ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw) := by
  let f : (Fin (t + 1) → S × Y) → Fin (t + 1) → Y := fun w i ↦ (w i).snd
  let g : (Fin (t + 1) → S × Y) → S := fun w ↦ (w (Fin.last t)).fst
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hfg : (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ ω i).map (fun w ↦ (f w, g w)) =
      ((M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ ω i).map f) ⊗ₘ
        condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw := by
    rw [Measure.map_map (hf.prodMk hg) (by fun_prop), Measure.map_map hf (by fun_prop)]
    simp only [f, g, Function.comp_def, Fin.val_last]
    exact (compProd_map_condDistrib (Measurable.aemeasurable (by fun_prop))
      (measurable_pi_apply t).fst.aemeasurable).symm
  have h := Measure.map_prodMap_compProd_comap_prodMk
    (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ ω i) hf hg
    (condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw)
    (Kernel.prodMkLeft (Fin (t + 1) → Y) (M.transKernel ^ k)) hfg
  have hker : (Kernel.prodMkLeft (Fin (t + 1) → Y) (M.transKernel ^ k)).comap
      (fun w ↦ (f w, g w)) (hf.prodMk hg) = (M.transKernel ^ k).comap g hg := by
    ext w : 1
    simp [Kernel.comap_apply]
  rw [hker, ← M.jointLaw_map_prefix_state_add t k,
    Measure.map_map (hf.prodMap measurable_id) (by fun_prop), Measure.map_map hf (by fun_prop),
    Kernel.snd_compProd_prodMkLeft] at h
  exact h

/-- The conditional distribution of the state at time `t + k` given the observations up to time `t`
is almost surely the `k`-step transition kernel composed with the filtering conditional
distribution at time `t`. -/
theorem condDistrib_state_add_ae_eq_comp [Nonempty S] (t k : ℕ) :
    condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd]
        (M.transKernel ^ k) ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw :=
  condDistrib_ae_eq_of_measure_eq_compProd
    (Measurable.aemeasurable (by fun_prop))
    (measurable_pi_apply (t + k)).fst.aemeasurable
    (M.jointLaw_map_obs_state_add t k)

/-- **Multi-step state prediction**: the conditional probability that the state at time `t + k` is
`s'` given the observations up to time `t` is almost surely the filter at time `t` moved `k` steps
by the transition kernel. -/
theorem condDistrib_state_eq_predict [Nonempty S] (t k : ℕ) (s' : S) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {s'} =
        ∑' s, M.filter (fun i ↦ (ω i).snd) t s * (M.transKernel ^ k) s {s'} := by
  have hcomp := ae_of_ae_map (Measurable.aemeasurable (by fun_prop))
    (M.condDistrib_state_add_ae_eq_comp t k)
  have hfilt : ∀ᵐ ω ∂M.jointLaw, ∀ s : S,
      condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {s} =
        M.filter (fun i ↦ (ω i).snd) t s :=
    ae_all_iff.mpr (M.condDistrib_state_ae_eq_filter t)
  filter_upwards [hcomp, hfilt] with ω hω hωf
  rw [hω, Kernel.comp_apply' _ _ _ (measurableSet_singleton s'), lintegral_countable']
  exact tsum_congr fun s ↦ by rw [hωf s, mul_comm]

/-- **One-step state prediction**: the conditional probability that the state at time `t + 1` is
`s'` given the observations up to time `t` is almost surely `∑' s, M.filter y t s * M.trans s s'`,
the vector weighted by the next emission density in the filter recursion. -/
theorem condDistrib_state_add_one_eq_predict [Nonempty S] (t : ℕ) (s' : S) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {s'} =
        ∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s' := by
  filter_upwards [M.condDistrib_state_eq_predict t 1 s'] with ω hω
  simpa only [pow_one, M.transKernel_apply_singleton] using hω

/-! ### The normalizer as a conditional density -/

/-- The joint law of the observations up to time `t` and the observation at time `t + 1` is the
law of the observations up to time `t` composed with the emission kernel, the transition kernel
and the filtering conditional distribution at time `t`. -/
theorem jointLaw_map_obs_obs_succ [Nonempty S] (t : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (ω i).snd), (ω (t + 1)).snd)) =
      (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⊗ₘ
        (M.emitKernel ∘ₖ M.transKernel ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw) := by
  let f : (Fin (t + 1) → S × Y) × S → Fin (t + 1) → Y := fun p i ↦ (p.fst i).snd
  have hf : Measurable f := by fun_prop
  have hfg : (M.jointLaw.map fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i), (ω (t + 1)).fst)).map
      (fun p ↦ (f p, p.snd)) =
      ((M.jointLaw.map fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i), (ω (t + 1)).fst)).map f) ⊗ₘ
        (M.transKernel ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw) := by
    rw [Measure.map_map (hf.prodMk measurable_snd) (by fun_prop), Measure.map_map hf (by fun_prop)]
    simpa only [f, Function.comp_def, pow_one] using M.jointLaw_map_obs_state_add t 1
  have h := Measure.map_prodMap_compProd_comap_prodMk
    (M.jointLaw.map fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i), (ω (t + 1)).fst)) hf measurable_snd
    (M.transKernel ∘ₖ
      condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw)
    (Kernel.prodMkLeft (Fin (t + 1) → Y) M.emitKernel) hfg
  have hker : (Kernel.prodMkLeft (Fin (t + 1) → Y) M.emitKernel).comap
      (fun p ↦ (f p, p.snd)) (hf.prodMk measurable_snd) =
      M.emitKernel.comap Prod.snd measurable_snd := by
    ext p : 1
    simp [Kernel.comap_apply]
  rw [hker, ← M.jointLaw_map_prefix_obs_succ t,
    Measure.map_map (hf.prodMap measurable_id) (by fun_prop), Measure.map_map hf (by fun_prop),
    Kernel.snd_compProd_prodMkLeft] at h
  simpa only [f, Function.comp_def, Prod.map_apply, id_eq, Kernel.comp_assoc] using h

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Any nonnegative linear combination of the emission densities is supported on a measurable set on
which `M.ref` is σ-finite, so evaluating its weighted measure agrees with the set integral on every
subset `C`, measurable or not. -/
private theorem ref_withDensity_tsum_dens_apply (c : S → ℝ≥0∞) (C : Set Y) :
    M.ref.withDensity (fun v ↦ ∑' s, c s * (M.dens s v : ℝ≥0∞)) C =
      ∫⁻ v in C, ∑' s, c s * (M.dens s v : ℝ≥0∞) ∂M.ref := by
  let f : Y → ℝ≥0∞ := fun v ↦ ∑' s, c s * (M.dens s v : ℝ≥0∞)
  let A : Set Y := ⋃ s : S, {v | 0 < (M.dens s v : ℝ≥0∞)}
  have hA : MeasurableSet A := .iUnion fun s ↦
    measurableSet_lt measurable_const (M.measurable_dens s).coe_nnreal_ennreal
  have (s : S) : SigmaFinite (M.ref.restrict {v | 0 < (M.dens s v : ℝ≥0∞)}) :=
    sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top
      (M.measurable_dens s).coe_nnreal_ennreal.aemeasurable zero_lt_one (by simp [M.lintegral_dens])
  have : SigmaFinite (M.ref.restrict A) := Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite
  have hsupp : Function.support f ⊆ A := fun v hv ↦ by
    simp only [Function.mem_support, f, ne_eq, tsum_eq_zero_iff, not_forall] at hv
    obtain ⟨s, hs⟩ := hv
    exact Set.mem_iUnion.mpr ⟨s, pos_iff_ne_zero.mpr (right_ne_zero_of_mul hs)⟩
  have heq : M.ref.withDensity f = (M.ref.restrict A).withDensity f := by
    ext T hT
    rw [withDensity_apply _ hT, withDensity_apply _ hT, ← Measure.restrict_comm hA]
    exact (setLIntegral_eq_of_support_subset hsupp).symm
  rw [heq, withDensity_apply', ← Measure.restrict_comm hA]
  exact setLIntegral_eq_of_support_subset hsupp

/-- Under `M.jointLaw`, the probability of the preimage of any observation-record set `B` agrees
with the probability of `B` under the observation-record law, without assuming `B` is measurable. -/
private theorem jointLaw_preimage_obs_eq (t : ℕ) (B : Set (Fin (t + 1) → Y)) :
    M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B) =
      (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd) B := by
  let obs : (ℕ → S × Y) → Fin (t + 1) → Y := fun ω i ↦ (ω i).snd
  let pre : (ℕ → S × Y) → Fin (t + 1) → S × Y := fun ω i ↦ ω i
  refine le_antisymm (Measure.le_map_apply (Measurable.aemeasurable (by fun_prop)) B) ?_
  let A : Set (Fin (t + 1) → S × Y) := (fun w i ↦ (w i).snd) ⁻¹' B
  let U := toMeasurable (M.jointLaw.map pre) A
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  let W : Set (Fin (t + 1) → Y) :=
    ⋂ x : Fin (t + 1) → S, (fun y (i : Fin (t + 1)) ↦ (x i, y i)) ⁻¹' U
  have hW : MeasurableSet W := .iInter fun x ↦ hU.preimage (by fun_prop)
  have hBW : B ⊆ W := fun y hy ↦ mem_iInter.mpr fun x ↦ subset_toMeasurable _ _ hy
  have hWU : (fun w : Fin (t + 1) → S × Y ↦ fun i ↦ (w i).snd) ⁻¹' W ⊆ U := fun w hw ↦
    (mem_iInter.mp hw) (fun i ↦ (w i).fst)
  calc (M.jointLaw.map obs) B ≤ (M.jointLaw.map obs) W := measure_mono hBW
    _ = (M.jointLaw.map pre) ((fun w i ↦ (w i).snd) ⁻¹' W) := by
          rw [Measure.map_apply (by fun_prop) hW,
            Measure.map_apply (by fun_prop) (hW.preimage (by fun_prop))]
          rfl
    _ ≤ (M.jointLaw.map pre) U := measure_mono hWU
    _ = (M.jointLaw.map pre) A := measure_toMeasurable A
    _ = M.jointLaw (obs ⁻¹' B) := by
          rw [← tsum_measure_inter_preimage_singleton (μ := M.jointLaw.map pre)
              (a := fun w : Fin (t + 1) → S × Y ↦ (w (Fin.last t)).fst) (by fun_prop),
            ← tsum_measure_inter_preimage_singleton (μ := M.jointLaw) (measurable_pi_apply t).fst]
          refine tsum_congr fun s ↦ ?_
          rw [← Measure.restrict_apply' ((measurableSet_singleton s).preimage (by fun_prop)),
            M.jointLaw_def, ← M.markovChainLaw_pairKernel_preimage_prefix_inter M.init t s A]
          rfl

/-- Restricting `M.jointLaw` to the preimage of any observation-record set `B` agrees with
restricting it to the preimage of a measurable hull of `B` under the observation-record law. -/
private theorem jointLaw_restrict_preimage_obs_eq (t : ℕ) (B : Set (Fin (t + 1) → Y)) :
    M.jointLaw.restrict ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B) =
      M.jointLaw.restrict
        ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹'
          toMeasurable (M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd) B) := by
  let obs : (ℕ → S × Y) → Fin (t + 1) → Y := fun ω i ↦ (ω i).snd
  let E := toMeasurable (M.jointLaw.map obs) B
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hBE : B ⊆ E := subset_toMeasurable _ _
  have hmeas : M.jointLaw (obs ⁻¹' B) = M.jointLaw (obs ⁻¹' E) := by
    rw [M.jointLaw_preimage_obs_eq t B, ← measure_toMeasurable B,
      Measure.map_apply (by fun_prop) hE]
  ext T hT
  rw [Measure.restrict_apply hT, Measure.restrict_apply hT]
  have h1 : M.jointLaw (T ∩ obs ⁻¹' B) ≤ M.jointLaw (T ∩ obs ⁻¹' E) :=
    measure_mono (inter_subset_inter_right T (preimage_mono hBE))
  have h2 : M.jointLaw (Tᶜ ∩ obs ⁻¹' B) ≤ M.jointLaw (Tᶜ ∩ obs ⁻¹' E) :=
    measure_mono (inter_subset_inter_right Tᶜ (preimage_mono hBE))
  have hsum : M.jointLaw (T ∩ obs ⁻¹' B) + M.jointLaw (Tᶜ ∩ obs ⁻¹' B) =
      M.jointLaw (T ∩ obs ⁻¹' E) + M.jointLaw (Tᶜ ∩ obs ⁻¹' E) := by
    rw [inter_comm T, inter_comm Tᶜ, ← Set.sdiff_eq, inter_comm T, inter_comm Tᶜ, ← Set.sdiff_eq,
      measure_inter_add_sdiff _ hT, measure_inter_add_sdiff _ hT, hmeas]
  exact le_antisymm h1 (le_of_not_gt fun hlt ↦
    (ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt h2).ne hsum)

/-- Identifying `(M.emitKernel ∘ₖ M.transKernel ∘ₖ κ) a` with the `M.ref`-weighted measure of the
predictive density once the singleton weights of `κ a` agree with `M.filter`. -/
private theorem emitKernel_comp_transKernel_eq_withDensity {α : Type*} [MeasurableSpace α]
    (κ : Kernel α S) {a : α} {y : ℕ → Y} {t : ℕ}
    (hκ : ∀ s : S, κ a {s} = M.filter y t s) :
    (M.emitKernel ∘ₖ M.transKernel ∘ₖ κ) a =
      M.ref.withDensity fun v ↦
        ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v := by
  ext C hC
  rw [withDensity_apply _ hC, Kernel.comp_assoc, Kernel.comp_apply' _ _ _ hC, lintegral_countable']
  trans ∑' s', ∫⁻ v in C, (M.transKernel ∘ₖ κ) a {s'} * M.dens s' v ∂M.ref
  · refine tsum_congr fun s' ↦ ?_
    rw [M.emitKernel_apply' s' hC, mul_comm,
      ← lintegral_const_mul _ (M.measurable_dens s').coe_nnreal_ennreal]
  rw [← lintegral_tsum fun s' ↦
    ((M.measurable_dens s').coe_nnreal_ennreal.const_mul _).aemeasurable]
  refine setLIntegral_congr_fun hC fun v _ ↦ tsum_congr fun s' ↦ ?_
  congr 1
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton s'), lintegral_countable']
  exact tsum_congr fun s ↦ by rw [M.transKernel_apply_singleton, hκ s, mul_comm]

/-- Under the pair chain started from `M.transKernel s ⊗ₘ M.emitKernel`, the probability that the
time-`0` observation lies in any set `C` (measurable or not) is the one-step predictive integral
over `C`. -/
private theorem markovChainLaw_trans_preimage_obs_zero (s : S) (C : Set Y) :
    markovChainLaw (M.transKernel s ⊗ₘ M.emitKernel) M.pairKernel
        ((fun η : ℕ → S × Y ↦ (η 0).snd) ⁻¹' C) =
      ∑' s', M.trans s s' * ∫⁻ v in C, (M.dens s' v : ℝ≥0∞) ∂M.ref := by
  let e := (MeasurableEquiv.funUnique (Fin 1) (S × Y)).symm
  have hemit (s' : S) : M.emitKernel s' C = ∫⁻ v in C, (M.dens s' v : ℝ≥0∞) ∂M.ref := by
    classical
    simpa [M.emitKernel_apply] using
      M.ref_withDensity_tsum_dens_apply (fun r ↦ if r = s' then 1 else 0) C
  rw [← tsum_measure_inter_preimage_singleton (measurable_pi_apply 0).fst]
  refine tsum_congr fun s' ↦ ?_
  have h0 := M.markovChainLaw_pairKernel_preimage_prefix_inter (M.trans s) 0 s'
    ((fun w : Fin 1 → S × Y ↦ (w 0).snd) ⁻¹' C)
  rw [← M.transKernel_apply] at h0
  have hmap : ((markovChainLaw (M.transKernel s ⊗ₘ M.emitKernel) M.pairKernel).map
      fun η (i : Fin 1) ↦ η i) = (M.transKernel s ⊗ₘ M.emitKernel).map e := by
    conv_rhs =>
      rw [← markovChainLaw_map_eval_zero (M.transKernel s ⊗ₘ M.emitKernel) M.pairKernel]
    rw [Measure.map_map e.measurable (measurable_pi_apply 0)]
    congr 1; funext η i; simp [e, Fin.eq_zero i]
  rw [show (fun η : ℕ → S × Y ↦ (η 0).snd) ⁻¹' C =
      (fun η (i : Fin 1) ↦ η i) ⁻¹' ((fun w : Fin 1 → S × Y ↦ (w 0).snd) ⁻¹' C) from rfl,
    h0, ← hemit s', hmap,
    Measure.restrict_map e.measurable ((measurableSet_singleton s').preimage (by fun_prop)),
    MeasurableEquiv.map_apply]
  have hset1 : e ⁻¹' ((fun w : Fin 1 → S × Y ↦ (w (Fin.last 0)).fst) ⁻¹' {s'}) =
      {s'} ×ˢ Set.univ := by ext p; simp [e]
  have hset2 : e ⁻¹' ((fun w : Fin 1 → S × Y ↦ (w 0).snd) ⁻¹' C) = Set.univ ×ˢ C := by
    ext p; simp [e]
  rw [hset1, hset2, ← Measure.compProd_restrict_left _ _ (measurableSet_singleton s')]
  have hcongr : (M.transKernel s).restrict {s'} ⊗ₘ M.emitKernel =
      (M.transKernel s).restrict {s'} ⊗ₘ Kernel.const S (M.emitKernel s') :=
    Measure.compProd_congr <| (ae_restrict_mem (measurableSet_singleton s')).mono
      fun r hr ↦ by simp [Set.mem_singleton_iff.mp hr]
  rw [hcongr, Measure.compProd_const, Measure.prod_prod, Measure.restrict_apply_univ,
    M.transKernel_apply_singleton]

/-- The joint probability of any observation-record set `B` (measurable or not) and hidden state
`s` at time `t` is the integral of the time-`t` filter weight of `s` over `B`. -/
private theorem jointLaw_obs_inter_state_eq_setLIntegral_filter (t : ℕ)
    (B : Set (Fin (t + 1) → Y)) (s : S) :
    M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s}) =
      ∫⁻ ω in (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B,
        M.filter (fun i ↦ (ω i).snd) t s ∂M.jointLaw := by
  have : Nonempty S := let ⟨r, _⟩ := M.init.support_nonempty; ⟨r⟩
  let obs : (ℕ → S × Y) → Fin (t + 1) → Y := fun ω i ↦ (ω i).snd
  have hobs : Measurable obs := by fun_prop
  let E := toMeasurable (M.jointLaw.map obs) B
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hres := M.jointLaw_restrict_preimage_obs_eq t B
  change M.jointLaw (obs ⁻¹' B ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s}) =
    ∫⁻ ω in obs ⁻¹' B, M.filter (fun i ↦ (ω i).snd) t s ∂M.jointLaw
  rw [inter_comm, ← Measure.restrict_apply ((measurableSet_singleton s).preimage (by fun_prop)),
    hres, Measure.restrict_apply ((measurableSet_singleton s).preimage (by fun_prop)), inter_comm,
    ← setLIntegral_preimage_condDistrib hobs (measurable_pi_apply t).fst.aemeasurable
      (measurableSet_singleton s) hE]
  refine (setLIntegral_congr_fun_ae (hobs hE) ?_).trans (by rw [← hres])
  filter_upwards [M.condDistrib_state_ae_eq_filter t s] with ω hω _
  exact hω

/-- Without assuming that `Y` is standard Borel or that `B` and `C` are measurable, the probability
that the observations up to time `t` lie in `B` and the observation at time `t + 1` lies in `C` is
obtained by integrating the normalizer predictive density over `C` and then over `B`. -/
theorem jointLaw_obs_obs_succ_apply (t : ℕ) (B : Set (Fin (t + 1) → Y)) (C : Set Y) :
    M.jointLaw ((fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B ∩
        (fun ω ↦ (ω (t + 1)).snd) ⁻¹' C) =
      ∫⁻ ω in (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) ⁻¹' B,
        ∫⁻ v in C,
          ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v ∂M.ref
        ∂M.jointLaw := by
  let obs : (ℕ → S × Y) → Fin (t + 1) → Y := fun ω i ↦ (ω i).snd
  change M.jointLaw (obs ⁻¹' B ∩ (fun ω ↦ (ω (t + 1)).snd) ⁻¹' C) =
    ∫⁻ ω in obs ⁻¹' B, ∫⁻ v in C,
      ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v ∂M.ref
      ∂M.jointLaw
  rw [← tsum_measure_inter_preimage_singleton (μ := M.jointLaw) (measurable_pi_apply t).fst]
  have hstep : ∀ s : S,
      M.jointLaw (obs ⁻¹' B ∩ (fun ω ↦ (ω (t + 1)).snd) ⁻¹' C ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s}) =
        (∫⁻ ω in obs ⁻¹' B, M.filter (fun i ↦ (ω i).snd) t s ∂M.jointLaw) *
          ∑' s', M.trans s s' * ∫⁻ v in C, (M.dens s' v : ℝ≥0∞) ∂M.ref := fun s ↦ by
    have hset : obs ⁻¹' B ∩ (fun ω ↦ (ω (t + 1)).snd) ⁻¹' C ∩ (fun ω ↦ (ω t).fst) ⁻¹' {s} =
        (fun ω (i : Fin (t + 1)) ↦ ω i) ⁻¹' ((fun w i ↦ (w i).snd) ⁻¹' B) ∩
          (fun ω ↦ (ω t).fst) ⁻¹' {s} ∩
          (fun ω n ↦ ω (t + 1 + n)) ⁻¹' ((fun η : ℕ → S × Y ↦ (η 0).snd) ⁻¹' C) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, obs, add_zero]
      tauto
    rw [hset, M.jointLaw_def, M.markovChainLaw_pairKernel_inter_prefixSplit_apply M.init t s,
      ← M.jointLaw_def, M.markovChainLaw_trans_preimage_obs_zero s C]
    exact congrArg (· * _) (M.jointLaw_obs_inter_state_eq_setLIntegral_filter t B s)
  rw [tsum_congr fun s ↦ (hstep s).trans
      (lintegral_mul_const _ ((M.measurable_filter t s).comp (by fun_prop))).symm,
    ← lintegral_tsum fun s ↦
      (((M.measurable_filter t s).comp (by fun_prop)).mul_const _).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_tsum fun s' ↦
    ((M.measurable_dens s').coe_nnreal_ennreal.const_mul _).aemeasurable]
  simp_rw [lintegral_const_mul _ (M.measurable_dens _).coe_nnreal_ennreal,
    ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  exact tsum_congr fun s ↦ (ENNReal.tsum_mul_left).symm

/-- The conditional distribution of the observation at time `t + 1` given the observations up to
time `t` is almost surely the emission kernel composed with the transition kernel and the
filtering conditional distribution at time `t`. -/
theorem condDistrib_obs_succ_ae_eq_comp [Nonempty S] [StandardBorelSpace Y] [Nonempty Y] (t : ℕ) :
    condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (t + 1)) ↦ (ω i).snd]
        M.emitKernel ∘ₖ M.transKernel ∘ₖ
          condDistrib (fun ω ↦ (ω t).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw :=
  condDistrib_ae_eq_of_measure_eq_compProd
    (Measurable.aemeasurable (by fun_prop))
    (measurable_pi_apply (t + 1)).snd.aemeasurable
    (M.jointLaw_map_obs_obs_succ t)

/-- The conditional law of the observation at time `t + 1` given the observations up to time `t`
has density `v ↦ ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v` with respect to
`M.ref`, almost surely under the path law. -/
theorem condDistrib_obs_succ_ae_eq_withDensity [StandardBorelSpace Y] [Nonempty Y] (t : ℕ) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) =
        M.ref.withDensity fun v ↦
          ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v := by
  have : Nonempty S := let ⟨s, _⟩ := M.init.support_nonempty; ⟨s⟩
  have hcomp := ae_of_ae_map (Measurable.aemeasurable (by fun_prop))
    (M.condDistrib_obs_succ_ae_eq_comp t)
  have hfilt := ae_all_iff.mpr (M.condDistrib_state_ae_eq_filter t)
  filter_upwards [hcomp, hfilt] with ω hω hωf
  rw [hω]
  exact M.emitKernel_comp_transKernel_eq_withDensity _ hωf

/-- **The normalizer is a conditional density**: for every subset `C ⊆ Y` (measurable or not), the
conditional probability that the observation at time `t + 1` lies in `C` given the observations up
to time `t` is almost surely
`∫⁻ v in C, ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' v ∂M.ref`. -/
theorem condDistrib_obs_succ_apply_ae_eq_lintegral [StandardBorelSpace Y] [Nonempty Y]
    (t : ℕ) (C : Set Y) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) C =
        ∫⁻ v in C,
          ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v ∂M.ref := by
  filter_upwards [M.condDistrib_obs_succ_ae_eq_withDensity t] with ω hω
  rw [hω]
  exact M.ref_withDensity_tsum_dens_apply _ C

/-- Written directly in terms of `M.normalizer`, the conditional probability that the observation
at time `t + 1` lies in `C` (measurable or not) given the observations up to time `t` is the
integral over `C` of the next normalizer evaluated at the updated observation sequence. -/
theorem condDistrib_obs_succ_apply_ae_eq_lintegral_normalizer [StandardBorelSpace Y] [Nonempty Y]
    (t : ℕ) (C : Set Y) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) C =
        ∫⁻ v in C, M.normalizer (Function.update (fun i ↦ (ω i).snd) (t + 1) v) (t + 1)
          ∂M.ref := by
  filter_upwards [M.condDistrib_obs_succ_apply_ae_eq_lintegral t C] with ω hω
  rw [hω]
  refine lintegral_congr fun v ↦ ?_
  rw [normalizer_succ, Function.update_self,
    M.filter_congr (y := Function.update (fun i ↦ (ω i).snd) (t + 1) v)
      (y' := fun i ↦ (ω i).snd) fun i hi ↦
        Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hi)) _ _]

/-! ### The time-zero filter as Mathlib's posterior kernel -/

/-- The marginal law of the observation at time `0` is `M.emitKernel ∘ₘ M.init.toMeasure`. -/
theorem emitKernel_comp_init :
    M.emitKernel ∘ₘ M.init.toMeasure = M.jointLaw.map fun ω ↦ (ω 0).snd := by
  rw [← Measure.snd_compProd, ← M.jointLaw_map_eval_zero, Measure.snd,
    Measure.map_map measurable_snd (measurable_pi_apply 0)]
  rfl

/-- Mathlib's posterior kernel `(M.emitKernel)†(M.init.toMeasure)` agrees almost surely with the
conditional distribution of the initial state given the initial observation under `M.jointLaw`. -/
theorem posterior_emitKernel_ae_eq_condDistrib [Nonempty S] :
    (M.emitKernel)†(M.init.toMeasure) =ᵐ[M.emitKernel ∘ₘ M.init.toMeasure]
      condDistrib (fun ω ↦ (ω 0).fst) (fun ω ↦ (ω 0).snd) M.jointLaw := by
  refine (ae_eq_posterior_of_compProd_eq ?_).symm
  rw [M.emitKernel_comp_init,
    compProd_map_condDistrib (measurable_pi_apply 0).snd.aemeasurable
      (measurable_pi_apply 0).fst.aemeasurable,
    ← M.jointLaw_map_eval_zero, Measure.map_map measurable_swap (measurable_pi_apply 0)]
  rfl

/-- Conditioning on the single observation `ω 0` agrees almost surely with conditioning on the
length-`1` observation record `fun i : Fin 1 ↦ (ω i).snd`. -/
private theorem condDistrib_state_zero_ae_eq_comap [Nonempty S] :
    condDistrib (fun ω ↦ (ω 0).fst) (fun ω ↦ (ω 0).snd) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω ↦ (ω 0).snd]
        (condDistrib (fun ω ↦ (ω 0).fst) (fun ω (i : Fin 1) ↦ (ω i).snd) M.jointLaw).comap
          (fun v (_ : Fin 1) ↦ v) (by fun_prop) := by
  have h := (hasCondDistrib_condDistrib (P := M.jointLaw)
      (X := fun ω (i : Fin 1) ↦ (ω i).snd) (Y := fun ω ↦ (ω 0).fst)
      (Measurable.aemeasurable (by fun_prop))
      (measurable_pi_apply 0).fst.aemeasurable).measurableEquiv_comp_right
    (MeasurableEquiv.funUnique (Fin 1) Y)
  exact (hasCondDistrib_iff_condDistrib_ae_eq (measurable_pi_apply 0).snd.aemeasurable
    (measurable_pi_apply 0).fst.aemeasurable).mp h

/-- **The time-zero filter is Mathlib's posterior kernel**: for
`(M.emitKernel ∘ₘ M.init.toMeasure)`-almost every observation `v`, the posterior mass of state `s`
given `v` is `M.filter (fun _ ↦ v) 0 s`. -/
theorem posterior_emitKernel_apply_singleton [Nonempty S] (s : S) :
    ∀ᵐ v ∂(M.emitKernel ∘ₘ M.init.toMeasure),
      ((M.emitKernel)†(M.init.toMeasure)) v {s} = M.filter (fun _ ↦ v) 0 s := by
  have hpost := M.posterior_emitKernel_ae_eq_condDistrib
  rw [M.emitKernel_comp_init] at hpost ⊢
  have hfilt : ∀ᵐ v ∂(M.jointLaw.map fun ω ↦ (ω 0).snd),
      condDistrib (fun ω ↦ (ω 0).fst) (fun ω (i : Fin 1) ↦ (ω i).snd) M.jointLaw
          (fun _ ↦ v) {s} =
        M.filter (fun _ ↦ v) 0 s := by
    rw [ae_map_iff (measurable_pi_apply 0).snd.aemeasurable]
    · filter_upwards [M.condDistrib_state_ae_eq_filter 0 s] with ω hω
      have hrec : (fun i : Fin 1 ↦ (ω i).snd) = fun _ : Fin 1 ↦ (ω 0).snd := by
        ext i
        simp [Fin.eq_zero i]
      rw [hrec] at hω
      refine hω.trans (congrFun (M.filter_congr fun i hi ↦ ?_) s)
      simp [Nat.le_zero.mp hi]
    · exact measurableSet_eq_fun
        ((Kernel.measurable_coe _ (measurableSet_singleton s)).comp (by fun_prop))
        ((M.measurable_filter 0 s).comp (by fun_prop))
  filter_upwards [hpost, M.condDistrib_state_zero_ae_eq_comap, hfilt] with v hv0 hv1 hvf
  rw [hv0, hv1, Kernel.comap_apply, hvf]

/-- Measure-valued Bayes formula at time `0`: for almost every initial observation `v`, the
posterior measure `((M.emitKernel)†(M.init.toMeasure)) v` has density
`s ↦ M.dens s v / M.likelihood (fun _ ↦ v) 0` with respect to the prior `M.init.toMeasure`. -/
theorem posterior_emitKernel_ae_eq_withDensity [Nonempty S] :
    ∀ᵐ v ∂(M.emitKernel ∘ₘ M.init.toMeasure),
      ((M.emitKernel)†(M.init.toMeasure)) v =
        M.init.toMeasure.withDensity fun s ↦ (M.dens s v : ℝ≥0∞) / M.likelihood (fun _ ↦ v) 0 := by
  filter_upwards [ae_all_iff.mpr M.posterior_emitKernel_apply_singleton] with v hv
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [hv s, withDensity_apply _ (measurableSet_singleton s), lintegral_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), filter_zero,
    div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (M.init s)]

end Main

/-! ### Checks and sharpness examples -/

/-- At `k = 0`, the prediction sum collapses to the filter itself. -/
example {S Y : Type*} [MeasurableSpace Y] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : HMM S Y) (y : ℕ → Y) (t : ℕ) (s' : S) :
    ∑' s, M.filter y t s * (M.transKernel ^ 0) s {s'} = M.filter y t s' := by
  classical
  simp only [pow_zero, Kernel.one_apply, Measure.dirac_apply' _ (measurableSet_singleton s'),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero,
    tsum_ite_eq]

/-- Sharpness of the almost-sure quantifier: in the deterministic model emitting `false`, the
observation `true` has probability `0`, so the filter and predictive densities vanish at `true`
while every conditional distribution and the posterior kernel remain probability measures. Thus
none of `condDistrib_state_eq_predict`, `condDistrib_obs_succ_apply_ae_eq_lintegral`, or
`posterior_emitKernel_apply_singleton` can hold pointwise for all paths or observations. -/
example (t k : ℕ) :
    let M : HMM Unit Bool := HMM.ofPMF (PMF.pure ()) (fun _ ↦ PMF.pure ()) (fun _ ↦ PMF.pure false)
    let ω : ℕ → Unit × Bool := fun _ ↦ ((), true)
    condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
        (fun i ↦ (ω i).snd) {()} ≠
      ∑' s, M.filter (fun i ↦ (ω i).snd) t s * (M.transKernel ^ k) s {()} ∧
    condDistrib (fun ω ↦ (ω (t + 1)).snd) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
        (fun i ↦ (ω i).snd) Set.univ ≠
      ∫⁻ v in Set.univ,
        ∑' s', (∑' s, M.filter (fun i ↦ (ω i).snd) t s * M.trans s s') * M.dens s' v ∂M.ref ∧
    ((M.emitKernel)†(M.init.toMeasure)) true {()} ≠ M.filter (fun _ ↦ true) 0 () := by
  intro M ω
  have hdens : (M.dens () true : ℝ≥0∞) = 0 := by
    simp [M]
  have hlik : M.likelihood (fun i ↦ (ω i).snd) t = 0 := by
    have h0 : M.likelihood (fun i ↦ (ω i).snd) 0 = 0 := by
      simp [likelihood_def, forward_zero, ω, hdens]
    exact M.likelihood_eq_zero_of_le h0 (Nat.zero_le t)
  have hfilt : M.filter (fun i ↦ (ω i).snd) t = 0 := (M.filter_eq_zero_iff _ _).mpr (.inl hlik)
  have hfilt0 : M.filter (fun _ ↦ true) 0 () = 0 := by
    have h0 : M.likelihood (fun _ ↦ true) 0 = 0 := by
      simp [likelihood_def, forward_zero, hdens]
    exact congrFun ((M.filter_eq_zero_iff _ _).mpr (.inl h0)) ()
  have huniv : ({()} : Set Unit) = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [huniv, hfilt]
  · rw [measure_univ]; simp [hfilt]
  · simp [huniv, hfilt0]

/-- Non-σ-finite reference measure check: on `S = Unit` and `Y = ℕ → Bool` with counting measure
as reference and `dens () y = indicator {fun _ ↦ false} 1 y`, the reference measure is not
σ-finite, yet `condDistrib_state_eq_predict` still applies. -/
example (t k : ℕ) :
    ∃ M : HMM Unit (ℕ → Bool), ¬ SigmaFinite M.ref ∧
      ∀ᵐ ω ∂M.jointLaw,
        condDistrib (fun ω ↦ (ω (t + k)).fst) (fun ω (i : Fin (t + 1)) ↦ (ω i).snd) M.jointLaw
            (fun i ↦ (ω i).snd) {()} =
          ∑' s, M.filter (fun i ↦ (ω i).snd) t s * (M.transKernel ^ k) s {()} := by
  classical
  let z0 : ℕ → Bool := fun _ ↦ false
  let M : HMM Unit (ℕ → Bool) := {
    init := PMF.pure ()
    trans := fun _ ↦ PMF.pure ()
    ref := Measure.count
    dens := fun _ y ↦ if y = z0 then 1 else 0
    measurable_dens := fun _ ↦ Measurable.ite (measurableSet_singleton z0) measurable_const
      measurable_const
    lintegral_dens := fun _ ↦ by
      rw [lintegral_count, tsum_eq_single z0]
      · simp
      · intro y hy; simp [hy] }
  refine ⟨M, ?_, M.condDistrib_state_eq_predict t k ()⟩
  intro hσ
  have hcnt : Countable (ℕ → Bool) := by
    have hfin (n : ℕ) : (spanningSets (Measure.count : Measure (ℕ → Bool)) n).Finite :=
      Measure.count_apply_lt_top.mp (measure_spanningSets_lt_top _ n)
    have hcu : (Set.univ : Set (ℕ → Bool)).Countable :=
      (iUnion_spanningSets (Measure.count : Measure (ℕ → Bool))).symm ▸
        Set.countable_iUnion fun n ↦ (hfin n).countable
    exact Set.countable_univ_iff.mp hcu
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨b, hb⟩ := Function.exists_fixed_point_of_surjective f hf not
  exact Bool.not_ne_self b hb

private def exampleModelInit : PMF Bool :=
  PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞))
    (by simp only [Fintype.sum_bool, ← ENNReal.coe_add]; norm_cast; norm_num)

private def exampleModelKernel (s : Bool) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b = s then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞))
    (by
      cases s <;> simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        ← ENNReal.coe_add] <;> norm_cast <;> norm_num)

private def exampleModel : HMM Bool Bool :=
  HMM.ofPMF exampleModelInit exampleModelKernel exampleModelKernel

private theorem exampleModel_filter_values :
    let y : ℕ → Bool := fun n ↦ decide (2 ≤ n)
    exampleModel.filter y 0 false = ((3 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      exampleModel.filter y 0 true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      exampleModel.filter y 1 false = ((5 / 6 : ℝ≥0) : ℝ≥0∞) ∧
      exampleModel.filter y 1 true = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
  intro y
  have hf0f : exampleModel.forward y 0 false = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    simp only [exampleModel, exampleModelInit, exampleModelKernel, y, forward_zero, HMM.ofPMF_init,
      HMM.coe_ofPMF_dens, PMF.ofFintype_apply, show decide (2 ≤ 0) = false from rfl, ↓reduceIte,
      ← ENNReal.coe_mul]
    norm_cast; norm_num
  have hf0t : exampleModel.forward y 0 true = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
    simp only [exampleModel, exampleModelInit, exampleModelKernel, y, forward_zero, HMM.ofPMF_init,
      HMM.coe_ofPMF_dens, PMF.ofFintype_apply, show decide (2 ≤ 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_mul]
    norm_cast; norm_num
  have hl0 : exampleModel.likelihood y 0 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [likelihood_def, tsum_bool, hf0f, hf0t, ← ENNReal.coe_add]; norm_cast; norm_num
  have hf1f : exampleModel.forward y 1 false = ((15 / 64 : ℝ≥0) : ℝ≥0∞) := by
    rw [forward_succ, tsum_bool, hf0f, hf0t]
    simp only [exampleModel, exampleModelKernel, y, HMM.ofPMF_trans, HMM.coe_ofPMF_dens,
      PMF.ofFintype_apply, show decide (2 ≤ 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  have hf1t : exampleModel.forward y 1 true = ((3 / 64 : ℝ≥0) : ℝ≥0∞) := by
    rw [forward_succ, tsum_bool, hf0f, hf0t]
    simp only [exampleModel, exampleModelKernel, y, HMM.ofPMF_trans, HMM.coe_ofPMF_dens,
      PMF.ofFintype_apply, show decide (2 ≤ 1) = false from rfl, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  have hl1 : exampleModel.likelihood y 1 = ((9 / 32 : ℝ≥0) : ℝ≥0∞) := by
    rw [likelihood_def, tsum_bool, hf1f, hf1t, ← ENNReal.coe_add]; norm_cast; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [filter_def, hf0f, hl0, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num
  · rw [filter_def, hf0t, hl0, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num
  · rw [filter_def, hf1f, hl1, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num
  · rw [filter_def, hf1t, hl1, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num

/-- Concrete numerical check on the symmetric two-state model (`init = (1/2, 1/2)`,
`trans false = (3/4, 1/4)`, `trans true = (1/4, 3/4)`, same emission probabilities) along
`y = (false, false, true)`: at `t = 1` the filter is `(5/6, 1/6)`, one-step state prediction is
`2/3`, the next-observation predictive probability of `false` is `7/12`, whereas predicting from
time `0` gives `5/8 ≠ 5/6`. -/
example :
    let y : ℕ → Bool := fun n ↦ decide (2 ≤ n)
    (∑' s, exampleModel.filter y 1 s * exampleModel.trans s false) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) ∧
      (∫⁻ v in ({false} : Set Bool),
        ∑' s', (∑' s, exampleModel.filter y 1 s * exampleModel.trans s s') *
          exampleModel.dens s' v ∂exampleModel.ref) = ((7 / 12 : ℝ≥0) : ℝ≥0∞) ∧
      (∑' s, exampleModel.filter y 0 s * exampleModel.trans s false) =
        ((5 / 8 : ℝ≥0) : ℝ≥0∞) := by
  intro y
  obtain ⟨hfl0f, hfl0t, hfl1f, hfl1t⟩ := exampleModel_filter_values
  refine ⟨?_, ?_, ?_⟩
  · rw [tsum_bool, hfl1f, hfl1t]
    simp only [exampleModel, exampleModelKernel, HMM.ofPMF_trans, PMF.ofFintype_apply,
      Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  · rw [lintegral_singleton, tsum_bool]
    dsimp only [y]
    simp only [tsum_bool, hfl1f, hfl1t]
    simp only [exampleModel, exampleModelKernel, HMM.ofPMF_ref, HMM.ofPMF_trans,
      HMM.coe_ofPMF_dens, Measure.count_singleton, mul_one, PMF.ofFintype_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num
  · rw [tsum_bool, hfl0f, hfl0t]
    simp only [exampleModel, exampleModelKernel, HMM.ofPMF_trans, PMF.ofFintype_apply,
      Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    norm_cast; norm_num

end TauCeti.HMM
