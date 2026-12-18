/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Compactness of randomizations

Markov kernels from a measurable space `X` to `[0, 1]` form a compact set for the topology of
convergence of their action on a dominated countable family of laws. Precisely, let the laws
`P θ`, for countably many parameters `θ`, have `[0, 1]`-valued densities `u · θ` with respect to
one finite measure `μ`. If Markov kernels `κ n` carry every `P θ` to laws converging weakly to
finite measures `ν θ`, then one Markov kernel carries `P θ` to `ν θ` for every `θ`.

The joint laws of the vector of densities and the randomized value live on the compact metrizable
space `[0, 1]^Θ × [0, 1]`, so they converge weakly along an ultrafilter, with the same first
marginal. In the limit, the conditional law of the second coordinate given the first, composed
with the vector of densities, is the kernel.

## Main results

* `TauCeti.exists_tendsto_and_fst_eq`: finite measures on `[0, 1]^Θ × [0, 1]` with a constant first
  marginal converge weakly along an ultrafilter to a measure with the same first marginal.
* `TauCeti.exists_comp_eq_of_tendsto`: compactness of randomizations for a dominated countable
  family of laws.

This is the limit step in the proof of Blackwell's comparison theorem,
`TauCeti.isMoreInformative_iff_isGarbling`. The passage to the limit through the vector of
densities is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
`CKSD/Inference/Blackwell`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- Integrating a function of the second coordinate against the second marginal of a measure
weighted by a `[0, 1]`-valued function of the first coordinate. -/
private theorem integral_snd_withDensity {A : Type*} [MeasurableSpace A]
    (m : Measure (A × unitInterval)) {g : A → unitInterval} (hg : Measurable g)
    (f : unitInterval →ᵇ ℝ) :
    ∫ y, f y ∂(m.withDensity fun p ↦ ENNReal.ofReal (g p.1)).snd =
      ∫ p, (g p.1 : ℝ) * f p.2 ∂m := by
  rw [Measure.snd, integral_map measurable_snd.aemeasurable
    f.continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (unitInterval.nonneg (g _)), smul_eq_mul]

/-- Weighting a finite measure by a `[0, 1]`-valued function gives a finite measure. -/
private theorem isFiniteMeasure_withDensity_unitInterval {A : Type*} [MeasurableSpace A]
    (m : Measure A) [IsFiniteMeasure m] (g : A → unitInterval) :
    IsFiniteMeasure (m.withDensity fun a ↦ ENNReal.ofReal (g a)) :=
  isFiniteMeasure_withDensity <| ne_top_of_le_ne_top (measure_ne_top m univ) <|
    (lintegral_mono fun a ↦ ENNReal.ofReal_le_one.2 (unitInterval.le_one (g a))).trans_eq
      lintegral_one

/-- A sequence of finite measures on `[0, 1]^Θ × [0, 1]`, for a countable set `Θ`, with constant
first marginal converges weakly along an ultrafilter to a measure with the same first marginal. -/
theorem exists_tendsto_and_fst_eq {Θ : Type*} [Countable Θ] {m : Measure (Θ → unitInterval)}
    {R : ℕ → Measure ((Θ → unitInterval) × unitInterval)}
    [∀ n, IsFiniteMeasure (R n)] (hR : ∀ n, (R n).fst = m) :
    ∃ ρ : Measure ((Θ → unitInterval) × unitInterval), IsFiniteMeasure ρ ∧ ρ.fst = m ∧
      ∀ F : (Θ → unitInterval) × unitInterval →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ z, F z ∂R n) (hyperfilter ℕ) (𝓝 (∫ z, F z ∂ρ)) := by
  have : IsFiniteMeasure m := hR 0 ▸ inferInstance
  let R' (n : ℕ) : FiniteMeasure ((Θ → unitInterval) × unitInterval) := ⟨R n, inferInstance⟩
  obtain ⟨ρ, -, hρ⟩ : ∃ ρ ∈ {ν : FiniteMeasure ((Θ → unitInterval) × unitInterval) |
      ν.mass = (m univ).toNNReal}, Tendsto R' (hyperfilter ℕ) (𝓝 ρ) := by
    refine (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace _ _).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map R') (Ultrafilter.mem_map.2 (univ_mem' fun n ↦ ?_))
    rw [mem_preimage, mem_ofPred_eq, ← hR n, Measure.fst_univ, FiniteMeasure.mass,
      FiniteMeasure.mk_apply]
  have hlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hρ
  refine ⟨ρ, inferInstance, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_, hlim⟩
  let F : (Θ → unitInterval) × unitInterval →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
  have hF (ν : Measure ((Θ → unitInterval) × unitInterval)) : ∫ z, f z ∂ν.fst = ∫ p, F p ∂ν :=
    integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable
  refine tendsto_nhds_unique (hF ρ ▸ hlim F) ?_
  simp only [R', FiniteMeasure.toMeasure_mk, ← hF, hR]
  exact tendsto_const_nhds

/-- **Compactness of randomizations.** Let the laws `P θ`, for countably many parameters, have
`[0, 1]`-valued densities `u · θ` with respect to one finite measure `μ`. If Markov kernels `κ n`
from `X` to `[0, 1]` carry `P θ` to laws converging weakly to a finite measure `ν θ`, for every
`θ`, then one Markov kernel carries `P θ` to `ν θ` for every `θ`. -/
theorem exists_comp_eq_of_tendsto {Θ X : Type*} [Countable Θ] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Θ → Measure X} {u : X → Θ → unitInterval}
    (hu : Measurable u) (hP : ∀ θ, P θ = μ.withDensity fun x ↦ ENNReal.ofReal (u x θ))
    {κ : ℕ → Kernel X unitInterval} [∀ n, IsMarkovKernel (κ n)] {ν : Θ → Measure unitInterval}
    [∀ θ, IsFiniteMeasure (ν θ)] (hlim : ∀ θ, ∀ f : unitInterval →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ y, f y ∂(κ n ∘ₘ P θ)) atTop (𝓝 (∫ y, f y ∂ν θ))) :
    ∃ K : Kernel X unitInterval, IsMarkovKernel K ∧ ∀ θ, K ∘ₘ P θ = ν θ := by
  have huE : Measurable fun p : X × unitInterval ↦ (u p.1, p.2) := by fun_prop
  have hz (θ : Θ) : Measurable fun z : Θ → unitInterval ↦ z θ := measurable_pi_apply θ
  -- The joint laws of the likelihood vector and the randomized value have a cluster point `ρ`.
  let R (n : ℕ) : Measure ((Θ → unitInterval) × unitInterval) := (μ ⊗ₘ κ n).map fun p ↦ (u p.1, p.2)
  have hfst (n : ℕ) : (R n).fst = μ.map u := by
    refine (Measure.fst_map_prodMk (hu.comp measurable_fst) measurable_snd).trans ?_
    rw [← Measure.map_map hu measurable_fst, ← Measure.fst, Measure.fst_compProd]
  obtain ⟨ρ, hρfin, hρfst, hρ⟩ := exists_tendsto_and_fst_eq hfst
  have hPfin (θ : Θ) : IsFiniteMeasure (P θ) :=
    hP θ ▸ isFiniteMeasure_withDensity_unitInterval μ fun x ↦ u x θ
  -- The weighted second marginals of `ρ` are the limit laws.
  have hρsnd (θ : Θ) :
      (ρ.withDensity fun p ↦ ENNReal.ofReal (p.1 θ)).snd = ν θ := by
    have := isFiniteMeasure_withDensity_unitInterval ρ fun p ↦ p.1 θ
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let F : (Θ → unitInterval) × unitInterval →ᵇ ℝ :=
      .mkOfCompact ⟨fun p ↦ (p.1 θ : ℝ) * f p.2, by fun_prop⟩
    rw [integral_snd_withDensity _ (hz θ)]
    refine tendsto_nhds_unique (hρ F)
      (((hlim θ f).mono_left Nat.hyperfilter_le_atTop).congr fun n ↦ ?_)
    rw [← Measure.snd_compProd, hP, Measure.withDensity_compProd (by fun_prop),
      integral_snd_withDensity (μ ⊗ₘ κ n) (g := fun x ↦ u x θ) (by fun_prop)]
    exact (integral_map huE.aemeasurable F.continuous.measurable.aestronglyMeasurable).symm
  refine ⟨ρ.condKernel.comap u hu, inferInstance, fun θ ↦ ?_⟩
  have hmap : (P θ).map u = ρ.fst.withDensity fun z ↦ ENNReal.ofReal (z θ) := by
    rw [hP, hρfst]
    exact Measure.map_withDensity_comp (g := fun z : Θ → unitInterval ↦ ENNReal.ofReal (z θ))
      hu.aemeasurable (hz θ).subtypeVal.ennreal_ofReal.aemeasurable
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map hu, hmap, ← Measure.snd_compProd,
    Measure.withDensity_compProd (by fun_prop), Measure.disintegrate, hρsnd]

end TauCeti
