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
# Weak limits of randomizations

Weak limits of the laws of randomizations of a dominated countable family are again attained by
a randomization. Let the target `Y` be a compact metrizable space and let the laws
`P θ`, for countably many parameters `θ`, have `[0, 1]`-valued densities `u · θ` with respect to
one finite measure `μ`. If Markov kernels `κ n` carry every `P θ` to laws converging weakly to
finite measures `ν θ`, then one Markov kernel carries `P θ` to `ν θ` for every `θ`.

The joint laws of the vector of densities and the randomized value live on the compact metrizable
space `[0, 1]^Θ × Y`, so they converge weakly along an ultrafilter, with the same first
marginal. In the limit, the conditional law of the second coordinate given the first, composed
with the vector of densities, is the kernel.

## Main results

* `TauCeti.exists_tendsto_and_fst_eq`: finite measures on a compact metrizable product with a fixed
  first marginal converge weakly along an ultrafilter to a measure with the same first marginal.
* `TauCeti.exists_comp_eq_of_tendsto`: one kernel realizes all the limiting laws.

This is the limit step in the proof of Blackwell's comparison theorem,
`TauCeti.isMoreInformative_iff_isGarbling`. The passage to the limit through the vector of
densities is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
`CKSD/Inference/Blackwell`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter BoundedContinuousFunction TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- Finite measures on a compact metrizable product with fixed first marginal converge weakly
along any ultrafilter to a measure with the same first marginal. -/
theorem exists_tendsto_and_fst_eq {A B ι : Type*}
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    {m : Measure A} {R : ι → Measure (A × B)} [∀ n, IsFiniteMeasure (R n)]
    (U : Ultrafilter ι) (hR : ∀ n, (R n).fst = m) :
    ∃ ρ : Measure (A × B), IsFiniteMeasure ρ ∧ ρ.fst = m ∧
      ∀ F : A × B →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ z, F z ∂R n) U (𝓝 (∫ z, F z ∂ρ)) := by
  obtain ⟨i⟩ := Filter.nonempty_of_neBot (U : Filter ι)
  have : IsFiniteMeasure m := hR i ▸ inferInstance
  let R' (n : ι) : FiniteMeasure (A × B) := ⟨R n, inferInstance⟩
  obtain ⟨ρ, -, hρ⟩ : ∃ ρ ∈ {ν : FiniteMeasure (A × B) |
      ν.mass = (m univ).toNNReal}, Tendsto R' U (𝓝 ρ) := by
    refine (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace _ _).ultrafilter_le_nhds'
      (U.map R') (Ultrafilter.mem_map.2 (univ_mem' fun n ↦ ?_))
    rw [mem_preimage, mem_ofPred_eq, ← hR n, Measure.fst_univ, FiniteMeasure.mass,
      FiniteMeasure.mk_apply]
  have hlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hρ
  refine ⟨ρ, inferInstance, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_, hlim⟩
  let F : A × B →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
  have hF (ν : Measure (A × B)) : ∫ z, f z ∂ν.fst = ∫ p, F p ∂ν := by
    rw [Measure.fst, integral_map measurable_fst.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    simp only [F, compContinuous_apply, ContinuousMap.coe_mk]
  refine tendsto_nhds_unique (hF ρ ▸ hlim F) ?_
  simp only [R', FiniteMeasure.toMeasure_mk, ← hF, hR]
  exact tendsto_const_nhds

/-- **Weak limits of randomizations are randomizations.** Let countably many laws `P θ` have
`[0, 1]`-valued densities `u · θ` with respect to one finite measure `μ`. If Markov kernels `κ n`
into a compact metrizable space `Y` carry `P θ` to laws converging weakly to a finite measure `ν θ`,
for every `θ`, then one Markov kernel carries `P θ` to `ν θ` for every `θ`. -/
theorem exists_comp_eq_of_tendsto {Θ X Y ι : Type*} [Countable Θ] [MeasurableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} [l.NeBot] {μ : Measure X} [IsFiniteMeasure μ]
    {P : Θ → Measure X} {u : X → Θ → unitInterval}
    (hu : Measurable u) (hP : ∀ θ, P θ = μ.withDensity fun x ↦ ENNReal.ofReal (u x θ))
    {κ : ι → Kernel X Y} [∀ n, IsMarkovKernel (κ n)] {ν : Θ → Measure Y}
    [∀ θ, IsFiniteMeasure (ν θ)] (hlim : ∀ θ, ∀ f : Y →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ y, f y ∂(κ n ∘ₘ P θ)) l (𝓝 (∫ y, f y ∂ν θ))) :
    ∃ K : Kernel X Y, IsMarkovKernel K ∧ ∀ θ, K ∘ₘ P θ = ν θ := by
  rcases isEmpty_or_nonempty Y with h | h
  · obtain ⟨i⟩ := Filter.nonempty_of_neBot l
    exact ⟨κ i, inferInstance, fun _ ↦ Subsingleton.elim _ _⟩
  have huE : Measurable fun p : X × Y ↦ (u p.1, p.2) := by fun_prop
  have hz (θ : Θ) : Measurable fun z : Θ → unitInterval ↦ z θ := measurable_pi_apply θ
  -- The joint laws of the likelihood vector and the randomized value have a cluster point `ρ`.
  let R (n : ι) : Measure ((Θ → unitInterval) × Y) := (μ ⊗ₘ κ n).map fun p ↦ (u p.1, p.2)
  have hfst (n : ι) : (R n).fst = μ.map u := by
    refine (Measure.fst_map_prodMk (hu.comp measurable_fst) measurable_snd).trans ?_
    rw [← Measure.map_map hu measurable_fst, ← Measure.fst, Measure.fst_compProd]
  obtain ⟨ρ, hρfin, hρfst, hρ⟩ := exists_tendsto_and_fst_eq (Ultrafilter.of l) hfst
  have hPfin (θ : Θ) : IsFiniteMeasure (P θ) :=
    hP θ ▸ isFiniteMeasure_withDensity_unitInterval μ fun x ↦ u x θ
  -- The weighted second marginals of `ρ` are the limit laws.
  have hρsnd (θ : Θ) :
      (ρ.withDensity fun p ↦ ENNReal.ofReal (p.1 θ)).snd = ν θ := by
    have := isFiniteMeasure_withDensity_unitInterval ρ fun p ↦ p.1 θ
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let F : (Θ → unitInterval) × Y →ᵇ ℝ :=
      .mkOfCompact ⟨fun p ↦ (p.1 θ : ℝ) * f p.2, by fun_prop⟩
    have hFapp (p) : F p = (p.1 θ : ℝ) * f p.2 := mkOfCompact_apply _ _
    rw [integral_snd_withDensity ρ (hz θ).subtypeVal (fun z ↦ unitInterval.nonneg (z θ))
      f.continuous.stronglyMeasurable]
    simp only [← hFapp]
    refine tendsto_nhds_unique (hρ F)
      (((hlim θ f).mono_left (Ultrafilter.of_le l)).congr fun n ↦ ?_)
    rw [← Measure.snd_compProd, hP, Measure.withDensity_compProd (by fun_prop),
      integral_snd_withDensity (μ ⊗ₘ κ n) (g := fun x ↦ u x θ) (by fun_prop)
        (fun x ↦ unitInterval.nonneg (u x θ)) f.continuous.stronglyMeasurable,
      integral_map huE.aemeasurable F.continuous.measurable.aestronglyMeasurable]
    simp only [hFapp]
  let := metrizableSpaceMetric Y
  refine ⟨ρ.condKernel.comap u hu, inferInstance, fun θ ↦ ?_⟩
  have hmap : (P θ).map u = ρ.fst.withDensity fun z ↦ ENNReal.ofReal (z θ) := by
    rw [hP, hρfst]
    exact Measure.map_withDensity_comp (g := fun z : Θ → unitInterval ↦ ENNReal.ofReal (z θ))
      hu.aemeasurable (hz θ).subtypeVal.ennreal_ofReal.aemeasurable
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map hu, hmap, ← Measure.snd_compProd,
    Measure.withDensity_compProd (by fun_prop), Measure.disintegrate, hρsnd]

end TauCeti
