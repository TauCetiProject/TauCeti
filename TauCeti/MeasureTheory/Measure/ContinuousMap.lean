/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Topology.CompactOpen
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Laws on spaces of continuous maps

A law on the path space `C(T, E)` whose time marginals at the times of a countable dense set are
concentrated on a closed set `F` is concentrated on the paths with values in `F` at all times.
When `F` is the range of a closed embedding `g : C(X, E)`, the law is therefore the image of a law
on `C(T, X)` under postcomposition with `g`.

When `T` is second-countable and locally compact and `E` is second-countable and regular
with its Borel measurable structure, finite Borel laws on `C(T, E)`, or on the fixed-basepoint
subspace `BasedMap`, are uniquely determined by their finite-dimensional laws, and already by
those at the times of any dense set.

## Main results

* `TauCeti.ae_forall_apply_mem_of_dense`: a law on continuous paths whose time marginals at the
  times of a countable dense set are concentrated on a closed set is concentrated on the paths
  with values in that set.
* `TauCeti.ae_mem_range_postcomp_of_dense`: if the closed set is the range of a closed embedding
  `g`, the law is concentrated on the range of postcomposition with `g`.
* `TauCeti.map_comap_postcomp_of_dense`: such a law is the pushforward of its pullback along
  postcomposition with `g`.
* `TauCeti.isProbabilityMeasure_comap_postcomp_of_dense`: the pullback of such a probability law
  is a probability law.
* `TauCeti.continuousMap_measure_ext_of_dense`: finite-dimensional laws at the times of a dense
  set determine a finite Borel law on continuous maps.
* `TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq`: finite-dimensional
  laws determine a finite Borel law on continuous maps.
* `TauCeti.basedMap_measure_ext_of_forall_finset_map_restrict_eq`: the corresponding
  uniqueness criterion for based continuous maps.

## References

* Mathlib's `IsProjectiveLimit.unique`: uniqueness of finite-dimensional projective limits.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti

variable {T X E : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace E]
  {D : Set T}

/-- A law on paths `C(T, E)` whose time marginals at the times of a countable dense set `D` are
concentrated on a closed set `F` is concentrated on the paths with values in `F` at all times. -/
theorem ae_forall_apply_mem_of_dense [MeasurableSpace C(T, E)] {η : Measure C(T, E)}
    (hDc : D.Countable) (hDd : Dense D) {F : Set E} (hF : IsClosed F)
    (h : ∀ t ∈ D, ∀ᵐ γ ∂η, γ t ∈ F) : ∀ᵐ γ ∂η, ∀ t, γ t ∈ F := by
  filter_upwards [(ae_ball_iff hDc).2 h] with γ hγ t
  exact hDd.denseRange_subtypeVal.induction_on t (hF.preimage γ.continuous) fun s ↦ hγ s s.property

/-- A law on paths `C(T, E)` that is concentrated, at the times of a countable dense set `D`, on
the range of a closed embedding `g : C(X, E)` is concentrated on the paths obtained by
postcomposing a path in `X` with `g`. -/
theorem ae_mem_range_postcomp_of_dense [MeasurableSpace C(T, E)] {η : Measure C(T, E)}
    {g : C(X, E)} (hg : IsClosedEmbedding g) (hDc : D.Countable) (hDd : Dense D)
    (hD : ∀ t ∈ D, ∀ᵐ γ ∂η, γ t ∈ range g) :
    ∀ᵐ γ ∂η, γ ∈ range (g.comp : C(T, X) → C(T, E)) := by
  rw [ContinuousMap.range_postcomp g hg.isInducing]
  exact ae_forall_apply_mem_of_dense hDc hDd hg.isClosed_range hD

/-- A law on paths `C(T, E)` that is concentrated, at the times of a countable dense set `D`, on
the range of a closed embedding `g : C(X, E)` is the pushforward of its pullback along
postcomposition by `g`. -/
theorem map_comap_postcomp_of_dense {g : C(X, E)} (hg : IsClosedEmbedding g)
    (η : Measure C(T, E)) (hDc : D.Countable) (hDd : Dense D)
    (hD : ∀ t ∈ D, ∀ᵐ γ ∂η, γ t ∈ range g) :
    (η.comap (g.comp : C(T, X) → C(T, E))).map g.comp = η := by
  rw [(ContinuousMap.isClosedEmbedding_postcomp g hg).measurableEmbedding.map_comap,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_range_postcomp_of_dense hg hDc hDd hD)]

/-- Pulling a probability law on `C(T, E)` back along postcomposition by a closed embedding
`g : C(X, E)` gives a probability law, provided the original law is concentrated on the range of
`g` at the times of a countable dense set. -/
theorem isProbabilityMeasure_comap_postcomp_of_dense {g : C(X, E)} (hg : IsClosedEmbedding g)
    (η : Measure C(T, E)) [IsProbabilityMeasure η] (hDc : D.Countable) (hDd : Dense D)
    (hD : ∀ t ∈ D, ∀ᵐ γ ∂η, γ t ∈ range g) :
    IsProbabilityMeasure (η.comap (g.comp : C(T, X) → C(T, E))) :=
  (ContinuousMap.isClosedEmbedding_postcomp g hg).measurableEmbedding.isProbabilityMeasure_comap
    (ae_mem_range_postcomp_of_dense hg hDc hDd hD)

/-- A Borel law on continuous paths agrees with a finite law if their finite-dimensional
laws at the finite sets of times inside a dense set `D` agree. The empty marginal already forces
equality of total masses. The topology on the path space is compact-open, not the pointwise
topology. Evaluations at the times of `D` generate the Borel σ-algebra, since the evaluation at
any other time is a pointwise limit of evaluations at times of `D`. -/
theorem continuousMap_measure_ext_of_dense
    [SecondCountableTopology T] [LocallyCompactSpace T]
    [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E]
    (hD : Dense D) {μ ν : Measure C(T, E)} [IsFiniteMeasure ν]
    (h : ∀ J : Finset T, ↑J ⊆ D →
      μ.map (fun γ : C(T, E) ↦ J.restrict (γ : T → E)) =
        ν.map (fun γ : C(T, E) ↦ J.restrict (γ : T → E))) : μ = ν := by
  -- `r` restricts a path to the times of `D`.
  set r : C(T, E) → D → E := fun γ d ↦ γ d
  have hr : Measurable r := Measurable.of_eval fun d ↦ ContinuousMap.measurable_eval _
  have hm : ContinuousMap.measurableSpace (X := T) (Y := E) =
      MeasurableSpace.comap r MeasurableSpace.pi := by
    refine le_antisymm ?_ hr.comap_le
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun x ↦ measurable_iff_comap_le.1 ?_
    obtain ⟨u, huD, hux⟩ := mem_closure_iff_seq_limit.1 (hD x)
    refine @measurable_of_tendsto_metrizable C(T, E) E (MeasurableSpace.comap r MeasurableSpace.pi)
      _ _ _ _ (fun n γ ↦ γ (u n)) _ (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun γ ↦ (γ.continuous.tendsto x).comp hux)
    exact (measurable_pi_apply (⟨u n, huD n⟩ : D)).comp (comap_measurable r)
  -- The laws of the restrictions to `D` have the same finite-dimensional laws.
  have hJ : ∀ J : Finset D,
      μ.map (fun γ : C(T, E) ↦ J.restrict (fun d : D ↦ γ d)) =
        ν.map (fun γ : C(T, E) ↦ J.restrict (fun d : D ↦ γ d)) := by
    intro J
    let J' : Finset T := J.map (Function.Embedding.subtype _)
    have hJ' : ↑J' ⊆ D := by
      intro x hx
      obtain ⟨d, -, rfl⟩ := Finset.mem_map.1 hx
      exact d.property
    let e : (J' → E) → (J → E) := fun f j ↦ f ⟨j.val.val, Finset.mem_map_of_mem _ j.property⟩
    have he : Measurable e := Measurable.of_eval fun j ↦ measurable_pi_apply _
    have hc : (fun γ : C(T, E) ↦ J.restrict (fun d : D ↦ γ d)) =
        e ∘ fun γ : C(T, E) ↦ J'.restrict (γ : T → E) := rfl
    have hres : Measurable fun γ : C(T, E) ↦ J'.restrict (γ : T → E) :=
      (Finset.measurable_restrict _).comp ContinuousMap.measurable_coeFun
    rw [hc, ← Measure.map_map he hres, h J' hJ', Measure.map_map he hres]
  have hμ := ProbabilityTheory.isProjectiveLimit_map (P := μ) (X := fun (d : D) γ ↦ γ d)
    hr.aemeasurable
  have hν := ProbabilityTheory.isProjectiveLimit_map (P := ν) (X := fun (d : D) γ ↦ γ d)
    hr.aemeasurable
  simp_rw [hJ] at hμ
  have heq := hμ.unique hν
  ext A hA
  rw [hm, MeasurableSpace.measurableSet_comap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply hr hB, ← Measure.map_apply hr hB]
  exact congrArg (fun ρ ↦ ρ B) heq

/-- A Borel law on continuous paths agrees with a finite law if their finite-dimensional
laws agree. The empty marginal already forces equality of total masses. The topology on
the path space is compact-open, not the pointwise topology. -/
theorem continuousMap_measure_ext_of_forall_finset_map_restrict_eq
    [SecondCountableTopology T] [LocallyCompactSpace T]
    [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure C(T, E)} [IsFiniteMeasure ν]
    (h : ∀ I : Finset T,
      μ.map (fun γ : C(T, E) ↦ I.restrict (γ : T → E)) =
        ν.map (fun γ : C(T, E) ↦ I.restrict (γ : T → E))) : μ = ν :=
  continuousMap_measure_ext_of_dense dense_univ fun I _ ↦ h I

/-- A law on based continuous paths agrees with a finite law if their finite-dimensional
laws agree, including the empty set of observation times. -/
theorem basedMap_measure_ext_of_forall_finset_map_restrict_eq
    [SecondCountableTopology T] [LocallyCompactSpace T]
    [SecondCountableTopology E] [RegularSpace E]
    [MeasurableSpace E] [BorelSpace E] {t₀ : T} {x₀ : E}
    {ν ρ : Measure (BasedMap T E t₀ x₀)} [IsFiniteMeasure ρ]
    (h : ∀ I : Finset T,
      ν.map (fun γ ↦ I.restrict (γ.val : T → E)) =
        ρ.map (fun γ ↦ I.restrict (γ.val : T → E))) : ν = ρ := by
  have heq : ν.map Subtype.val = ρ.map Subtype.val := by
    apply continuousMap_measure_ext_of_forall_finset_map_restrict_eq
    intro I
    simpa only [Measure.map_map (ContinuousMap.measurable_finsetRestrict I) measurable_subtypeVal,
      Function.comp_def] using h I
  ext A hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtypeVal hB,
    ← Measure.map_apply measurable_subtypeVal hB, heq]

end TauCeti
