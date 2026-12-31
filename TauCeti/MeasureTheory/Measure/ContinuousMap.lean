/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Topology.CompactOpen
import Mathlib.Data.Finset.Sort
import TauCeti.MeasureTheory.Constructions.Projective
import TauCeti.MeasureTheory.Measure.Comap

/-!
# Laws on spaces of continuous maps

A random path in `C(T, E)` which, at each time of a countable dense set, almost surely lies in a
closed set `F`, almost surely lies in `F` at all times. When `F` is the range of a closed embedding
`g : C(X, E)`, the law of the path is therefore the image of a law on `C(T, X)` under
postcomposition with `g`.

When `T` is second-countable and locally compact and `E` is second-countable and regular
with its Borel measurable structure, finite Borel laws on `C(T, E)`, or on the fixed-basepoint
subspace `BasedMap`, are uniquely determined by their finite-dimensional laws, and already by
those at the times of any dense set.

## Main results

* `TauCeti.ae_forall_apply_mem_of_dense`: a random continuous path which almost surely lies in
  a closed set at each time of a countable dense set almost surely lies in it at all times.
* `TauCeti.ae_mem_range_postcomp_of_dense`: if the closed set is the range of a closed embedding
  `g`, the law is concentrated on the range of postcomposition with `g`.
* `TauCeti.map_comap_postcomp_of_dense`: such a law is the pushforward of its pullback along
  postcomposition with `g`.
* `TauCeti.isProbabilityMeasure_comap_postcomp_of_dense`: the pullback of such a probability law
  is a probability law.
* `TauCeti.continuousMap_measure_ext_of_dense`: finite-dimensional laws at the times of a dense
  set determine a finite Borel law on continuous maps.
* `TauCeti.continuousMap_measure_ext_of_dense_of_strictMono`: over a linear order, the marginals at
  increasing times of a dense set suffice.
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

/-- A random continuous path `e` which, at each time of a countable dense set `D`, almost surely
lies in a closed set `F`, almost surely lies in `F` at all times. No measurability of `e` is
needed. -/
theorem ae_forall_apply_mem_of_dense {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → C(T, E)} (hDc : D.Countable) (hDd : Dense D) {F : Set E} (hF : IsClosed F)
    (h : ∀ t ∈ D, ∀ᵐ ω ∂P, e ω t ∈ F) : ∀ᵐ ω ∂P, ∀ t, e ω t ∈ F := by
  filter_upwards [(ae_ball_iff hDc).2 h] with ω hω t
  exact hDd.denseRange_subtypeVal.induction_on t (hF.preimage (e ω).continuous) fun s ↦
    hω s s.property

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
      MeasurableSpace.comap r MeasurableSpace.pi :=
    hD.continuousMap_measurableSpace_eq_comap
  -- Both restricted laws are projective limits of the finite-dimensional laws of `ν` at
  -- the finite sets of times inside `D`.
  let P : ∀ J : Finset T, Measure (J → E) := fun J ↦
    ν.map fun γ : C(T, E) ↦ J.restrict (γ : T → E)
  have hlim (ρ : Measure C(T, E)) (hρ : ∀ J : Finset T, ↑J ⊆ D →
      ρ.map (fun γ : C(T, E) ↦ J.restrict (γ : T → E)) = P J) :
      IsProjectiveLimit (ρ.map r)
        ((⟨Subtype.val, Subtype.val_injective⟩ : D ↪ T).reindexFamily (X := fun _ ↦ E) P) := by
    refine (Set.isProjectiveLimit_reindexFamily_iff (X := fun _ ↦ E) D P (ρ.map r)).2
      fun J hJ ↦ ?_
    rw [Measure.map_map (by fun_prop) hr]
    exact hρ J hJ
  -- Instance search cannot recover the constant fiber `fun _ ↦ E`, so supply finiteness.
  have := Function.Embedding.reindexFamily.instIsFiniteMeasure
    (X := fun _ ↦ E) (⟨Subtype.val, Subtype.val_injective⟩ : D ↪ T) P
  exact Measure.map_injective_of_comap hm ((hlim μ h).unique (hlim ν fun _ _ ↦ rfl))

/-- A Borel law on continuous paths over a linear order agrees with a finite law if their marginals
at increasing times `t 0 < ⋯ < t (n - 1)` of a dense set `D` agree. For `n = 0` this is the equality
of the total masses. -/
theorem continuousMap_measure_ext_of_dense_of_strictMono [LinearOrder T]
    [SecondCountableTopology T] [LocallyCompactSpace T]
    [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E]
    (hD : Dense D) {μ ν : Measure C(T, E)} [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin n → T), StrictMono t → (∀ i, t i ∈ D) →
      μ.map (fun γ i ↦ γ (t i)) = ν.map (fun γ i ↦ γ (t i))) : μ = ν := by
  refine continuousMap_measure_ext_of_dense hD fun J hJ ↦ ?_
  -- List the times of `J` in increasing order.
  let t := J.orderEmbOfFin rfl
  have hres (ρ : Measure C(T, E)) : ρ.map (fun γ : C(T, E) ↦ J.restrict (γ : T → E)) =
      (ρ.map fun γ i ↦ γ (t i)).map fun u j ↦ u ((J.orderIsoOfFin rfl).symm j) := by
    rw [Measure.map_map (by fun_prop) (.of_eval fun i ↦ ContinuousMap.measurable_eval _)]
    congr 1
    ext γ j
    simp [t, ← Finset.coe_orderIsoOfFin_apply]
  rw [hres, hres, h _ t t.strictMono fun i ↦ hJ (J.orderEmbOfFin_mem rfl i)]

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
