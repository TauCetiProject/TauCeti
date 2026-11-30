/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic

/-!
# Measure entropy of factors and of isomorphic systems

Let `π` be a factor map from `T` on `(X, μ)` to `S` on `(Y, ν)` (`TauCeti.IsFactorMap`). A label
`a` on `Y` pulls back to the label `a ∘ π` on `X`, whose itineraries under `T` are almost
everywhere the pullbacks of the itineraries of `a` under `S`. Since `π` preserves the measures,
the two labels have the same itinerary entropies and the same entropy rate, so the factor has
at most the entropy of the extension. Isomorphic systems mod 0 are factors of each other, so
they have the same entropy.

## Main results

* `TauCeti.IsFactorMap.partitionEntropyRate_comp`: `h_μ(T, a ∘ π) = h_ν(S, a)`.
* `TauCeti.IsFactorMap.measureEntropy_le`: a factor has at most the entropy of the extension,
  `h_ν(S) ≤ h_μ(T)`.
* `TauCeti.IsIsomorphicModNull.measureEntropy_eq`: the measure entropy is invariant under
  isomorphism mod 0; in particular (`TauCeti.measureEntropy_eq_of_measurableEquiv`) under
  conjugacy by a measure-preserving measurable equivalence.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Problem 4.3, p. 130.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

namespace TauCeti

variable {X Y ι : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y} {π : X → Y}

namespace IsFactorMap

/-- The itineraries under `T` of the pulled-back label `a ∘ π` are almost everywhere the
pullbacks of the itineraries of `a` under `S`. -/
theorem iteratedPartitionLabel_comp_ae_eq (h : IsFactorMap π T S μ ν)
    (hT : QuasiMeasurePreserving T μ μ) (a : Y → ι) (n : ℕ) :
    iteratedPartitionLabel T (a ∘ π) n =ᵐ[μ] iteratedPartitionLabel S a n ∘ π := by
  have hk : ∀ k : Fin n, ∀ᵐ x ∂μ, π (T^[k] x) = S^[k] (π x) := fun k ↦
    h.comp_iterate_ae_eq hT k
  filter_upwards [ae_all_iff.mpr hk] with x hx
  exact funext fun k ↦ by simp [hx k]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The pulled-back label `a ∘ π` has the itinerary entropies of `a`. -/
theorem countablePartitionEntropy_iteratedPartitionLabel_comp (h : IsFactorMap π T S μ ν)
    (hT : QuasiMeasurePreserving T μ μ) (hS : Measurable S) {a : Y → ι} (ha : Measurable a)
    (n : ℕ) :
    countablePartitionEntropy μ (iteratedPartitionLabel T (a ∘ π) n) =
      countablePartitionEntropy ν (iteratedPartitionLabel S a n) := by
  rw [countablePartitionEntropy_congr_ae (h.iteratedPartitionLabel_comp_ae_eq hT a n),
    countablePartitionEntropy_comp_of_measurePreserving h.measurePreserving
      (measurable_iteratedPartitionLabel hS ha n)]

/-- The pulled-back label `a ∘ π` has the entropy rate of `a`: `h_μ(T, a ∘ π) = h_ν(S, a)`. -/
theorem partitionEntropyRate_comp (h : IsFactorMap π T S μ ν)
    (hT : QuasiMeasurePreserving T μ μ) (hS : Measurable S) {a : Y → ι} (ha : Measurable a) :
    partitionEntropyRate μ T (a ∘ π) = partitionEntropyRate ν S a := by
  simp only [partitionEntropyRate_def,
    h.countablePartitionEntropy_iteratedPartitionLabel_comp hT hS ha]

end IsFactorMap

/-- **Entropy of a factor.** If `π` is a factor map from `T` on `(X, μ)` to `S` on `(Y, ν)`, with
`T` quasi-measure-preserving and `S` measurable, then `h_ν(S) ≤ h_μ(T)`. -/
theorem IsFactorMap.measureEntropy_le (h : IsFactorMap π T S μ ν)
    (hT : QuasiMeasurePreserving T μ μ) (hS : Measurable S) :
    measureEntropy ν S ≤ measureEntropy μ T := by
  refine measureEntropy_le_iff.mpr fun a ha hfin ↦ ?_
  have hπ := h.measurePreserving
  rw [← h.partitionEntropyRate_comp hT hS ha]
  refine partitionEntropyRate_le_measureEntropy (ha.comp hπ.measurable) ?_
  rwa [countablePartitionEntropy_comp_of_measurePreserving hπ ha]

/-- **Isomorphism invariance.** Systems that are isomorphic mod 0 have the same measure entropy,
for measure-preserving `T` and measurable `S`. -/
theorem IsIsomorphicModNull.measureEntropy_eq (h : IsIsomorphicModNull T μ S ν)
    (hT : MeasurePreserving T μ μ) (hS : Measurable S) :
    measureEntropy μ T = measureEntropy ν S :=
  (isIsomorphicModNull_iff_nonempty.mp h).elim fun e ↦
    le_antisymm
      (e.isFactorMap_invFun.measureEntropy_le
        (e.isFactorMap.measurePreserving_target hT hS).quasiMeasurePreserving hT.measurable)
      (e.isFactorMap.measureEntropy_le hT.quasiMeasurePreserving hS)

/-- Systems conjugate by a measure-preserving measurable equivalence have the same measure
entropy, for measure-preserving `T`. -/
theorem measureEntropy_eq_of_measurableEquiv (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (hconj : Semiconj e T S) (hT : MeasurePreserving T μ μ) :
    measureEntropy μ T = measureEntropy ν S := by
  have hS : S = e ∘ T ∘ e.symm := funext fun y ↦ by simpa using (hconj (e.symm y)).symm
  exact (IsIsomorphicModNull.of_measurableEquiv e he hconj).measureEntropy_eq hT
    (hS ▸ e.measurable.comp (hT.measurable.comp e.symm.measurable))

private theorem exists_mod0MeasureIso_restrict {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) {μ : Measure X} [NeZero μ]
    (hae : ∀ᵐ x ∂μ, x ∈ s) {T : X → X}
    (hMaps : MapsTo T s s) :
    ∃ e : Mod0MeasureIso X s μ (μ.comap Subtype.val),
      IsFactorMap e.toFun T (hMaps.restrict T s s) μ (μ.comap Subtype.val) := by
  classical
  let ν := μ.comap (Subtype.val : s → X)
  have hs₀ : Nonempty s := let ⟨x, hx⟩ := hae.exists; ⟨⟨x, hx⟩⟩
  let x₀ : s := Classical.choice hs₀
  let g₀ : X → X := s.piecewise id (fun _ ↦ x₀.val)
  have hg₀ : Measurable g₀ := measurable_id.piecewise hs measurable_const
  have hg₀s (x : X) : g₀ x ∈ s := by
    by_cases hx : x ∈ s
    · simpa only [g₀, piecewise_eq_of_mem _ _ _ hx, id_eq] using hx
    · simpa only [g₀, piecewise_eq_of_notMem _ _ _ hx] using x₀.property
  let g (x : X) : s := ⟨g₀ x, hg₀s x⟩
  have hg : Measurable g := hg₀.subtype_mk
  have hinc : MeasurePreserving (Subtype.val : s → X) ν μ := by
    refine ⟨measurable_subtypeVal, ?_⟩
    rw [(MeasurableEmbedding.subtypeVal hs).map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem hae
  have hgcomp : g ∘ (Subtype.val : s → X) = id := by
    funext x
    apply Subtype.ext
    simp only [g, g₀, comp_apply, piecewise_eq_of_mem _ _ _ x.property, id_eq]
  have hgpres : MeasurePreserving g μ ν := by
    refine ⟨hg, ?_⟩
    rw [← hinc.map_eq, Measure.map_map hg measurable_subtypeVal, hgcomp, Measure.map_id]
  let e : Mod0MeasureIso X s μ ν :=
    { toFun := g
      invFun := Subtype.val
      measurable_toFun := hg
      measurable_invFun := hinc.measurable
      map_toFun := hgpres.map_eq
      map_invFun := hinc.map_eq
      left_inv_ae := by
        filter_upwards [hae] with x hx
        simp only [g, g₀, piecewise_eq_of_mem _ _ _ hx, id_eq]
      right_inv_ae := Filter.Eventually.of_forall (congrFun hgcomp) }
  refine ⟨e, hgpres, ?_⟩
  filter_upwards [hae] with x hx
  apply Subtype.ext
  simp only [e, comp_apply, MapsTo.val_restrict_apply, g, g₀,
    piecewise_eq_of_mem _ _ _ hx, id_eq, piecewise_eq_of_mem _ _ _ (hMaps hx)]

section Restrict

variable {Z : Type*} [MeasurableSpace Z] {s : Set Z} {μ : Measure Z} [NeZero μ]
  {T : Z → Z}

/-- Restriction to an invariant measurable set of full measure preserves the pullback measure. -/
theorem measurePreserving_restrict_of_ae_mem (hT : MeasurePreserving T μ μ)
    (hs : MeasurableSet s) (hae : ∀ᵐ x ∂μ, x ∈ s) (hMaps : MapsTo T s s) :
    MeasurePreserving (hMaps.restrict T s s) (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  obtain ⟨e, he⟩ := exists_mod0MeasureIso_restrict hs hae hMaps
  exact he.measurePreserving_target hT (hT.measurable.comp measurable_subtypeVal).subtype_mk

/-- Restriction to an invariant measurable set of full measure preserves measure entropy. -/
theorem measureEntropy_restrict_of_ae_mem (hT : MeasurePreserving T μ μ)
    (hs : MeasurableSet s) (hae : ∀ᵐ x ∂μ, x ∈ s) (hMaps : MapsTo T s s) :
    measureEntropy (μ.comap Subtype.val) (hMaps.restrict T s s) = measureEntropy μ T := by
  obtain ⟨e, he⟩ := exists_mod0MeasureIso_restrict hs hae hMaps
  have hsub : Measurable (hMaps.restrict T s s) :=
    (hT.measurable.comp measurable_subtypeVal).subtype_mk
  have hpres := he.measurePreserving_target hT hsub
  have hiso := (isIsomorphicModNull_iff_exists_ae hT.measurable hT.quasiMeasurePreserving
    hsub hpres.quasiMeasurePreserving).2 ⟨e, he.comp_ae_eq⟩
  exact (hiso.measureEntropy_eq hT hsub).symm

end Restrict

end TauCeti
