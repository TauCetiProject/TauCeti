/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host

/-!
# Transported sparse places of an admissible datum

The sparse set `bPlaces` of an admissible datum is stored as a set of cyclotomic
labels. Read on the infinite places of the host through
`Parameters.hostPlaceEquiv`, the same set is `bPlacesPlaces`; its cardinality,
its class `-1` property and its sparsity are the transported ones, and the mean
of the logarithmic cutoff weights is the same over the places as over the
labels.

The transported forms follow the data of `New.Data` in
`grh/src/New/Reduction/Data/AdmissibleData.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open Real Set
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The sparse places of the host: the sparse labels read on the infinite places
through `Parameters.hostPlaceEquiv`. -/
def bPlacesPlaces : Finset (NumberField.InfinitePlace (P.hostField (22 * D.e))) :=
  D.bPlaces.map (P.hostPlaceEquiv (22 * D.e)).symm.toEmbedding

/-- The sparse places are the sparse labels mapped along the inverse host-place
equivalence. -/
theorem bPlacesPlaces_def : D.bPlacesPlaces =
    D.bPlaces.map (P.hostPlaceEquiv (22 * D.e)).symm.toEmbedding := (rfl)

/-- A place is sparse exactly when its label is a sparse label. -/
@[simp] theorem mem_bPlacesPlaces
    {w : NumberField.InfinitePlace (P.hostField (22 * D.e))} :
    w ∈ D.bPlacesPlaces ↔ P.hostPlaceEquiv (22 * D.e) w ∈ D.bPlaces := by
  simp only [bPlacesPlaces, Finset.mem_map_equiv, Equiv.symm_symm]

/-- The sparse places have the same cardinality as the sparse labels. -/
@[simp] theorem card_bPlacesPlaces : D.bPlacesPlaces.card = D.bPlaces.card :=
  Finset.card_map _

/-- Every sparse place has class `-1` modulo the base modulus, through its label. -/
theorem bPlacesPlaces_class
    {w : NumberField.InfinitePlace (P.hostField (22 * D.e))} (hw : w ∈ D.bPlacesPlaces) :
    ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) (P.hostPlaceEquiv (22 * D.e) w) = -1 :=
  D.bPlaces_class _ (D.mem_bPlacesPlaces.mp hw)

/-- Sparsity of the sparse labels, transported to the sparse places: the image of
the sparse places under `Parameters.hostPlaceEquiv` is sparse. -/
theorem isSparse_image_bPlacesPlaces :
    P.IsSparse (22 * D.e) ((3 ^ D.e' + 1 - 2 ^ D.e) * (5 * 3 ^ D.e'))
      ((P.hostPlaceEquiv (22 * D.e)) '' ↑D.bPlacesPlaces) := by
  simpa only [bPlacesPlaces, Finset.coe_map, Equiv.coe_toEmbedding,
    Equiv.image_symm_image] using D.isSparse

/-- The mean of the logarithmic cutoff weights over the infinite places of the host
equals the mean over the cyclotomic labels. -/
theorem expect_log_cutoffWeight_places :
    (𝔼 w : NumberField.InfinitePlace (P.hostField (22 * D.e)),
        log (D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) w) : ℝ)) =
      𝔼 τ, log (D.cutoffWeight τ : ℝ) :=
  Fintype.expect_equiv (P.hostPlaceEquiv (22 * D.e)) _ _ fun _ ↦ rfl

end TauCeti.OneSidedBound.AdmissibleData
