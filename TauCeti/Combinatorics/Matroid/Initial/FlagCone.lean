/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Initial.Flag
public import TauCeti.Geometry.Convex.Cone.FlagCone

/-!
# Flag cones of flags of flats lie in the Bergman fan

For a loopless matroid `M` with finite ground set, the flag cone `σ_𝓕 = ∑_{F ∈ 𝓕} R≥0 · 1_F`
(`TauCeti.flagCone`) of a chain `𝓕` of flats lies in the Bergman fan `Matroid.bergmanFan`: dropping
the members with coefficient zero, a weight of the cone is a sum of indicators along a chain of
flats with positive coefficients, whose initial matroid `Matroid.flagInitial` is loopless.

## Main results

* `Matroid.flagCone_subset_bergmanFan`: for a loopless matroid, the flag cone of a chain of flats
  lies in the Bergman fan.

## References

* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  J. Combin. Theory Ser. B 96 (2006): the fine subdivision of the Bergman fan into the cones of
  flags of flats.
-/

public section

open Set TauCeti

namespace Matroid

variable {α R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matroid α}
  [M.Finite] {𝓕 : Finset (Set α)}

/-- For a loopless matroid with finite ground set, the flag cone of a chain of flats lies in the
Bergman fan: its initial matroids are loopless. -/
theorem flagCone_subset_bergmanFan [M.Loopless] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hflat : ∀ F ∈ 𝓕, M.IsFlat F) : (flagCone R 𝓕 : Set (α → R)) ⊆ M.bergmanFan R := by
  classical
  intro w hw
  obtain ⟨c, hc, rfl⟩ := mem_flagCone_iff.1 hw
  -- Drop the members with coefficient zero; the remaining coefficients are positive.
  set 𝓖 := 𝓕.filter (0 < c ·)
  have hsum : ∑ F ∈ 𝓖, F.indicator (fun _ ↦ c F) = ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) :=
    Finset.sum_filter_of_ne fun F hF hne ↦
      (hc F hF).lt_of_ne fun h ↦ hne (by rw [← h]; exact indicator_zero' _)
  have h𝓖 : IsChain (· ⊆ ·) (𝓖 : Set (Set α)) :=
    h𝓕.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hflat𝓖 : ∀ F ∈ 𝓖, M.IsFlat F := fun F hF ↦ hflat F (Finset.mem_filter.1 hF).1
  rw [bergmanFan_def, mem_ofPred_eq, ← hsum,
    initial_sum_indicator h𝓖 fun F hF ↦ (Finset.mem_filter.1 hF).2,
    flagInitial_loopless_iff h𝓖 fun F hF ↦ (hflat𝓖 F hF).subset_ground]
  exact ⟨inferInstance, hflat𝓖⟩

end Matroid
