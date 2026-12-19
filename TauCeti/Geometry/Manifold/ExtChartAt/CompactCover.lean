/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Finite compact chart covers of compact sets

A compact subset `s` of a manifold modelled on a locally compact space, covered by a family of open
sets `U j`, is covered by the relative interiors of finitely many compact subsets `K i` of the
targets of extended charts of the open submanifolds `U (r i)`
(`TauCeti.exists_finite_compact_chart_cover_of_isCompact`). These are the compact coordinate pieces
of a finite chart-frame atlas over `s`: on a manifold which need not be compact, the finite-atlas
`C^k` seminorms of such pieces control the sections supported in `s`. For `s` the whole of a compact
manifold this is `TauCeti.exists_finite_compact_chart_cover_of_opens_cover`.
-/

public section

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Finite compact chart covers of a compact set subordinate to an open cover.** On a manifold
modelled on a locally compact space `H`, a compact set `s` covered by open sets `U j` is covered by
the relative interiors of compact coordinate pieces `K i` in the inherited extended charts at
finitely many points `c i : U (r i)`, including boundary and corner charts. -/
theorem exists_finite_compact_chart_cover_of_isCompact [LocallyCompactSpace H] {s : Set M}
    (hs : IsCompact s) {κ : Type*} (U : κ → TopologicalSpace.Opens M)
    (hcover : ∀ y ∈ s, ∃ j, y ∈ U j) :
    ∃ (N : ℕ) (r : Fin N → κ) (c : ∀ i, U (r i))
      (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target),
      ∀ y ∈ s, ∃ i, ∃ hyU : y ∈ U (r i),
        ∃ hy : (⟨y, hyU⟩ : U (r i)) ∈ (extChartAt I (c i)).source,
          (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
            (extChartAt I (c i)).target) ∈
            interior (K i : Set (extChartAt I (c i)).target) := by
  obtain ⟨N, r, α, u, b, h, hsu⟩ := exists_finite_precompact_chart_cover_of_isOpen_cover (I := I)
    hs (fun j ↦ (U j).isOpen) (fun y hy ↦ Set.mem_iUnion.mpr (hcover y hy))
  let c : ∀ i, U (r i) := fun i ↦ ⟨α i, (h i).1⟩
  -- The compact coordinate bound `b i` of the chart at `α i` is read in the chart of `U (r i)`.
  choose K hK using fun i ↦ exists_compacts_extChartAt_target_of_precompact (I := I) (x := c i)
    (u := Subtype.val ⁻¹' u i) (b := b i)
    ((h i).2.1.preimage continuous_subtypeVal)
    (fun q hq ↦ ((U (r i)).mem_extChartAt_source_iff (c i) q).mpr ((h i).2.2.2.1 hq))
    (h i).2.2.2.2.1
    (fun z hz ↦ by
      rw [(U (r i)).extChartAt_target_eq (c i)]
      exact ⟨(h i).2.2.2.2.2.1 hz, (h i).2.2.2.2.2.2.1 hz⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩
      rw [(U (r i)).extChartAt_apply (c i) q]
      exact (h i).2.2.2.2.2.2.2 (Set.mem_image_of_mem _ hq))
  refine ⟨N, r, c, K, fun y hy ↦ ?_⟩
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hsu hy)
  have hyU : y ∈ U (r i) := (h i).2.2.1 hyi
  exact ⟨i, hyU, hK i ⟨y, hyU⟩ hyi⟩

end TauCeti
