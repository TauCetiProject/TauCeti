/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAnalytic.Semianalytic.Decomposition
public import TauCeti.Geometry.RealAnalytic.Semianalytic.PartiallySemialgebraic.Projection
public import TauCeti.Topology.ConnectedComponents

/-!
# Connected components of partially semialgebraic sets

A set `s ⊆ E × (ι → ℝ)` is partially semialgebraic when, over a neighbourhood `U` of every base
point, it is a finite Boolean combination of sign conditions on functions polynomial in the fibre
coordinates with coefficients analytic on `U` (`TauCeti.IsPartiallySemialgebraic`). This file
proves that, for a finite-dimensional base and finitely many fibre coordinates, the connected
components of such a set are again partially semialgebraic.

The local statement is a finite connected partition. If `s` is partially semialgebraic over `u`,
then inside every neighbourhood of `u` there is an open neighbourhood `U` of `u` such that the part
`s ∩ (U × (ι → ℝ))` of `s` is the disjoint union of finitely many connected sets, each partially
semialgebraic over `u`
(`TauCeti.PartiallySemialgebraicAt.exists_isConnected_partition_inter`). The fibre direction is
unbounded, so this does not follow from the local decomposition of semianalytic sets alone, which
only describes `s` near each of its points.

The proof separates the coefficients from the polynomials: over `U`, the set `s` is the set of
points `(u, x)` with `(c u, x) ∈ S`, for finitely many analytic functions `c` and a semialgebraic
set `S` (`TauCeti.IsAnalyticCoeffBooleanCombination.exists_eq_setOf_sumElim_mem`). A cylindrical
algebraic decomposition of `S` that eliminates the fibre coordinates before the coefficient
coordinates cuts `S` into cells `A`, and a cell stays preconnected when its base is pulled back
along a continuous map on a preconnected set
(`TauCeti.IsSemialgebraic.exists_finite_partition_isPreconnected_pullback`). The local normal
decomposition of the base (`TauCeti.exists_isConnected_partition_subset_or_disjoint`) cuts a
neighbourhood of `u` into connected pieces `B`, each mapped by `c` into the projection of a cell or
away from it. The sets of points `(u, x)` with `u ∈ B` and `(c u, x) ∈ A` are the pieces of the
partition.

Consequently only finitely many components of `s` meet the cylinder over a small neighbourhood of
`u` (`TauCeti.PartiallySemialgebraicAt.exists_finite_image_connectedComponentIn`), and each
component, being the union of the pieces it contains there, is partially semialgebraic over `u`
(`TauCeti.PartiallySemialgebraicAt.connectedComponentIn`,
`TauCeti.IsPartiallySemialgebraic.connectedComponentIn`).

## References

S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore di Pisa
(3) 18 (1964), 449–474, §1, for partially semialgebraic sets and their connected components.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ι : Type*} [Finite ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set (E × (ι → ℝ))} {u : E}

/-- **Local connected partition of a partially semialgebraic set.** If `s ⊆ E × (ι → ℝ)` is
partially semialgebraic over `u` and `V` is a neighbourhood of `u`, there is an open neighbourhood
`U ⊆ V` of `u` such that the part `s ∩ (U × (ι → ℝ))` of `s` over `U` is partitioned into finitely
many pairwise disjoint connected sets, each partially semialgebraic over `u`. -/
theorem PartiallySemialgebraicAt.exists_isConnected_partition_inter
    (hs : PartiallySemialgebraicAt s u) {V : Set E} (hV : V ∈ 𝓝 u) :
    ∃ (U : Set E) (𝒞 : Set (Set (E × (ι → ℝ)))), IsOpen U ∧ u ∈ U ∧ U ⊆ V ∧
      𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = s ∩ Prod.fst ⁻¹' U ∧
      ∀ C ∈ 𝒞, IsConnected C ∧ PartiallySemialgebraicAt C u := by
  obtain ⟨U₀, hU₀, t, ht, hst⟩ := partiallySemialgebraicAt_def.1 hs
  obtain ⟨N, c, hc, S, hS, rfl⟩ := ht.exists_eq_setOf_sumElim_mem
  have hcU₀ : ContinuousOn c U₀ := continuousOn_pi.2 fun j ↦ (hc j).continuousOn
  have hcu : AnalyticAt ℝ c u := analyticAt_pi_iff.2 fun j ↦ hc j u (mem_of_mem_nhds hU₀)
  obtain ⟨𝒜, h𝒜fin, h𝒜disj, h𝒜S, h𝒜⟩ := hS.exists_finite_partition_isPreconnected_pullback
  have := h𝒜fin.to_subtype
  -- Decompose the base compatibly with the preimages under `c` of the projected cells.
  obtain ⟨U, ℬ, hUo, huU, hUV, -, hℬfin, hℬdisj, hℬU, -, hℬ⟩ :=
    exists_isConnected_partition_subset_or_disjoint
      (s := fun A : 𝒜 ↦ c ⁻¹' ((fun z ↦ z ∘ Sum.inl) '' A.val))
      (fun A ↦ ((h𝒜 A.val A.property).2.1.isSemianalytic.semianalyticAt _).preimage hcu)
      (inter_mem hV hU₀)
  -- The piece over a base piece `B` and a cell `A`.
  let P (B : Set E) (A : Set (Fin N ⊕ ι → ℝ)) : Set (E × (ι → ℝ)) :=
    Prod.fst ⁻¹' B ∩ {p | Sum.elim (c p.1) p.2 ∈ A}
  have hUU₀ : U ⊆ U₀ := hUV.trans inter_subset_right
  refine ⟨U, {C | ∃ B ∈ ℬ, ∃ A ∈ 𝒜, C = P B A ∧ C.Nonempty}, hUo, huU,
    hUV.trans inter_subset_left, (hℬfin.image2 P h𝒜fin).subset
      fun _ ⟨B, hB, A, hA, hC, _⟩ ↦ hC ▸ mem_image2_of_mem hB hA, ?_, ?_, ?_⟩
  · -- Pieces over distinct base pieces, or over distinct cells, are disjoint.
    rintro _ ⟨B, hB, A, hA, rfl, -⟩ _ ⟨B', hB', A', hA', rfl, -⟩ hne
    refine disjoint_left.2 fun p hp hp' ↦ hne ?_
    rw [hℬdisj.elim hB hB' (not_disjoint_iff.2 ⟨p.1, hp.1, hp'.1⟩),
      h𝒜disj.elim hA hA' (not_disjoint_iff.2 ⟨_, hp.2, hp'.2⟩)]
  · ext p
    constructor
    · rintro ⟨_, ⟨B, hB, A, hA, rfl, -⟩, hpB, hpA⟩
      have hpU : p.1 ∈ U := hℬU ▸ mem_sUnion_of_mem hpB hB
      refine ⟨(?_ : p ∈ s ∩ Prod.fst ⁻¹' U₀).1, hpU⟩
      rw [hst]
      exact ⟨h𝒜S ▸ mem_sUnion_of_mem hpA hA, hUU₀ hpU⟩
    · rintro ⟨hps, hpU⟩
      have hpt : p ∈ {p | Sum.elim (c p.1) p.2 ∈ S} ∩ Prod.fst ⁻¹' U₀ := by
        rw [← hst]
        exact ⟨hps, hUU₀ hpU⟩
      rw [← h𝒜S] at hpt
      rw [← hℬU] at hpU
      obtain ⟨A, hA, hpA⟩ := mem_sUnion.1 hpt.1
      obtain ⟨B, hB, hpB⟩ := mem_sUnion.1 hpU
      exact ⟨P B A, ⟨B, hB, A, hA, rfl, p, hpB, hpA⟩, hpB, hpA⟩
  · rintro _ ⟨B, hB, A, hA, rfl, ⟨p, hpB, hpA⟩⟩
    -- `B` meets the preimage of the projection of `A`, so it lies in it.
    have hcB : MapsTo c B ((fun z ↦ z ∘ Sum.inl) '' A) :=
      ((hℬ B hB).2.2.2 ⟨A, hA⟩).resolve_right
        (not_disjoint_iff.2 ⟨p.1, hpB, Sum.elim (c p.1) p.2, hpA, Sum.elim_comp_inl _ _⟩)
    have hBU₀ : B ⊆ U₀ := ((subset_sUnion_of_mem hB).trans hℬU.subset).trans hUU₀
    refine ⟨⟨⟨p, hpB, hpA⟩, (h𝒜 A hA).2.2 (hℬ B hB).1.isPreconnected (hcU₀.mono hBU₀) hcB⟩, ?_⟩
    exact (((hℬ B hB).2.1.semianalyticAt u).partiallySemialgebraicAt_preimage_fst).inter
      (partiallySemialgebraicAt_def.2
        ⟨U₀, hU₀, _, (h𝒜 A hA).1.isAnalyticCoeffBooleanCombination_preimage_sumElim hc, rfl⟩)

/-- If `s ⊆ E × (ι → ℝ)` is partially semialgebraic over `u`, then only finitely many connected
components of `s` meet the cylinder over some arbitrarily small open neighbourhood of `u`. -/
theorem PartiallySemialgebraicAt.exists_finite_image_connectedComponentIn
    (hs : PartiallySemialgebraicAt s u) {V : Set E} (hV : V ∈ 𝓝 u) :
    ∃ U, IsOpen U ∧ u ∈ U ∧ U ⊆ V ∧
      (connectedComponentIn s '' (s ∩ Prod.fst ⁻¹' U)).Finite := by
  obtain ⟨U, 𝒞, hUo, huU, hUV, h𝒞fin, -, h𝒞U, h𝒞⟩ := hs.exists_isConnected_partition_inter hV
  refine ⟨U, hUo, huU, hUV, ?_⟩
  rw [← h𝒞U]
  exact h𝒞fin.image_connectedComponentIn_sUnion (fun C hC ↦ (h𝒞 C hC).1.isPreconnected)
    (h𝒞U ▸ inter_subset_left)

/-- **Connected components.** If `s ⊆ E × (ι → ℝ)` is partially semialgebraic over `u`, then so is
every connected component of `s`. -/
theorem PartiallySemialgebraicAt.connectedComponentIn (hs : PartiallySemialgebraicAt s u)
    (p : E × (ι → ℝ)) : PartiallySemialgebraicAt (connectedComponentIn s p) u := by
  obtain ⟨U, 𝒞, hUo, huU, -, h𝒞fin, -, h𝒞U, h𝒞⟩ := hs.exists_isConnected_partition_inter univ_mem
  -- Over `U`, the component is the union of the pieces it contains.
  have h := connectedComponentIn_inter_eq_sUnion (fun C hC ↦ (h𝒞 C hC).1.isPreconnected) h𝒞U p
  refine (PartiallySemialgebraicAt.biUnion (I := {C ∈ 𝒞 | C ⊆ _root_.connectedComponentIn s p})
    (s := id) (h𝒞fin.subset (sep_subset _ _)) fun C hC ↦ (h𝒞 C hC.1).2).congr
    (hUo.mem_nhds huU) ?_
  simp only [id_eq, ← sUnion_eq_biUnion]
  rw [← h, inter_assoc, inter_self]

/-- **Connected components.** Every connected component of a partially semialgebraic set
`s ⊆ E × (ι → ℝ)` is partially semialgebraic. -/
theorem IsPartiallySemialgebraic.connectedComponentIn (hs : IsPartiallySemialgebraic s)
    (p : E × (ι → ℝ)) : IsPartiallySemialgebraic (connectedComponentIn s p) :=
  isPartiallySemialgebraic_iff.2 fun u ↦ (hs.partiallySemialgebraicAt u).connectedComponentIn p

end TauCeti
