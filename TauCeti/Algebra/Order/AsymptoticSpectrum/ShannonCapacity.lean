/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Algebra.Order.AsymptoticSpectrum.Graph
public import TauCeti.Algebra.Order.AsymptoticSpectrum.Rank
public import TauCeti.Combinatorics.SimpleGraph.ShannonCapacity

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Rank, subrank and the Shannon capacity in the asymptotic spectrum of graphs

For the Strassen preorder `TauCeti.cohomLE` on finite graphs, the natural number `n` is the
edgeless graph on `n` vertices, whose complement is the complete graph `Kₙ`. A homomorphism
`Gᶜ →g Kₙ` is a proper `n`-colouring of the complement of `G`, and a homomorphism `Kₙ →g Gᶜ` is
an `n`-clique of the complement, an independent set of `G` with `n` vertices. So the rank of `G`
is the chromatic number of `Gᶜ`, the clique cover number of `G`, and the subrank of `G` is its
independence number `α(G)`.

The `n`-th power of `G` in `FinGraph` is isomorphic to the strong power `G^⊠n`
(`TauCeti.FinGraph.npowRecIso`), so the asymptotic subrank of `G` is the Shannon capacity
`Θ(G) = sup_n α(G^⊠n)^(1/n)`. Every graph with a vertex is at least the one-vertex graph, and it
is gapped: either `α(G) ≥ 2`, or `G` is complete and equivalent to the one-vertex graph. The
duality theory of Strassen preorders then shows that the Shannon capacity is the least value at
`G` of a point of the asymptotic spectrum of graphs.

## Main results

* `TauCeti.abstractRank_cohomLE`: the rank of `G` is the chromatic number of `Gᶜ`.
* `TauCeti.abstractRank_cohomLE_npowRec`: the rank of `Gⁿ` is the clique cover number of
  `G^⊠n`.
* `TauCeti.abstractSubrank_cohomLE`: the subrank of `G` is the independence number of `G`.
* `TauCeti.shannonCapacity_eq_asympSubrank`: the Shannon capacity of `G` is its asymptotic
  subrank.
* `TauCeti.isLeast_shannonCapacity`: the Shannon capacity of `G` is the least value at `G` of a
  point of the asymptotic spectrum of graphs.

## References

* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), arXiv:1807.00169, Theorem 1.1 (ii) and §4.
-/

public section

open SimpleGraph

namespace TauCeti

variable {G H : FinGraph}

/-- A graph lies below an edgeless graph on `n` vertices exactly when its complement is
`n`-colourable: the complement of the edgeless graph is the complete graph. -/
theorem cohomLE_iff_colorable_of_eq_bot (hH : H.G = ⊥) :
    cohomLE G H ↔ G.Gᶜ.Colorable (Fintype.card H.V) := by
  rw [cohomLE_iff, hH, compl_bot]
  exact ⟨fun ⟨f⟩ => ⟨(Iso.completeGraph (Fintype.equivFin H.V)).toHom.comp f⟩,
    fun ⟨c⟩ => ⟨(Iso.completeGraph (Fintype.equivFin H.V).symm).toHom.comp c⟩⟩

/-- The rank of `G` is at most `k` exactly when the complement of `G` is `k`-colourable. -/
theorem abstractRank_cohomLE_le_iff {k : ℕ} : abstractRank cohomLE G ≤ k ↔ G.Gᶜ.Colorable k := by
  rw [abstractRank_le_iff isStrassenPreorder_cohomLE,
    cohomLE_iff_colorable_of_eq_bot (FinGraph.G_unaryCast k), FinGraph.card_V_unaryCast]

/-- **Zuiddam.** The rank of `G` for `cohomLE` is the chromatic number of the complement of `G`,
the clique cover number of `G`. -/
theorem abstractRank_cohomLE (G : FinGraph) :
    (abstractRank cohomLE G : ℕ∞) = G.Gᶜ.chromaticNumber := by
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.Gᶜ.colorable_of_fintype⟩)
  have hr : G.Gᶜ.Colorable (abstractRank cohomLE G) := abstractRank_cohomLE_le_iff.1 le_rfl
  rw [← hc, Nat.cast_inj]
  refine le_antisymm (abstractRank_cohomLE_le_iff.2 (chromaticNumber_le_iff_colorable.1 hc.ge)) ?_
  rw [← Nat.cast_le (α := ℕ∞), hc]
  exact chromaticNumber_le_iff_colorable.2 hr

/-- **Zuiddam.** The subrank of `G` for `cohomLE` is the independence number of `G`. -/
theorem abstractSubrank_cohomLE (G : FinGraph) : abstractSubrank cohomLE G = G.G.indepNum :=
  eq_of_forall_le_iff fun s => by
    rw [le_abstractSubrank_iff isStrassenPreorder_cohomLE,
      cohomLE_iff_card_le_indepNum_of_eq_bot (FinGraph.G_unaryCast s), FinGraph.card_V_unaryCast]

/-- The subrank of the `k`-th power of `G` for `cohomLE` is the independence number of the strong
power `G^⊠k`. -/
theorem abstractSubrank_cohomLE_npowRec (G : FinGraph) (k : ℕ) :
    abstractSubrank cohomLE (npowRec k G) = (G.G.strongPow k).indepNum := by
  rw [abstractSubrank_cohomLE, indepNum_congr (G.npowRecIso k)]

/-- For every natural number `k`, the rank of `npowRec k G`, the `k`-th power of the finite graph
`G` in `FinGraph`, for the cohomomorphism preorder `cohomLE` is the clique cover number of the
strong power `G^⊠k`. This is the rank counterpart of `TauCeti.abstractSubrank_cohomLE_npowRec`. -/
theorem abstractRank_cohomLE_npowRec (G : FinGraph) (k : ℕ) :
    (abstractRank cohomLE (npowRec k G) : ℕ∞) = (G.G.strongPow k)ᶜ.chromaticNumber := by
  rw [abstractRank_cohomLE, chromaticNumber_congr (G.npowRecIso k).compl]

/-- **Zuiddam.** The Shannon capacity of `G` is its asymptotic subrank for `cohomLE`. -/
theorem shannonCapacity_eq_asympSubrank (G : FinGraph) :
    G.G.shannonCapacity = asympSubrank cohomLE G := by
  simp only [shannonCapacity_def, asympSubrank_def, abstractSubrank_cohomLE_npowRec, one_div,
    Nat.cast_add, Nat.cast_one]

/-- A graph with a vertex is gapped for `cohomLE`: either it lies above the edgeless graph on two
vertices, or it is complete and every spectral point takes the value `1` at it. -/
theorem isGapped_cohomLE_of_nonempty [Nonempty G.V] : IsGapped cohomLE G := by
  have hP := isStrassenPreorder_cohomLE
  by_cases h2 : 2 ≤ G.G.indepNum
  · refine isGapped_iff.2 <| Or.inl ⟨1, (le_abstractSubrank_iff hP).1 ?_⟩
    rwa [abstractSubrank_cohomLE_npowRec, indepNum_congr G.G.strongPowOneIso]
  · obtain ⟨φ, hφ⟩ := hP.asymptoticSpectrum_nonempty
    have hG1 : cohomLE G 1 := cohomLE_iff.2 ⟨⟨fun _ => default, fun {x y} hxy => absurd
      (by simpa using hxy.two_le_cliqueNum) h2⟩⟩
    exact isGapped_iff.2 <| Or.inr ⟨φ, hφ, (AsymptoticSpectrum.map_eq_of_antisymmRel hφ
      ⟨hG1, one_cohomLE_of_nonempty⟩).trans (AsymptoticSpectrum.map_one hφ)⟩

/-- **Zuiddam.** The Shannon capacity of a finite graph `G` is the least value at `G` of a point
of the asymptotic spectrum of graphs. -/
theorem isLeast_shannonCapacity (G : FinGraph) :
    IsLeast ((fun φ => φ G) '' asymptoticSpectrum cohomLE) G.G.shannonCapacity := by
  have hP := isStrassenPreorder_cohomLE
  cases isEmpty_or_nonempty G.V with
  | inl hG =>
    have hφ0 : ∀ φ ∈ asymptoticSpectrum cohomLE, φ G = 0 := fun φ hφ =>
      (AsymptoticSpectrum.map_eq_of_antisymmRel hφ
        ⟨cohomLE_of_isEmpty 0, cohomLE_of_isEmpty G⟩).trans
        (AsymptoticSpectrum.map_zero hφ (hP.zero_add_equiv 0))
    obtain ⟨φ, hφ⟩ := hP.asymptoticSpectrum_nonempty
    rw [shannonCapacity_of_isEmpty]
    exact ⟨⟨φ, hφ, hφ0 φ hφ⟩, fun _ ⟨ψ, hψ, h⟩ => h ▸ (hφ0 ψ hψ).ge⟩
  | inr hG =>
    rw [shannonCapacity_eq_asympSubrank]
    exact isLeast_asympSubrank hP one_cohomLE_of_nonempty isGapped_cohomLE_of_nonempty

end TauCeti
