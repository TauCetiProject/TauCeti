/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import Mathlib.Topology.LocallyFinite

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Logic.Equiv.PartialEquiv

/-!
# Extending a diffeomorphism across disjoint closed sets

`PartialDiffeomorph.exists_diffeomorph_of_eqOn_compl_iUnion` extends a diffeomorphism of
complements across a locally finite family of pairwise disjoint closed sets. Each piece is filled
using a diffeomorphism defined on a neighborhood of that piece; the two prescriptions must agree
where this neighborhood meets the complement. The extension agrees with the original
prescriptions on the complement and on an open neighborhood of each closed set within its
filling source.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]

/-- A diffeomorphism between the complements of two families of pairwise disjoint sets
extends across the removed sets when the prescribed fillings are partial diffeomorphisms
agreeing with it on their overlaps. The source sets form a locally finite family of closed sets;
the target sets are their images. The extended map agrees with each filling on an open neighborhood
of its source set within the filling source. -/
theorem exists_diffeomorph_of_eqOn_compl_iUnion {ι : Type*}
    {K : ι → Set M} {L : ι → Set N} (e : PartialDiffeomorph I J M N n)
    (p : ι → PartialDiffeomorph I J M N n) (hfinite : LocallyFinite K) (hK : ∀ i, IsClosed (K i))
    (hdisK : Pairwise (Disjoint on K)) (hdisL : Pairwise (Disjoint on L))
    (hsource : e.source = (⋃ i, K i)ᶜ) (htarget : e.target = (⋃ i, L i)ᶜ)
    (hsub : ∀ i, K i ⊆ (p i).source) (himage : ∀ i, p i '' K i = L i)
    (hagree : ∀ i, EqOn e (p i) (e.source ∩ (p i).source)) :
    ∃ d : M ≃ₘ^n⟮I, J⟯ N, EqOn d e e.source ∧
      ∀ i, ∃ U : Set M, IsOpen U ∧ K i ⊆ U ∧ U ⊆ (p i).source ∧ EqOn d (p i) U := by
  obtain ⟨f, hfCompl, hfPiece⟩ :=
    e.toPartialEquiv.exists_equiv_of_eq_compl_iUnion (fun i ↦ (p i).toPartialEquiv)
      hdisK hdisL hsource htarget hsub himage
  let U (i : ι) : Set M := (p i).source \ ⋃ j : {j // j ≠ i}, K j
  have hU (i : ι) : IsOpen (U i) := by
    have hRest : LocallyFinite (fun j : {j // j ≠ i} ↦ K j) :=
      hfinite.comp_injective Subtype.val_injective
    exact (p i).open_source.sdiff (hRest.isClosed_iUnion fun j ↦ hK j)
  have hKU (i : ι) : K i ⊆ U i := by
    intro x hx
    refine ⟨hsub i hx, fun hxOther ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxOther
    exact Set.disjoint_left.1 (hdisK (Ne.symm j.property)) hx hj
  have hfLocal (i : ι) : EqOn f (p i) (U i) := by
    intro y hy
    by_cases hyK : y ∈ K i
    · exact hfPiece i hyK
    have hyC : y ∈ e.source := by
      rw [hsource]
      intro hyC
      obtain ⟨j, hj⟩ := mem_iUnion.1 hyC
      have hji : j ≠ i := fun h ↦ hyK (h ▸ hj)
      exact hy.2 (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    exact (hfCompl hyC).trans (hagree i ⟨hyC, hy.1⟩)
  have hf : IsLocalDiffeomorph I J n f := by
    intro x
    by_cases hx : x ∈ e.source
    · exact TauCeti.isLocalDiffeomorphAt_of_eqOn hx hfCompl
    have hx' : x ∈ ⋃ i, K i := by simpa [hsource] using hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    exact ((p i).isLocalDiffeomorphAt _ _ _ (hsub i hi)).congr_of_eventuallyEq
      ((hfLocal i).eventuallyEq_of_mem ((hU i).mem_nhds (hKU i hi)))
  refine ⟨hf.diffeomorphOfBijective f.bijective, ?_, fun i ↦ ⟨U i, hU i, hKU i, sdiff_subset, ?_⟩⟩
  · simpa only [IsLocalDiffeomorph.coe_diffeomorphOfBijective] using hfCompl
  · simpa only [IsLocalDiffeomorph.coe_diffeomorphOfBijective] using hfLocal i

end PartialDiffeomorph
