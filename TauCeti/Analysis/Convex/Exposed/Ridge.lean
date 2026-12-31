/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Exposed
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Exposed facets containing a common ridge

Let `P` be a set with finite-dimensional affine hull. A nonempty exposed subset of codimension two
of `P` lies in at most two exposed subsets of codimension one
(`IsExposed.encard_setOf_facet_containing_le_two`). The set `P` need not be convex. If `P` is a
convex polyhedron, there are exactly two; see `TauCeti.Analysis.Convex.Polyhedron.Face.Ridge`.
-/

public section

open Set Module

namespace IsExposed

variable {𝕜 V : Type*} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [TopologicalSpace 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] {P Q : Set V}

/-- **A ridge lies in at most two facets.** A nonempty exposed subset of codimension two of a set
with finite-dimensional affine hull is contained in at most two exposed subsets of codimension one.
The set need not be convex. Its affine hull is finite-dimensional by `hqd`, which makes its
`finrank` positive. -/
theorem encard_setOf_facet_containing_le_two (hQ : IsExposed 𝕜 P Q) (hne : Q.Nonempty)
    (hqd : finrank 𝕜 (vectorSpan 𝕜 Q) + 2 = finrank 𝕜 (vectorSpan 𝕜 P)) :
    {G | IsExposed 𝕜 P G ∧ finrank 𝕜 (vectorSpan 𝕜 G) + 1 = finrank 𝕜 (vectorSpan 𝕜 P) ∧
      Q ⊆ G}.encard ≤ 2 := by
  by_contra! h
  obtain ⟨G, hG', hinj⟩ := (le_encard_iff_exists_fin_injective _ 3).mp (Order.add_one_le_of_lt h)
  choose hG hd hQG using hG'
  have : FiniteDimensional 𝕜 (vectorSpan 𝕜 P) := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨q, hq⟩ := hne
  -- Two of the facets meet only in `Q`, and each has a point `x i` outside `Q`.
  have hinter (i j) (hij : i ≠ j) : G i ∩ G j = Q :=
    (hG i).inter_eq_of_common_facet (hG j) (hQ.mono (hG i).subset (hQG i)) ⟨q, hq⟩ (hQG j)
      (hinj.ne hij) (by have := hd i; have := hd j; omega) (by have := hd i; omega)
  have hout (i) : ∃ x ∈ G i, x ∉ Q := Set.not_subset.mp fun hsub => by
    have := hd i
    rw [← (hQG i).antisymm hsub] at this
    omega
  choose x hx hxQ using hout
  choose l hl using fun i => hG i ⟨q, hQG i hq⟩
  have hl' (i) : G i = (l i).toExposed P := hl i
  have hker (i) : vectorSpan 𝕜 (G i) ≤ (l i).toLinearMap.ker :=
    direction_affineSpan 𝕜 (G i) ▸ (l i).direction_affineSpan_le_ker_of_eq_toExposed (hl' i)
  obtain ⟨i, j, hij, hle⟩ := Module.Dual.exists_ne_apply_nonneg_of_finrank_le_add_two
    (vectorSpan_mono 𝕜 hQ.subset) hqd.ge (fun i => (l i).toLinearMap) (fun i => x i - q)
    (fun i => (vectorSpan_mono 𝕜 (hQG i)).trans (hker i))
    (fun i => vsub_mem_vectorSpan 𝕜 ((hG i).subset (hx i)) (hQ.subset hq))
    fun i => hker i (vsub_mem_vectorSpan 𝕜 (hx i) (hQG i hq))
  have hlt := (l i).apply_lt_of_notMem_toExposed ((hG j).subset (hx j))
    (fun h => hxQ j (hinter i j hij ▸ ⟨hl' i ▸ h, hx j⟩)) (hl' i ▸ hQG i hq)
  exact hlt.not_ge (by simpa using hle)

end IsExposed
