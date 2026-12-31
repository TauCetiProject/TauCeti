/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.Analysis.Convex.StdSimplex.Directions

/-!
# Immersed simplices have at most the dimension of the manifold

A `Cⁿ` immersion of a closed simplex with vertex set `σ` into a manifold modelled on a
finite-dimensional real space `E` has, at each point, a derivative that is injective on the
directions of the simplex, the vectors of `σ → ℝ` with coordinate sum zero. These form the
subspace `TauCeti.singleParityCheckCode ℝ σ` of dimension `|σ| - 1`, so `|σ| ≤ dim E + 1`
(`TauCeti.IsSimplexImmersion.card_le`).

For the simplices of a triangulation no smoothness is needed: the bound is
`AbstractSimplicialComplex.card_le_finrank_add_one`, which uses invariance of dimension.
-/

public section

open Set Function Module AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti

variable {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- A `Cⁿ` immersion of the closed simplex on a vertex set `σ` into a manifold modelled on a
finite-dimensional space `E` has `|σ| ≤ dim E + 1`: the simplex has dimension at most `dim E`. -/
theorem IsSimplexImmersion.card_le {σ : Finset ι} {g : StandardSimplex σ → M}
    (h : IsSimplexImmersion I n g) : σ.card ≤ finrank ℝ E + 1 := by
  rcases σ.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  obtain ⟨F, -, -, hF'⟩ := isSimplexImmersion_iff.mp h
  obtain ⟨F', -, hinj⟩ := hF' (Convexity.StdSimplex.single (⟨a₀, ha₀⟩ : σ))
  have := LinearMap.finrank_le_finrank_of_injective
    (injective_comp_subtypeL_singleParityCheckCode hinj)
  rw [finrank_singleParityCheckCode, Fintype.card_coe] at this
  omega

end TauCeti
