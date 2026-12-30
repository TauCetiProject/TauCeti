/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Manifold
import TauCeti.Geometry.Manifold.SmoothTriangulation.Dimension
import TauCeti.Geometry.Manifold.SmoothTriangulation.LocallyFinite

/-!
# Smooth triangulations are pure

A smooth triangulation `κ : |K| ≃ₜ M` of a manifold modelled on a finite-dimensional real space
`E` is pure of dimension `dim E`: every simplex of `K` is a face of a simplex with `dim E + 1`
vertices (`TauCeti.IsSmoothTriangulation.isPure`).

The upper bound `|σ| ≤ dim E + 1` is `TauCeti.IsSmoothTriangulation.card_le`. For the lower bound,
a simplex lies in only finitely many simplices (local finiteness of `K`), so it lies in a maximal
simplex `τ`. By invariance of domain, a maximal simplex of any triangulation of `M` has more than
`dim E` vertices (`AbstractSimplicialComplex.finrank_lt_card_of_maximal`).

## Main results

* `TauCeti.IsSmoothTriangulation.maximal_iff_card_eq`: the maximal simplices of a smooth
  triangulation are exactly the faces with `dim E + 1` vertices.
* `TauCeti.IsSmoothTriangulation.isPure`: a smooth triangulation is pure of dimension `dim E`.
* `TauCeti.IsSmoothTriangulation.dimension_eq`: a smooth triangulation of a nonempty manifold has
  dimension `dim E`.
-/

public section

open Set Function Module AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti

variable {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {K : AbstractSimplicialComplex ι} {κ : Realization K ≃ₜ M}

/-- In a smooth triangulation of a manifold modelled on `E`, the maximal simplices are exactly
the faces with `dim E + 1` vertices. -/
theorem IsSmoothTriangulation.maximal_iff_card_eq (h : IsSmoothTriangulation I n κ)
    {σ : Finset ι} : Maximal (· ∈ K) σ ↔ σ ∈ K ∧ σ.card = finrank ℝ E + 1 := by
  let := κ.symm.chartedSpace (H := H)
  exact ⟨fun hσ ↦ ⟨hσ.prop, (h.card_le hσ.prop).antisymm (finrank_lt_card_of_maximal I hσ)⟩,
    fun hσ ↦ h.maximal_of_card_eq hσ.1 hσ.2⟩

/-- **Smooth triangulations are pure.** In a smooth triangulation of a manifold modelled on a
finite-dimensional space `E`, every simplex is a face of a simplex with `dim E + 1` vertices. -/
theorem IsSmoothTriangulation.isPure (h : IsSmoothTriangulation I n κ) :
    K.toPreAbstractSimplicialComplex.IsPure (finrank ℝ E) := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  -- Only finitely many simplices contain `σ`, so `σ` lies in a maximal one.
  have hfin : {τ : Finset ι | τ ∈ K ∧ σ ⊆ τ}.Finite :=
    (finite_setOf_mem_of_homeomorph_manifold I κ v).subset fun τ hτ ↦ ⟨hτ.1, hτ.2 hv⟩
  obtain ⟨τ, hτ⟩ := hfin.exists_maximal ⟨σ, hσ, subset_rfl⟩
  have hτK : Maximal (· ∈ K) τ :=
    ⟨hτ.prop.1, fun τ' hτ' hττ' ↦ hτ.2 ⟨hτ', hτ.prop.2.trans hττ'⟩ hττ'⟩
  exact ⟨τ, hτ.prop.1, hτ.prop.2, (h.maximal_iff_card_eq.1 hτK).2⟩

/-- A smooth triangulation of a nonempty manifold modelled on `E` has dimension `dim E`. -/
theorem IsSmoothTriangulation.dimension_eq [Nonempty M] (h : IsSmoothTriangulation I n κ) :
    K.dimension = (finrank ℝ E : WithBot ℕ∞) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  rw [← dimension_toPreAbstractSimplicialComplex]
  exact h.isPure.dimension_eq fun hK ↦ PreAbstractSimplicialComplex.notMem_bot
    (hK ▸ mem_toPreAbstractSimplicialComplex.2 (support_mem K (κ.symm x)))

end TauCeti
