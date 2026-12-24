/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Chain.Sequence

/-!
# A chain deformation of the triangle along a three-step collapse string

The solid triangle on `Fin 3` collapses through the free edge `{0, 1}`, giving `P₁`; then `P₁`
collapses through the free pair `({1}, {1, 2})`, deleting the vertex `1`, giving `P₂`; then `P₂`
collapses through `({0}, {0, 2})`, deleting the vertex `0`, giving the point `P₃` on the vertex
`2`. The general theorem `TauCeti.OrderedChainDeformation.nonempty_of_collapsesTo` turns the
string, in one step, into a chain deformation retraction of the ordered chains of the triangle
onto those of `P₃` as an abstract complex on its own vertex type `vertexSet P₃ = {2}`, over every
ring, with a retraction preserving the augmentation.
-/

public section

open PreAbstractSimplicialComplex TauCeti

namespace TauCeti.TriangleCollapseString

/-- The solid triangle: the full simplex on `Fin 3`. -/
abbrev triangle : _root_.AbstractSimplicialComplex (Fin 3) := ⊤

/-- The triangle with the free pair `({0, 1}, Fin 3)` deleted. -/
abbrev P₁ : _root_.PreAbstractSimplicialComplex (Fin 3) :=
  deletion triangle.toPreAbstractSimplicialComplex {0, 1}

/-- `P₁` with the free pair `({1}, {1, 2})` deleted: the vertex `1` is gone. -/
abbrev P₂ : _root_.PreAbstractSimplicialComplex (Fin 3) := deletion P₁ {1}

/-- `P₂` with the free pair `({0}, {0, 2})` deleted: the vertex `0` is gone. -/
abbrev P₃ : _root_.PreAbstractSimplicialComplex (Fin 3) := deletion P₂ {0}

/-- The edge `{0, 1}` is a free face of the triangle. -/
theorem isFreePair₁ :
    IsFreePair triangle.toPreAbstractSimplicialComplex {0, 1} Finset.univ where
  lower_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  upper_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    clear hω
    revert ω
    decide

/-- In `P₁`, the vertex `1` is a free face of the edge `{1, 2}`. -/
theorem isFreePair₂ : IsFreePair P₁ {1} {1, 2} where
  lower_mem := mem_deletion.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp),
    by decide⟩
  upper_mem := mem_deletion.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp),
    by decide⟩
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    have h₁ := (mem_deletion.mp hω).2
    clear hω
    revert ω
    decide

/-- In `P₂`, the vertex `0` is a free face of the edge `{0, 2}`. -/
theorem isFreePair₃ : IsFreePair P₂ {0} {0, 2} where
  lower_mem := mem_deletion.mpr ⟨mem_deletion.mpr
    ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), by decide⟩, by decide⟩
  upper_mem := mem_deletion.mpr ⟨mem_deletion.mpr
    ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), by decide⟩, by decide⟩
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    have h₂ := (mem_deletion.mp hω).2
    have h₁ := (mem_deletion.mp (mem_deletion.mp hω).1).2
    clear hω
    revert ω
    decide

/-- The three elementary collapses form a collapse string from the triangle to `P₃`. -/
theorem collapsesTo : CollapsesTo triangle.toPreAbstractSimplicialComplex P₃ :=
  ((CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair isFreePair₁ rfl)).tail
    (ElementaryCollapsesTo.of_isFreePair isFreePair₂ rfl)).tail
    (ElementaryCollapsesTo.of_isFreePair isFreePair₃ rfl)

/-- The collapsed complex has the single vertex `2`. -/
theorem vertexSet_P₃ : vertexSet P₃ = {2} := by
  ext v
  simp only [mem_vertexSet, mem_deletion,
    _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.singleton_nonempty, true_and,
    Set.mem_singleton_iff]
  revert v
  decide

/-- **A chain deformation retraction of the triangle's ordered chains onto the point `P₃`**, on
the vertex type `vertexSet P₃`, over every ring, from the collapse string in one step. Its
retraction preserves the augmentation. -/
theorem exists_orderedChainDeformation (R : Type) [Ring R] :
    ∃ D : OrderedChainDeformation R triangle (toVertexComplex P₃) (vertexVal collapsesTo.le),
      Finsupp.linearCombination R
          (fun _ : _root_.AbstractSimplicialComplex.RealizationCell (toVertexComplex P₃) 0 ↦
            (1 : R)) ∘ₗ D.retraction 0 =
        Finsupp.linearCombination R
          fun _ : _root_.AbstractSimplicialComplex.RealizationCell triangle 0 ↦ (1 : R) :=
  let ⟨D⟩ := OrderedChainDeformation.nonempty_of_collapsesTo (R := R) collapsesTo
  ⟨D, D.augmentation_comp_retraction⟩

end TauCeti.TriangleCollapseString
