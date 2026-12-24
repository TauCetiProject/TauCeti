/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Chain.Deformation

/-!
# A chain deformation of the triangle through a vertex-deleting collapse

Collapse the solid triangle on `Fin 3` through the free edge `{0, 1}`, giving `step₁`, which keeps
every vertex; then collapse `step₁` through the free pair `({1}, {1, 2})`, which deletes the
vertex `1`. The collapsed complex is the restriction of `step₁` to the vertices `0` and `2`. The
two chain deformations compose, over every ring, to a chain retraction of the ordered chains of
the triangle onto those of this edge, along the inclusion `Subtype.val`, with an explicit chain
homotopy; the retraction preserves the augmentation.
-/

public section

open PreAbstractSimplicialComplex TauCeti

namespace TauCeti.TriangleVertexCollapse

/-- The solid triangle: the full simplex on `Fin 3`. -/
abbrev triangle : _root_.AbstractSimplicialComplex (Fin 3) := ⊤

/-- The triangle with the free pair `({0, 1}, Fin 3)` deleted. -/
abbrev step₁ : _root_.AbstractSimplicialComplex (Fin 3) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 3)
    (deletion triangle.toPreAbstractSimplicialComplex {0, 1}) fun v =>
    mem_deletion.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), by
      revert v
      decide⟩

/-- `step₁` is a subcomplex of the triangle. -/
theorem step₁_le : step₁.toPreAbstractSimplicialComplex ≤ triangle.toPreAbstractSimplicialComplex :=
  fun _ hσ => (mem_deletion.mp hσ).1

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

/-- In `step₁`, the vertex `1` is a free face of the edge `{1, 2}`. -/
theorem isFreePair₂ : IsFreePair step₁.toPreAbstractSimplicialComplex {1} {1, 2} where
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

/-- The remaining edge: `step₁` restricted to the vertices other than `1`. -/
abbrev edge : _root_.AbstractSimplicialComplex {x : Fin 3 | x ≠ 1} := step₁.restrict {x | x ≠ 1}

/-- **A chain deformation retraction of the triangle's ordered chains onto the edge**, over every
ring: the vertex-keeping collapse of `{0, 1}` followed by the vertex-deleting collapse of `{1}`. -/
noncomputable def deformation (R : Type) [Ring R] :
    OrderedChainDeformation R triangle edge
      ((SimplicialMap.inclusion step₁_le).comp
        (OrderedChainDeformation.restrictVal step₁ {x | x ≠ 1})) :=
  (OrderedChainDeformation.ofIsFreePairOfEq (R := R) isFreePair₁ rfl).trans
    (OrderedChainDeformation.ofIsFreePairSingleton (R := R) isFreePair₂)

/-- The inclusion of the edge into the triangle is `Subtype.val` on vertices. -/
theorem coe_inclusion_comp_restrictVal :
    ⇑((SimplicialMap.inclusion step₁_le).comp
        (OrderedChainDeformation.restrictVal step₁ {x | x ≠ 1})) = Subtype.val := by
  rw [SimplicialMap.coe_comp, SimplicialMap.coe_inclusion,
    OrderedChainDeformation.coe_restrictVal, Function.id_comp]

/-- The retraction onto the edge preserves the augmentation. -/
theorem augmentation_comp_retraction (R : Type) [Ring R] :
    Finsupp.linearCombination R
        (fun _ : _root_.AbstractSimplicialComplex.RealizationCell edge 0 ↦ (1 : R)) ∘ₗ
      (deformation R).retraction 0 =
      Finsupp.linearCombination R
        fun _ : _root_.AbstractSimplicialComplex.RealizationCell triangle 0 ↦ (1 : R) :=
  (deformation R).augmentation_comp_retraction

end TauCeti.TriangleVertexCollapse
