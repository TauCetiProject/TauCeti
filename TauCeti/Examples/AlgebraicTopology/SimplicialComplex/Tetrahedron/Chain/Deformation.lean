/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Chain.Deformation

/-!
# A two-step chain deformation of the tetrahedron

Collapse the solid tetrahedron on `Fin 4` through the free triangle `{0, 1, 2}`, giving `step₁`,
and then `step₁` through the free edge `{0, 1}` of the triangle `{0, 1, 3}`, giving `step₂`. Both
collapses keep every vertex. The general composition
`TauCeti.OrderedChainDeformation.nonempty_of_reflTransGen` gives, over every ring, a chain
retraction of the ordered chains of the tetrahedron onto those of `step₂` with an explicit chain
homotopy `h₁ + i₁ h₂ r₁`.
-/

public section

open PreAbstractSimplicialComplex TauCeti

namespace TauCeti.TetrahedronChainDeformation

/-- The solid tetrahedron: the full simplex on `Fin 4`. -/
abbrev tetrahedron : _root_.AbstractSimplicialComplex (Fin 4) := ⊤

/-- The tetrahedron with the free pair `({0, 1, 2}, Fin 4)` deleted. -/
abbrev step₁ : _root_.AbstractSimplicialComplex (Fin 4) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
    (deletion tetrahedron.toPreAbstractSimplicialComplex {0, 1, 2}) fun v =>
    mem_deletion.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), by
      revert v
      decide⟩

/-- `step₁` with the free pair `({0, 1}, {0, 1, 3})` deleted. -/
abbrev step₂ : _root_.AbstractSimplicialComplex (Fin 4) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
    (deletion step₁.toPreAbstractSimplicialComplex {0, 1}) fun v =>
    mem_deletion.mpr ⟨mem_deletion.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (by simp), by revert v; decide⟩, by revert v; decide⟩

/-- The triangle `{0, 1, 2}` is a free face of the tetrahedron. -/
theorem isFreePair₁ :
    IsFreePair tetrahedron.toPreAbstractSimplicialComplex {0, 1, 2} Finset.univ where
  lower_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  upper_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    clear hω
    revert ω
    decide

/-- In `step₁`, the edge `{0, 1}` is a free face of the triangle `{0, 1, 3}`. -/
theorem isFreePair₂ : IsFreePair step₁.toPreAbstractSimplicialComplex {0, 1} {0, 1, 3} where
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

/-- The two collapses form a string of vertex-keeping elementary collapses. -/
theorem reflTransGen_step₂ :
    Relation.ReflTransGen
      (fun A B : _root_.AbstractSimplicialComplex (Fin 4) =>
        ElementaryCollapsesTo A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
      tetrahedron step₂ := by
  have h₁ : ElementaryCollapsesTo tetrahedron.toPreAbstractSimplicialComplex
      step₁.toPreAbstractSimplicialComplex :=
    ElementaryCollapsesTo.of_isFreePair isFreePair₁ rfl
  have h₂ : ElementaryCollapsesTo step₁.toPreAbstractSimplicialComplex
      step₂.toPreAbstractSimplicialComplex :=
    ElementaryCollapsesTo.of_isFreePair isFreePair₂ rfl
  exact (Relation.ReflTransGen.single (r := fun A B : _root_.AbstractSimplicialComplex (Fin 4) =>
    ElementaryCollapsesTo A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
    h₁).tail h₂

/-- **A chain deformation retraction of the tetrahedron's ordered chains onto `step₂`**, over
every ring, composed from the two elementary collapses. -/
theorem nonempty_orderedChainDeformation (R : Type) [Ring R] :
    ∃ hle : step₂.toPreAbstractSimplicialComplex ≤ tetrahedron.toPreAbstractSimplicialComplex,
      Nonempty (OrderedChainDeformation R tetrahedron step₂ (SimplicialMap.inclusion hle)) :=
  OrderedChainDeformation.nonempty_of_reflTransGen (R := R) reflTransGen_step₂

end TauCeti.TetrahedronChainDeformation
