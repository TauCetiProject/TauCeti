/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Sober

/-!
# Modifications and generic points

Let `f : X ⟶ Y` be a modification of a locally Noetherian scheme. A point of `X` is the generic
point of an irreducible component exactly when its image in `Y` is. Hence a morphism `l : Z ⟶ X`
maps component-generic points to component-generic points exactly when `l ≫ f` does.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.apply_mem_genericPoints_iff`.
* `TauCeti.AlgebraicGeometry.IsModification.isMaximallyDominating_comp_iff`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

universe u

variable {X Y Z : Scheme.{u}} [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsModification f]

/-- A point of a modification `X ⟶ Y` of a locally Noetherian scheme is component-generic exactly
when its image in `Y` is. -/
theorem apply_mem_genericPoints_iff {x : X} : f x ∈ genericPoints Y ↔ x ∈ genericPoints X := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨U, h⟩ := exists_witness f
  have := h.isIso
  -- On `f⁻¹(U)`, which contains `x` in both cases, `f` is the open immersion `f⁻¹(U) ≅ U ⟶ Y`.
  have hj := ((f ∣_ U) ≫ U.ι).isOpenEmbedding
  rw [morphismRestrict_ι] at hj
  have hgen (y : f ⁻¹ᵁ U) : f y.val ∈ genericPoints Y ↔ y.val ∈ genericPoints X :=
    (hj.mem_genericPoints_iff y).trans ((f ⁻¹ᵁ U).ι.isOpenEmbedding.mem_genericPoints_iff y).symm
  exact ⟨fun hx ↦ (hgen ⟨x, U.genericPoints_subset_of_dense h.dense hx⟩).mp hx, fun hx ↦
    (hgen ⟨x, (f ⁻¹ᵁ U).genericPoints_subset_of_dense h.dense_preimage hx⟩).mpr hx⟩

/-- A morphism `l` to a modification `f : X ⟶ Y` of a locally Noetherian scheme maps
component-generic points to component-generic points exactly when `l ≫ f` does. -/
theorem isMaximallyDominating_comp_iff (l : Z ⟶ X) :
    (l ≫ f).IsMaximallyDominating ↔ l.IsMaximallyDominating := by
  simp only [Scheme.Hom.isMaximallyDominating_iff, Scheme.Hom.comp_apply,
    apply_mem_genericPoints_iff]

end TauCeti.AlgebraicGeometry.IsModification
