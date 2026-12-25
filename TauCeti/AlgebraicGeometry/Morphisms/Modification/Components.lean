/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.Sober
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Irreducible components along a modification

A modification `f : X ⟶ Y` of a locally Noetherian scheme is a bijection on the generic points of
irreducible components: a witness `U ⊆ Y` contains the generic points of `Y`, its preimage contains
those of `X`, and `f` is an isomorphism over `U`. Hence `Z ↦ closure (f '' Z)` is a bijection from
the irreducible components of `X` to those of `Y`. Since a modification is closed, it maps each
irreducible component of `X` onto an irreducible component of `Y`.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.bijOn_genericPoints`: a modification is a bijection on
  the generic points of irreducible components.
* `TauCeti.AlgebraicGeometry.IsModification.bijOn_image_irreducibleComponents`: `Z ↦ f '' Z` is a
  bijection on irreducible components.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

universe u

variable {X Y : Scheme.{u}} [IsLocallyNoetherian Y]

/-- A modification of a locally Noetherian scheme is a bijection on the generic points of
irreducible components. -/
theorem bijOn_genericPoints (f : X ⟶ Y) [IsModification f] :
    Set.BijOn f (genericPoints X) (genericPoints Y) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨U, h⟩ := exists_witness f
  have := h.isIso
  have hX := (f ⁻¹ᵁ U).genericPoints_subset_of_dense h.dense_preimage
  have hY := U.genericPoints_subset_of_dense h.dense
  -- On `f⁻¹(U)` the morphism `f` is the open immersion `f⁻¹(U) ≅ U ⟶ Y`.
  have hj := ((f ∣_ U) ≫ U.ι).isOpenEmbedding
  rw [morphismRestrict_ι] at hj
  have hgen (x : f ⁻¹ᵁ U) : f x.val ∈ genericPoints Y ↔ x.val ∈ genericPoints X :=
    (hj.mem_genericPoints_iff x).trans ((f ⁻¹ᵁ U).ι.isOpenEmbedding.mem_genericPoints_iff x).symm
  refine ⟨fun x hx ↦ (hgen ⟨x, hX hx⟩).mpr hx, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · exact congrArg Subtype.val (hj.injective (a₁ := ⟨x, hX hx⟩) (a₂ := ⟨y, hX hy⟩) hxy)
  · obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨y, hY hy⟩
    have hxy : f x.val = y := by
      have hι := congr($(morphismRestrict_ι f U) x)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx] at hι
      exact hι.symm
    exact ⟨x.val, (hgen x).mp (hxy ▸ hy), hxy⟩

/-- A modification of a locally Noetherian scheme maps the irreducible components of its source
bijectively onto those of its target. -/
theorem bijOn_image_irreducibleComponents (f : X ⟶ Y) [IsModification f] :
    Set.BijOn (fun Z ↦ f '' Z) (irreducibleComponents X) (irreducibleComponents Y) :=
  (f.continuous.bijOn_genericPoints_iff.mp (bijOn_genericPoints f)).congr fun Z hZ ↦
    (f.isClosedMap Z (isClosed_of_mem_irreducibleComponents Z hZ)).closure_eq

end TauCeti.AlgebraicGeometry.IsModification
