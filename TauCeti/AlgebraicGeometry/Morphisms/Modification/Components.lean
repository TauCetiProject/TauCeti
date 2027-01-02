/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.Sober
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Closure

/-!
# Irreducible components along a modification

A modification `f : X ⟶ Y` of a locally Noetherian scheme is a bijection on the generic points of
irreducible components: a witness `U ⊆ Y` contains the generic points of `Y`, its preimage contains
those of `X`, and `f` is an isomorphism over `U`. Hence `Z ↦ closure (f '' Z)` is a bijection from
the irreducible components of `X` to those of `Y`. Since a modification is closed, it maps each
irreducible component of `X` onto an irreducible component of `Y`.

Moreover, a point of `X` is the generic point of an irreducible component exactly when its image in
`Y` is. Hence a morphism `l : Z ⟶ X` maps component-generic points to component-generic points
exactly when `l ≫ f` does.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.apply_mem_genericPoints_iff`: a point of a modification
  is component-generic exactly when its image is.
* `TauCeti.AlgebraicGeometry.IsModification.isMaximallyDominating`: a modification maps
  component-generic points to component-generic points.
* `TauCeti.AlgebraicGeometry.IsModification.isMaximallyDominating_comp_iff`: a morphism to a
  modification is maximally dominating exactly when its composite with the modification is.
* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_nonempty_interior_closure`: a modification
  induces isomorphisms of local rings at the points of the source whose closure has nonempty
  interior, and `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_mem_genericPoints`: if the source is
  locally Noetherian, these include the generic points of its irreducible components.
* `TauCeti.AlgebraicGeometry.IsModification.bijOn_genericPoints`: a modification is a bijection on
  the generic points of irreducible components.
* `TauCeti.AlgebraicGeometry.IsModification.bijOn_image_irreducibleComponents`: `Z ↦ f '' Z` is a
  bijection on irreducible components.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

universe u

/-- A modification `f : X ⟶ Y` induces an isomorphism of local rings at every point `x` of `X` whose
closure has nonempty interior, for instance the generic point of an irreducible component that is
not contained in the closure of the union of the others. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_nonempty_interior_closure
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsModification f] {x : X}
    (hx : (interior (closure {x})).Nonempty) :
    IsIso (f.stalkMap x) :=
  f.isIso_stalkMap_of_mem_isoLocus <| f.mem_preimage.mp <|
    (witness_isoLocus f).dense_preimage.mem_of_nonempty_interior_closure_singleton
      (f ⁻¹ᵁ f.isoLocus).isOpen.stableUnderGeneralization hx

/-- A modification `f : X ⟶ Y` with locally Noetherian source induces an isomorphism of local rings
at the generic point of every irreducible component of `X`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_mem_genericPoints
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ Y) [IsModification f] {x : X}
    (hx : x ∈ genericPoints X) :
    IsIso (f.stalkMap x) :=
  f.isIso_stalkMap_of_nonempty_interior_closure <|
    nonempty_interior_of_mem_irreducibleComponents
      (TauCeti.bijOn_closure_singleton_genericPoints.mapsTo hx)

variable {X Y Z : Scheme.{u}} [IsLocallyNoetherian Y]

/-- A point of a modification `X ⟶ Y` of a locally Noetherian scheme is component-generic exactly
when its image in `Y` is. -/
@[simp]
theorem apply_mem_genericPoints_iff (f : X ⟶ Y) [IsModification f] {x : X} :
    f x ∈ genericPoints Y ↔ x ∈ genericPoints X := by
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

/-- A modification of a locally Noetherian scheme maps component-generic points to
component-generic points. -/
theorem isMaximallyDominating (f : X ⟶ Y) [IsModification f] : f.IsMaximallyDominating :=
  (Scheme.Hom.isMaximallyDominating_iff f).mpr fun _ ↦ (apply_mem_genericPoints_iff f).mpr

/-- A morphism `l` to a modification `f : X ⟶ Y` of a locally Noetherian scheme maps
component-generic points to component-generic points exactly when `l ≫ f` does. -/
@[simp]
theorem isMaximallyDominating_comp_iff (f : X ⟶ Y) [IsModification f] (l : Z ⟶ X) :
    (l ≫ f).IsMaximallyDominating ↔ l.IsMaximallyDominating := by
  simp only [Scheme.Hom.isMaximallyDominating_iff, Scheme.Hom.comp_apply,
    apply_mem_genericPoints_iff]

/-- A modification of a locally Noetherian scheme is a bijection on the generic points of
irreducible components. -/
theorem bijOn_genericPoints (f : X ⟶ Y) [IsModification f] :
    Set.BijOn f (genericPoints X) (genericPoints Y) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨U, h⟩ := exists_witness f
  have := h.isIso
  refine ⟨fun x hx ↦ (apply_mem_genericPoints_iff f).mpr hx, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · -- On `f⁻¹(U)`, which contains the generic points of `X`, the morphism `f` is an open immersion.
    have hX := (f ⁻¹ᵁ U).genericPoints_subset_of_dense h.dense_preimage
    have hj := ((f ∣_ U) ≫ U.ι).isOpenEmbedding.injective
    rw [morphismRestrict_ι] at hj
    exact congrArg Subtype.val (hj (a₁ := ⟨x, hX hx⟩) (a₂ := ⟨y, hX hy⟩) hxy)
  · obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨y, U.genericPoints_subset_of_dense h.dense hy⟩
    have hxy : f x.val = y := by
      have hι := congr($(morphismRestrict_ι f U) x)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx] at hι
      exact hι.symm
    exact ⟨x.val, (apply_mem_genericPoints_iff f).mp (hxy ▸ hy), hxy⟩

/-- A modification of a locally Noetherian scheme maps the irreducible components of its source
bijectively onto those of its target. -/
theorem bijOn_image_irreducibleComponents (f : X ⟶ Y) [IsModification f] :
    Set.BijOn (fun Z ↦ f '' Z) (irreducibleComponents X) (irreducibleComponents Y) :=
  (f.continuous.bijOn_genericPoints_iff.mp (bijOn_genericPoints f)).congr fun Z hZ ↦
    (f.isClosedMap Z (isClosed_of_mem_irreducibleComponents Z hZ)).closure_eq

end TauCeti.AlgebraicGeometry.IsModification
