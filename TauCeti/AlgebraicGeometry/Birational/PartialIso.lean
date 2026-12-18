/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition

/-!
# The rational map of a partial isomorphism is invertible

A partial isomorphism `φ`, an isomorphism between dense opens of `X` and `Y` (Mathlib's
`AlgebraicGeometry.Scheme.PartialIso`), has a dominant partial map (Mathlib's
`AlgebraicGeometry.Scheme.PartialIso.isDominant_toPartialMap_hom`), and its rational map
`φ.toRationalMap` has inverse `φ.symm.toRationalMap` on both sides.

## Main results

* `AlgebraicGeometry.Scheme.PartialIso.toPartialMap_comp_symm_equiv`: the partial map of `φ`
  followed by that of `φ.symm` is equivalent to the identity.
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_comp_symm` and
  `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_symm_comp`: `φ⁻¹ ∘ φ = id` and
  `φ ∘ φ⁻¹ = id` as rational maps.
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_comp_symm_comp` and
  `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_symm_comp_comp`: the same, composed with a
  further rational map.
* `AlgebraicGeometry.Scheme.PartialIso.eq_symm_toRationalMap_of_comp_eq_id`: a left inverse of
  the rational map of `φ` is the rational map of `φ.symm`.
* `AlgebraicGeometry.Scheme.PartialIso.IsOver.toRationalMap`: the rational map of a partial
  isomorphism over `S` is an `S`-rational map.
* `AlgebraicGeometry.Scheme.PartialIso.toPartialMap_refl` and
  `AlgebraicGeometry.Scheme.PartialIso.toPartialMap_ofIso`: the identity partial isomorphism and
  the partial isomorphism of an isomorphism of schemes have the partial maps of the corresponding
  morphisms.
* `AlgebraicGeometry.Scheme.Opens.toPartialMap_partialIsoOfDense`: the identity of a dense open
  `U ⊆ X`, as a partial isomorphism from `U` to `X`, has the partial map of the inclusion of `U`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.PartialIso

variable {X Y : Scheme.{u}}

/-- The partial map of a partial isomorphism followed by that of its inverse is equivalent to the
identity. -/
theorem toPartialMap_comp_symm_equiv [PreirreducibleSpace X] [Nonempty Y] (φ : X.PartialIso Y) :
    (φ.toPartialMap.comp φ.symm.toPartialMap).equiv (PartialMap.id X) := by
  obtain ⟨U, hU, V, hV, e⟩ := φ
  have := Opens.isDominant_ι hV
  -- By `toPartialMap_hom` and `symm_iso`, the two partial maps unfold definitionally to these
  -- anonymous constructors.
  change ((⟨U, hU, e.hom ≫ V.ι⟩ : X.PartialMap Y).comp ⟨V, hV, e.inv ≫ U.ι⟩).equiv
    (PartialMap.id X)
  have key : (e.hom ≫ V.ι) ∣_ V ≫ e.inv = ((e.hom ≫ V.ι) ⁻¹ᵁ V).ι := by
    rw [← cancel_mono (e.hom ≫ V.ι), Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι]
  refine ⟨_, (PartialMap.comp _ _).dense_domain, le_rfl,
    le_top.trans_eq (Hom.toPartialMap_domain _).symm, ?_⟩
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom, homOfLE_rfl, Category.id_comp,
    PartialMap.comp_hom]
  -- reduce the projections of the anonymous constructors
  dsimp only
  rw [reassoc_of% key, Hom.isoImage_inv_ι, Hom.toPartialMap_hom, Category.comp_id, topIso_hom]
  exact (X.homOfLE_ι _).symm

/-- **A partial isomorphism is invertible as a rational map**: `φ⁻¹ ∘ φ = id`. -/
@[simp]
theorem toRationalMap_comp_symm [PreirreducibleSpace X] [Nonempty Y] (φ : X.PartialIso Y) :
    φ.toRationalMap.comp φ.symm.toRationalMap = RationalMap.id X := by
  rw [RationalMap.toRationalMap_comp, PartialMap.toRationalMap_eq_iff]
  exact φ.toPartialMap_comp_symm_equiv

/-- **A partial isomorphism is invertible as a rational map**: `φ ∘ φ⁻¹ = id`. -/
@[simp]
theorem toRationalMap_symm_comp [PreirreducibleSpace Y] [Nonempty X] (φ : X.PartialIso Y) :
    φ.symm.toRationalMap.comp φ.toRationalMap = RationalMap.id Y :=
  φ.symm.toRationalMap_comp_symm

/-- `g ∘ φ⁻¹ ∘ φ = g` for a rational map `g`, as rational maps. -/
@[simp]
theorem toRationalMap_comp_symm_comp [IrreducibleSpace X] [IrreducibleSpace Y] {Z : Scheme.{u}}
    (φ : X.PartialIso Y) (g : X ⤏ Z) :
    φ.toRationalMap.comp (φ.symm.toRationalMap.comp g) = g := by
  simp only [← RationalMap.comp_assoc, toRationalMap_comp_symm, RationalMap.id_comp]

/-- `g ∘ φ ∘ φ⁻¹ = g` for a rational map `g`, as rational maps. -/
@[simp]
theorem toRationalMap_symm_comp_comp [IrreducibleSpace X] [IrreducibleSpace Y] {Z : Scheme.{u}}
    (φ : X.PartialIso Y) (g : Y ⤏ Z) :
    φ.symm.toRationalMap.comp (φ.toRationalMap.comp g) = g := by
  simp only [← RationalMap.comp_assoc, toRationalMap_symm_comp, RationalMap.id_comp]

/-- The inverse of the inverse of a partial isomorphism is the partial isomorphism itself. -/
@[simp]
theorem symm_symm (φ : X.PartialIso Y) : φ.symm.symm = φ := rfl

/-- The partial map of the identity partial isomorphism is that of the identity morphism. -/
@[simp]
theorem toPartialMap_refl (X : Scheme.{u}) : (refl X).toPartialMap = Hom.toPartialMap (𝟙 X) :=
  PartialMap.ext _ _ rfl (by simp)

/-- The partial map of the partial isomorphism given by an isomorphism `e` of schemes is that of
the morphism `e.hom`. -/
@[simp]
theorem toPartialMap_ofIso (e : X ≅ Y) : (ofIso e).toPartialMap = e.hom.toPartialMap :=
  PartialMap.ext _ _ rfl (by simp)

/-- The rational map of a partial isomorphism over `S` is an `S`-rational map. -/
theorem IsOver.toRationalMap {S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} {φ : X.PartialIso Y}
    (hφ : φ.IsOver sX sY) : φ.toRationalMap.IsOver sX sY :=
  -- `φ.toPartialMap.domain` is `φ.source` and `φ.toPartialMap.hom` is `φ.iso.hom ≫ φ.target.ι`
  -- by definition, so `hφ` gives the condition up to associativity, applied as a term
  have : φ.toPartialMap.IsOver sX sY := ⟨(Category.assoc _ _ _).trans hφ⟩
  inferInstance

/-- A left inverse `g` of the rational map of a partial isomorphism `φ` is the rational map of
`φ.symm`. -/
theorem eq_symm_toRationalMap_of_comp_eq_id [IrreducibleSpace X] [IrreducibleSpace Y]
    (φ : X.PartialIso Y) (g : Y ⤏ X) (h : φ.toRationalMap.comp g = RationalMap.id X) :
    g = φ.symm.toRationalMap :=
  calc g = (φ.symm.toRationalMap.comp φ.toRationalMap).comp g := by
        simp only [φ.toRationalMap_symm_comp, RationalMap.id_comp]
    _ = φ.symm.toRationalMap := by rw [RationalMap.comp_assoc, h, RationalMap.comp_id]

end AlgebraicGeometry.Scheme.PartialIso

namespace AlgebraicGeometry.Scheme.Opens

/-- The partial map of the identity of a dense open `U ⊆ X`, viewed as a partial isomorphism from
`U` to `X`, is that of the inclusion `U.ι`. -/
@[simp]
theorem toPartialMap_partialIsoOfDense {X : Scheme.{u}} (U : X.Opens) (hU : Dense (U : Set X)) :
    (U.partialIsoOfDense hU).toPartialMap = U.ι.toPartialMap :=
  PartialMap.ext _ _ rfl (by simp)

end AlgebraicGeometry.Scheme.Opens
