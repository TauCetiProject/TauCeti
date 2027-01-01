/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.Idempotents
public import TauCeti.CategoryTheory.Retract.Basic

/-!
# Summands cut out by a complete orthogonal family of idempotents

Let `M` be an object of a preadditive category in which idempotents split. An idempotent `p` of
`End M` has an image `IsIdempotentElem.image hp`, with an inclusion into `M` and a projection
from `M`. A finite complete orthogonal family of idempotents of `End M` exhibits `M` as the
biproduct of the images of its members.

## Main definitions

* `IsIdempotentElem.image`, `IsIdempotentElem.imageι`, `IsIdempotentElem.imageπ`: the image of an
  idempotent of `End M`, its inclusion and its projection.
* `IsIdempotentElem.imageRetract`: the image is a retract of `M`.
* `IsIdempotentElem.imageIsoOfEq`: equal idempotents have isomorphic images, compatibly with the
  inclusions and the projections.
* `CompleteOrthogonalIdempotents.imageBicone`, `CompleteOrthogonalIdempotents.imageBiconeIsBilimit`:
  a complete orthogonal family of idempotents makes `M` the biproduct of the images.

## Main results

* `IsIdempotentElem.exists_comp_imageι_iff`: a morphism `f` to `M` factors through the image of
  `p` if and only if `f ≫ p = f`.
* `OrthogonalIdempotents.imageι_comp_imageπ_of_ne`: the images of two distinct members of an
  orthogonal family are orthogonal.
-/

public section

open CategoryTheory Limits

variable {C : Type*} [Category* C] {M : C}

namespace IsIdempotentElem

variable [IsIdempotentComplete C] {p : End M} (hp : IsIdempotentElem p)

include hp in
private theorem exists_split :
    ∃ (Y : C) (i : Y ⟶ M) (r : M ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = p.asHom :=
  IsIdempotentComplete.idempotents_split M p.asHom (congrArg End.asHom hp)

/-- The image of an idempotent endomorphism `p` of `M`, when idempotents split. -/
noncomputable def image : C :=
  hp.exists_split.choose

/-- The inclusion of the image of an idempotent. -/
noncomputable def imageι : hp.image ⟶ M :=
  hp.exists_split.choose_spec.choose

/-- The projection onto the image of an idempotent. -/
noncomputable def imageπ : M ⟶ hp.image :=
  hp.exists_split.choose_spec.choose_spec.choose

@[reassoc (attr := simp)]
theorem imageι_comp_imageπ : hp.imageι ≫ hp.imageπ = 𝟙 _ :=
  hp.exists_split.choose_spec.choose_spec.choose_spec.1

@[reassoc (attr := simp)]
theorem imageπ_comp_imageι : hp.imageπ ≫ hp.imageι = p.asHom :=
  hp.exists_split.choose_spec.choose_spec.choose_spec.2

/-- The image of an idempotent of `End M` is a retract of `M`. -/
noncomputable def imageRetract : Retract hp.image M where
  i := hp.imageι
  r := hp.imageπ

@[simp]
theorem imageRetract_i : hp.imageRetract.i = hp.imageι :=
  (rfl)

@[simp]
theorem imageRetract_r : hp.imageRetract.r = hp.imageπ :=
  (rfl)

instance isSplitMono_imageι : IsSplitMono hp.imageι :=
  ⟨⟨⟨hp.imageπ, hp.imageι_comp_imageπ⟩⟩⟩

instance isSplitEpi_imageπ : IsSplitEpi hp.imageπ :=
  ⟨⟨⟨hp.imageι, hp.imageι_comp_imageπ⟩⟩⟩

/-- An idempotent acts as the identity on its image. -/
@[reassoc (attr := simp)]
theorem imageι_comp_asHom : hp.imageι ≫ p.asHom = hp.imageι := by
  rw [← hp.imageπ_comp_imageι, imageι_comp_imageπ_assoc]

/-- The projection onto the image of an idempotent absorbs the idempotent. -/
@[reassoc (attr := simp)]
theorem asHom_comp_imageπ : p.asHom ≫ hp.imageπ = hp.imageπ := by
  rw [← hp.imageπ_comp_imageι, Category.assoc, imageι_comp_imageπ, Category.comp_id]

/-- A morphism `f` to `M` factors through the image of an idempotent `p` if and only if `p` fixes
it. -/
theorem exists_comp_imageι_iff {N : C} (f : N ⟶ M) :
    (∃ g, g ≫ hp.imageι = f) ↔ f ≫ p.asHom = f := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro h
    exact ⟨f ≫ hp.imageπ, by simpa using h⟩

section IsoOfEq

variable {q : End M} (hq : IsIdempotentElem q) (h : p = q)

/-- The images of two equal idempotents are isomorphic. -/
noncomputable def imageIsoOfEq : hp.image ≅ hq.image :=
  hp.imageRetract.isoOfIso hq.imageRetract (.refl M) (by simp [h])

/-- The comparison of the images of equal idempotents is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem imageIsoOfEq_hom_comp_imageι : (hp.imageIsoOfEq hq h).hom ≫ hq.imageι = hp.imageι :=
  (hp.imageRetract.isoOfIso_hom_i hq.imageRetract (.refl M) (by simp [h])).trans
    (Category.comp_id _)

/-- The inverse comparison of the images of equal idempotents is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem imageIsoOfEq_inv_comp_imageι : (hp.imageIsoOfEq hq h).inv ≫ hp.imageι = hq.imageι :=
  (Iso.inv_comp_eq _).mpr (hp.imageIsoOfEq_hom_comp_imageι hq h).symm

/-- The comparison of the images of equal idempotents is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem imageπ_comp_imageIsoOfEq_hom : hp.imageπ ≫ (hp.imageIsoOfEq hq h).hom = hq.imageπ :=
  (hp.imageRetract.r_isoOfIso_hom hq.imageRetract (.refl M) (by simp [h])).trans
    (Category.id_comp _)

/-- The inverse comparison of the images of equal idempotents is compatible with the
projections. -/
@[reassoc (attr := simp)]
theorem imageπ_comp_imageIsoOfEq_inv : hq.imageπ ≫ (hp.imageIsoOfEq hq h).inv = hp.imageπ :=
  (Iso.comp_inv_eq _).mpr (hp.imageπ_comp_imageIsoOfEq_hom hq h).symm

end IsoOfEq

end IsIdempotentElem

variable [Preadditive C] [IsIdempotentComplete C] {I : Type*} {e : I → End M}

/-- The inclusion of one member of an orthogonal family of idempotents followed by the projection
to another is zero. -/
theorem OrthogonalIdempotents.imageι_comp_imageπ_of_ne (he : OrthogonalIdempotents e) {i j : I}
    (hij : i ≠ j) : (he.idem i).imageι ≫ (he.idem j).imageπ = 0 := by
  have h : (e i).asHom ≫ (e j).asHom = 0 := congrArg End.asHom (he.ortho hij.symm)
  rw [← (he.idem i).imageι_comp_asHom, ← (he.idem j).asHom_comp_imageπ, Category.assoc,
    reassoc_of% h, zero_comp, comp_zero]

namespace CompleteOrthogonalIdempotents

variable [Fintype I] (he : CompleteOrthogonalIdempotents e)

/-- A complete orthogonal family of idempotents of `End M`, as a bicone with point `M` on the
images of its members. -/
@[expose, simps]
noncomputable def imageBicone : Bicone fun i ↦ (he.idem i).image where
  pt := M
  ι i := (he.idem i).imageι
  π i := (he.idem i).imageπ
  ι_π i j := by
    split_ifs with h
    · subst h
      simp
    · exact he.toOrthogonalIdempotents.imageι_comp_imageπ_of_ne h

/-- **A complete orthogonal family of idempotents of `End M` makes `M` the biproduct of the images
of its members.** -/
noncomputable def imageBiconeIsBilimit : he.imageBicone.IsBilimit :=
  isBilimitOfTotal _ <| calc
    ∑ i, (he.idem i).imageπ ≫ (he.idem i).imageι = ∑ i, (e i).asHom := by
      simp only [IsIdempotentElem.imageπ_comp_imageι]
    _ = 𝟙 M := by rw [← End.sum_asHom, he.complete, End.one_asHom]

end CompleteOrthogonalIdempotents
