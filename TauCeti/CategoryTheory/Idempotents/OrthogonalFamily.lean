/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.Idempotents

/-!
# Summands cut out by a complete orthogonal family of idempotents

Let `M` be an object of a preadditive category in which idempotents split. An idempotent `p` of
`End M` has an image `TauCeti.idempotentImage hp`, with an inclusion into `M` and a projection
from `M`. A finite complete orthogonal family of idempotents of `End M` exhibits `M` as the
biproduct of the images of its members.

## Main definitions

* `TauCeti.idempotentImage`, `TauCeti.idempotentImageι`, `TauCeti.idempotentImageπ`: the image of
  an idempotent of `End M`, its inclusion and its projection.
* `TauCeti.idempotentImageRetract`: the image is a retract of `M`.
* `TauCeti.idempotentImageBicone`, `TauCeti.idempotentImageBiconeIsBilimit`: a complete orthogonal
  family of idempotents makes `M` the biproduct of the images.

## Main results

* `TauCeti.exists_comp_idempotentImageι_iff`: a morphism `f` to `M` factors through the image of
  `p` if and only if `f ≫ p = f`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] {M : C}

section Image

variable [IsIdempotentComplete C] {p : End M} (hp : IsIdempotentElem p)

include hp in
private theorem exists_split_of_isIdempotentElem :
    ∃ (Y : C) (i : Y ⟶ M) (r : M ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = p.asHom :=
  IsIdempotentComplete.idempotents_split M p.asHom (congrArg End.asHom hp)

/-- The image of an idempotent endomorphism `p` of `M`, when idempotents split. -/
noncomputable def idempotentImage : C :=
  (exists_split_of_isIdempotentElem hp).choose

/-- The inclusion of the image of an idempotent. -/
noncomputable def idempotentImageι : idempotentImage hp ⟶ M :=
  (exists_split_of_isIdempotentElem hp).choose_spec.choose

/-- The projection onto the image of an idempotent. -/
noncomputable def idempotentImageπ : M ⟶ idempotentImage hp :=
  (exists_split_of_isIdempotentElem hp).choose_spec.choose_spec.choose

@[reassoc (attr := simp)]
theorem idempotentImageι_comp_idempotentImageπ :
    idempotentImageι hp ≫ idempotentImageπ hp = 𝟙 _ :=
  (exists_split_of_isIdempotentElem hp).choose_spec.choose_spec.choose_spec.1

@[reassoc (attr := simp)]
theorem idempotentImageπ_comp_idempotentImageι :
    idempotentImageπ hp ≫ idempotentImageι hp = p.asHom :=
  (exists_split_of_isIdempotentElem hp).choose_spec.choose_spec.choose_spec.2

/-- The image of an idempotent of `End M` is a retract of `M`. -/
@[expose, simps]
noncomputable def idempotentImageRetract : Retract (idempotentImage hp) M where
  i := idempotentImageι hp
  r := idempotentImageπ hp

instance : IsSplitMono (idempotentImageι hp) :=
  ⟨⟨⟨idempotentImageπ hp, idempotentImageι_comp_idempotentImageπ hp⟩⟩⟩

instance : IsSplitEpi (idempotentImageπ hp) :=
  ⟨⟨⟨idempotentImageι hp, idempotentImageι_comp_idempotentImageπ hp⟩⟩⟩

@[reassoc (attr := simp)]
theorem idempotentImageι_comp_self :
    idempotentImageι hp ≫ p.asHom = idempotentImageι hp := by
  rw [← idempotentImageπ_comp_idempotentImageι hp, idempotentImageι_comp_idempotentImageπ_assoc]

@[reassoc (attr := simp)]
theorem self_comp_idempotentImageπ :
    p.asHom ≫ idempotentImageπ hp = idempotentImageπ hp := by
  rw [← idempotentImageπ_comp_idempotentImageι hp, Category.assoc,
    idempotentImageι_comp_idempotentImageπ, Category.comp_id]

/-- A morphism `f` to `M` factors through the image of an idempotent `p` if and only if `p` fixes
it. -/
theorem exists_comp_idempotentImageι_iff {N : C} (f : N ⟶ M) :
    (∃ g, g ≫ idempotentImageι hp = f) ↔ f ≫ p.asHom = f := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro h
    exact ⟨f ≫ idempotentImageπ hp, by simpa using h⟩

end Image

section Family

variable [Preadditive C] [IsIdempotentComplete C] {I : Type*} {e : I → End M}

/-- The inclusion of one member of an orthogonal family of idempotents followed by the projection
to another is zero. -/
theorem idempotentImageι_comp_idempotentImageπ_of_ne (he : OrthogonalIdempotents e) {i j : I}
    (hij : i ≠ j) :
    idempotentImageι (he.idem i) ≫ idempotentImageπ (he.idem j) = 0 := by
  have h : (e i).asHom ≫ (e j).asHom = 0 := congrArg End.asHom (he.ortho hij.symm)
  rw [← idempotentImageι_comp_self, ← self_comp_idempotentImageπ (he.idem j), Category.assoc,
    reassoc_of% h, zero_comp, comp_zero]

variable [Fintype I] (he : CompleteOrthogonalIdempotents e)

/-- A complete orthogonal family of idempotents of `End M`, as a bicone with point `M` on the
images of its members. -/
@[expose, simps]
noncomputable def idempotentImageBicone :
    Bicone fun i ↦ idempotentImage (he.idem i) where
  pt := M
  ι i := idempotentImageι (he.idem i)
  π i := idempotentImageπ (he.idem i)
  ι_π i j := by
    split_ifs with h
    · subst h
      simp
    · exact idempotentImageι_comp_idempotentImageπ_of_ne he.toOrthogonalIdempotents h

/-- **A complete orthogonal family of idempotents of `End M` makes `M` the biproduct of the images
of its members.** -/
noncomputable def idempotentImageBiconeIsBilimit : (idempotentImageBicone he).IsBilimit :=
  isBilimitOfTotal _ <| calc
    ∑ i, idempotentImageπ (he.idem i) ≫ idempotentImageι (he.idem i) = ∑ i, (e i).asHom := by
      simp only [idempotentImageπ_comp_idempotentImageι]
    _ = 𝟙 M := by rw [← End.sum_asHom, he.complete, End.one_asHom]

end Family

end TauCeti
