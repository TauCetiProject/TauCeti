/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

/-!
# t-exact functors into a subcategory with an induced t-structure

Let `P` be a triangulated subcategory of a pretriangulated category `C` on which a t-structure `t`
of `C` induces the t-structure `P.tStructure t`. A triangulated functor `F : C' ⥤ C` with values
in `P` factors through `P` as `P.lift F hF`. Since an object of `P` is `≤ n` (resp. `≥ n`) for
the induced t-structure exactly when it is so in `C`, this factorization is left, right or fully
t-exact as soon as `F` is.

If `t` has a heart `H`, and an object of `H` lies in `P` exactly when it satisfies a property `R`,
then the full subcategory of `H` on `R` is a heart of the induced t-structure, with the inclusion
induced by that of `H`.

## Main results

* `CategoryTheory.ObjectProperty.leftTExact_lift`, `CategoryTheory.ObjectProperty.rightTExact_lift`
  and `CategoryTheory.ObjectProperty.tExact_lift`: the factorization `P.lift F hF` of a left,
  right or fully t-exact functor `F` with values in `P` is left, right or fully t-exact for the
  induced t-structure.
* `CategoryTheory.ObjectProperty.tExact_ι`: the inclusion of `P` is t-exact.
* `CategoryTheory.ObjectProperty.tStructureHeart`: the heart of the induced t-structure, as the
  full subcategory of a heart of `t` on the objects lying in `P`.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.ObjectProperty

variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
  [HasZeroObject C] [HasZeroObject C'] [HasShift C ℤ] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C] [Pretriangulated C']
  (P : ObjectProperty C) [P.IsTriangulated] (t : TStructure C) [P.HasInducedTStructure t]
  (t' : TStructure C') (F : C' ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (hF : ∀ X, P (F.obj X))

/-- The factorization through `P` of a left t-exact functor with values in `P` is left t-exact
for the induced t-structure on `P`. -/
instance leftTExact_lift [F.LeftTExact t' t] : (P.lift F hF).LeftTExact t' (P.tStructure t) :=
  .mk _ _ _ fun X _ ↦ (P.tStructure_isGE_iff t _ 0).2 (F.isGE_obj t' t X 0)

/-- The factorization through `P` of a right t-exact functor with values in `P` is right t-exact
for the induced t-structure on `P`. -/
instance rightTExact_lift [F.RightTExact t' t] : (P.lift F hF).RightTExact t' (P.tStructure t) :=
  .mk _ _ _ fun X _ ↦ (P.tStructure_isLE_iff t _ 0).2 (F.isLE_obj t' t X 0)

/-- The factorization through `P` of a t-exact functor with values in `P` is t-exact for the
induced t-structure on `P`. -/
instance tExact_lift [F.TExact t' t] : (P.lift F hF).TExact t' (P.tStructure t) := {}

/-- The inclusion of `P` is t-exact for the induced t-structure on `P`. In particular the
truncations of the induced t-structure are those of `t`, by `CategoryTheory.Functor.truncLECompIso`
and `CategoryTheory.Functor.truncGECompIso`. -/
instance tExact_ι : P.ι.TExact (P.tStructure t) t where
  rightTExact := .mk _ _ _ fun X hX ↦ (P.tStructure_isLE_iff t X 0).1 hX
  leftTExact := .mk _ _ _ fun X hX ↦ (P.tStructure_isGE_iff t X 0).1 hX

section Heart

variable {H : Type*} [Category* H] [Preadditive H] [t.Heart H] [P.IsClosedUnderIsomorphisms]
  (R : ObjectProperty H) (hR : ∀ A : H, P (t.ιHeart.obj A) ↔ R A)

/-- Let `H` be a heart of `t`. If an object of `H` lies in `P` exactly when it satisfies `R`, then
the full subcategory of `H` on `R` is a heart of the induced t-structure on `P`. Its inclusion is
that of `H`: see `ιHeart_tStructureHeart_obj_obj` and `ιHeart_tStructureHeart_map_hom`. The body is
exposed so that the statement of the latter typechecks. -/
@[expose, instance_reducible]
noncomputable def tStructureHeart : (P.tStructure t).Heart R.FullSubcategory where
  ι := P.lift (R.ι ⋙ t.ιHeart) fun A ↦ (hR A.obj).2 A.property
  essImage_eq_heart := by
    ext X
    refine ⟨?_, fun hX ↦ ?_⟩
    · rintro ⟨A, ⟨e⟩⟩
      refine (P.tStructure t).heart.prop_of_iso e (((P.tStructure t).mem_heart_iff _).2 ⟨?_, ?_⟩)
      · exact (P.tStructure_isLE_iff t _ 0).2 (inferInstanceAs (t.IsLE (t.ιHeart.obj A.obj) 0))
      · exact (P.tStructure_isGE_iff t _ 0).2 (inferInstanceAs (t.IsGE (t.ιHeart.obj A.obj) 0))
    · obtain ⟨h₁, h₂⟩ := ((P.tStructure t).mem_heart_iff X).1 hX
      have hX' : t.heart X.obj := (t.mem_heart_iff _).2
        ⟨(P.tStructure_isLE_iff t X 0).1 h₁, (P.tStructure_isGE_iff t X 0).1 h₂⟩
      rw [← t.essImage_ιHeart H] at hX'
      obtain ⟨A, ⟨e⟩⟩ := hX'
      exact ⟨⟨A, (hR A).1 (P.prop_of_iso e.symm X.property)⟩, ⟨P.isoMk e⟩⟩

/-- The inclusion of the heart `tStructureHeart` followed by that of `P` is the inclusion of `R`
followed by that of `H`. -/
lemma ιHeart_tStructureHeart :
    letI := P.tStructureHeart t R hR
    (P.tStructure t).ιHeart (H := R.FullSubcategory) ⋙ P.ι = R.ι ⋙ t.ιHeart :=
  (rfl)

/-- The inclusion of the heart `tStructureHeart` sends an object of `R` to its image in `H`. -/
@[simp]
lemma ιHeart_tStructureHeart_obj_obj (A : R.FullSubcategory) :
    letI := P.tStructureHeart t R hR
    ((P.tStructure t).ιHeart.obj A).obj = t.ιHeart.obj A.obj :=
  (rfl)

/-- The inclusion of the heart `tStructureHeart` sends a morphism of `R` to its image in `H`. -/
@[simp]
lemma ιHeart_tStructureHeart_map_hom {A B : R.FullSubcategory} (f : A ⟶ B) :
    letI := P.tStructureHeart t R hR
    ((P.tStructure t).ιHeart.map f).hom = t.ιHeart.map f.hom :=
  (rfl)

end Heart

end CategoryTheory.ObjectProperty
