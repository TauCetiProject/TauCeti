/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Extension

/-!
# The pivotal structure of the idempotent completion

The idempotent completion `Karoubi C` of a pivotal category `C` is pivotal. The pivotal isomorphism
of a formal direct factor `(X, p)` is `p ≫ φ_X`, for the pivotal isomorphism `φ_X` of `X`. The
embedding of `C` is pivotal, and traces in `Karoubi C` are the traces of the underlying morphisms.
So the dimension of `(X, p)` is the trace of `p`, and `Karoubi C` is spherical if `C` is.

## Main declarations

* `CategoryTheory.Idempotents.Karoubi.instPivotalCategory`: the pivotal structure.
* `CategoryTheory.Idempotents.Karoubi.isPivotal_toKaroubi`: the embedding of `C` is pivotal.
* `CategoryTheory.Idempotents.Karoubi.leftTrace_f`,
  `CategoryTheory.Idempotents.Karoubi.rightTrace_f`: the traces.
* `CategoryTheory.Idempotents.Karoubi.instSphericalCategory`: the completion of a spherical category
  is spherical.
* `CategoryTheory.Idempotents.Karoubi.quantumDim_f`: the dimension of `(X, p)` is the trace of `p`.
-/

public section

namespace CategoryTheory.Idempotents.Karoubi

open MonoidalCategory ExactPairing TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C] (X : C)

/-- The comparison of duals for the embedding of `C` in its idempotent completion is the identity on
underlying objects. -/
@[simp]
theorem mapRightDualIso_toKaroubi_hom_f : ((toKaroubi C).mapRightDualIso X).hom.f = 𝟙 Xᘁ := by
  refine rightHom_ext (X := X) (Y := Xᘁ) ?_
  have h := congrArg Hom.f ((toKaroubi C).mapRightDualIso_hom_whiskerRight_evaluation X)
  simpa using h

/-- The inverse comparison of duals for the embedding of `C` in its idempotent completion is the
identity on underlying objects. -/
@[simp]
theorem mapRightDualIso_toKaroubi_inv_f : ((toKaroubi C).mapRightDualIso X).inv.f = 𝟙 Xᘁ := by
  have h := congrArg Hom.f ((toKaroubi C).mapRightDualIso X).hom_inv_id
  rw [comp_f, mapRightDualIso_toKaroubi_hom_f] at h
  exact (Category.id_comp _).symm.trans h

/-- The comparison of double duals for the embedding of `C` in its idempotent completion is the
identity on underlying objects. -/
@[simp]
theorem mapDoubleRightDualIso_toKaroubi_hom_f :
    ((toKaroubi C).mapDoubleRightDualIso X).hom.f = 𝟙 Xᘁᘁ := by
  simp [Functor.mapDoubleRightDualIso_hom]

end RightRigid

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

/-- The pivotal isomorphism of a formal direct factor `(X, p)`: the morphism `p ≫ φ_X`, with inverse
`φ_X⁻¹ ≫ p`. -/
private noncomputable def doubleDualIso (P : Karoubi C) :
    P ≅ ((Pᘁ : Karoubi C)ᘁ : Karoubi C) where
  hom := ⟨P.p ≫ (pivotalIsoApp P.X).hom, by
    rw [rightDual_p, rightDual_p]
    exact show P.p ≫ (P.p ≫ (pivotalIsoApp P.X).hom) ≫ (P.p)ᘁᘁ = _ by
      rw [Category.assoc, ← pivotalIsoApp_hom_naturality, P.idem_assoc, P.idem_assoc]⟩
  inv := ⟨(pivotalIsoApp P.X).inv ≫ P.p, by
    rw [rightDual_p, rightDual_p]
    exact show (P.p)ᘁᘁ ≫ ((pivotalIsoApp P.X).inv ≫ P.p) ≫ P.p = _ by
      rw [Category.assoc, P.idem, TauCeti.rightAdjointMate_rightAdjointMate, Category.assoc,
        Category.assoc, Iso.hom_inv_id_assoc, P.idem]⟩
  hom_inv_id := by
    ext
    simp
  inv_hom_id := by
    ext
    simp [TauCeti.rightAdjointMate_rightAdjointMate]

private theorem doubleDualIso_naturality {P Q : Karoubi C} (f : P ⟶ Q) :
    f ≫ (doubleDualIso Q).hom = (doubleDualIso P).hom ≫ fᘁᘁ := by
  ext
  rw [comp_f, comp_f, rightAdjointMate_f, rightAdjointMate_f]
  exact show f.f ≫ Q.p ≫ (pivotalIsoApp Q.X).hom = (P.p ≫ (pivotalIsoApp P.X).hom) ≫ (f.f)ᘁᘁ by
    rw [comp_p_assoc, Category.assoc, ← pivotalIsoApp_hom_naturality, p_comp_assoc]

/-- The pivotal isomorphisms of the formal direct factors, as a natural isomorphism. -/
private noncomputable def doubleDualNatIso :
    𝟭 (Karoubi C) ≅ doubleRightDualFunctor (Karoubi C) :=
  NatIso.ofComponents doubleDualIso fun f ↦ doubleDualIso_naturality f

/-- At an object of `C` the pivotal isomorphism is the image of the one in `C`. -/
private theorem doubleDualIso_toKaroubi_obj (X : C) :
    (doubleDualIso ((toKaroubi C).obj X)).hom =
      (toKaroubi C).map (pivotalIsoApp X).hom ≫ ((toKaroubi C).mapDoubleRightDualIso X).hom := by
  ext
  rw [comp_f, mapDoubleRightDualIso_toKaroubi_hom_f]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **The idempotent completion of a pivotal category is pivotal.** The pivotal isomorphism of
`(X, p)` is `p ≫ φ_X`, see `Karoubi.pivotalIsoApp_hom_f`. -/
@[no_expose]
noncomputable instance instPivotalCategory : PivotalCategory (Karoubi C) where
  pivotalIso := doubleDualNatIso
  pivotalIso_isMonoidal := (isMonoidal_whiskerLeft_toKaroubi_iff _).1 <|
    (toKaroubi C).isMonoidal_whiskerLeft_of_app_obj _ doubleDualIso_toKaroubi_obj

/-- The pivotal isomorphism of `(X, p)` is `p ≫ φ_X`. -/
@[simp]
theorem pivotalIsoApp_hom_f (P : Karoubi C) :
    (pivotalIsoApp P).hom.f = P.p ≫ (pivotalIsoApp P.X).hom :=
  (congrArg Hom.f (pivotalIso_hom_app P)).symm

/-- The inverse of the pivotal isomorphism of `(X, p)` is `φ_X⁻¹ ≫ p`. -/
@[simp]
theorem pivotalIsoApp_inv_f (P : Karoubi C) :
    (pivotalIsoApp P).inv.f = (pivotalIsoApp P.X).inv ≫ P.p :=
  (congrArg Hom.f (pivotalIso_inv_app P)).symm

/-- The embedding of a pivotal category in its idempotent completion is pivotal. -/
instance isPivotal_toKaroubi : (toKaroubi C).IsPivotal :=
  Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.2 fun X ↦
    hom_ext _ _ (by simp)

omit [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] in
/-- The endomorphism `f` of `(X, p)`, read as an endomorphism of `X`. -/
private theorem toKaroubi_map_f_eq {P : Karoubi C} (f : P ⟶ P) :
    (toKaroubi C).map f.f = P.decompId_p ≫ f ≫ P.decompId_i := by
  ext
  simp

/-- The left trace of an endomorphism of `(X, p)` is the left trace of the underlying
endomorphism of `X`. -/
@[simp]
theorem leftTrace_f {P : Karoubi C} (f : P ⟶ P) : (leftTrace f).f = leftTrace f.f := by
  have h : leftTrace ((toKaroubi C).map f.f) = leftTrace f := by
    rw [toKaroubi_map_f_eq, leftTrace_comm, Category.assoc, ← decompId, Category.comp_id]
  rw [← h, (toKaroubi C).leftTrace_map]
  simp

/-- The right trace of an endomorphism of `(X, p)` is the right trace of the underlying
endomorphism of `X`. -/
@[simp]
theorem rightTrace_f {P : Karoubi C} (f : P ⟶ P) : (rightTrace f).f = rightTrace f.f := by
  have h : rightTrace ((toKaroubi C).map f.f) = rightTrace f := by
    rw [toKaroubi_map_f_eq, rightTrace_comm, Category.assoc, ← decompId, Category.comp_id]
  rw [← h, (toKaroubi C).rightTrace_map]
  simp

/-- The left dimension of `(X, p)` is the left trace of `p`. -/
@[simp]
theorem leftDim_f (P : Karoubi C) : (leftDim P).f = leftTrace P.p := by
  rw [← leftTrace_id, leftTrace_f, id_f]

/-- The right dimension of `(X, p)` is the right trace of `p`. -/
@[simp]
theorem rightDim_f (P : Karoubi C) : (rightDim P).f = rightTrace P.p := by
  rw [← rightTrace_id, rightTrace_f, id_f]

variable [SphericalCategory C]

/-- **The idempotent completion of a spherical category is spherical.** -/
instance instSphericalCategory : SphericalCategory (Karoubi C) where
  leftTrace_eq_rightTrace f := by
    ext
    rw [leftTrace_f, rightTrace_f, SphericalCategory.leftTrace_eq_rightTrace]

/-- The trace of an endomorphism of `(X, p)` is the trace of the underlying endomorphism of `X`. -/
@[simp]
theorem trace_f {P : Karoubi C} (f : P ⟶ P) : (trace f).f = trace f.f := by
  rw [trace_eq_leftTrace, trace_eq_leftTrace, leftTrace_f]

/-- **The quantum dimension of `(X, p)` is the trace of `p`.** -/
@[simp]
theorem quantumDim_f (P : Karoubi C) : (quantumDim P).f = trace P.p := by
  rw [← trace_id, trace_f, id_f]

end Pivotal

end CategoryTheory.Idempotents.Karoubi
