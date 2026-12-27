/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import TauCeti.CategoryTheory.Adjunction.Representable
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Transport of represented monoid and commutative group presheaves

When the right adjoint is monoidal, the comparison for a represented monoid presheaf
restricted along the left adjoint preserves the induced monoid structure.
For commutative group presheaves and a braided right adjoint, this comparison gives
an isomorphism of internal commutative groups.
-/

public noncomputable section

open CategoryTheory CartesianMonoidalCategory MonObj Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace CategoryTheory.Adjunction

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]

/-- The comparison for a represented monoid presheaf restricted along a left adjoint
preserves the induced monoid structures when the right adjoint is monoidal. -/
theorem isMonHom_representableByCompIso {L : C ⥤ D} {R : D ⥤ C} [R.Monoidal] (adj : L ⊣ R)
    {F : Dᵒᵖ ⥤ MonCat.{w}} {F' : Cᵒᵖ ⥤ MonCat.{w}} (e : F' ≅ L.op ⋙ F) {P : D} {Q : C}
    (hP : (F ⋙ forget MonCat).RepresentableBy P) (hQ : (F' ⋙ forget MonCat).RepresentableBy Q) :
    letI := MonObj.ofRepresentableBy P F hP
    letI := MonObj.ofRepresentableBy Q F' hQ
    IsMonHom (adj.representableByCompIso e hP hQ).hom := by
  let _ := MonObj.ofRepresentableBy P F hP
  let _ := MonObj.ofRepresentableBy Q F' hQ
  rw [isMonHom_iff_forall_one_comp_mul_comp]
  intro T
  let E := adj.homEquiv T P
  have hone : E.symm 1 = 1 := adj.homEquiv_symm_one
  have hmul (a b : T ⟶ R.obj P) : E.symm (a * b) = E.symm a * E.symm b :=
    adj.homEquiv_symm_mul a b
  let i := (adj.representableByCompIso e hP hQ).hom
  have hc (a : T ⟶ Q) : hP.homEquiv' (E.symm (a ≫ i)) =
      e.hom.app (op T) (hQ.homEquiv' a) :=
    adj.homEquiv'_comp_representableByCompIso_hom e hP hQ a
  constructor
  · apply E.symm.injective
    apply hP.homEquiv'.injective
    rw [hc, hone, hP.homEquiv'_one, hQ.homEquiv'_one, map_one]
  · intro a b
    apply E.symm.injective
    apply hP.homEquiv'.injective
    rw [hc, hmul, hP.homEquiv'_mul, hc, hc, hQ.homEquiv'_mul, map_mul]

variable [BraidedCategory C] [BraidedCategory D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  {F : Dᵒᵖ ⥤ CommGrpCat.{w}} {F' : Cᵒᵖ ⥤ CommGrpCat.{w}}
  (e : F' ≅ L.op ⋙ F) {P : D} {Q : C}
  (hP : (F ⋙ CategoryTheory.forget CommGrpCat).RepresentableBy P)
  (hQ : (F' ⋙ CategoryTheory.forget CommGrpCat).RepresentableBy Q)

/-- The representation comparison preserves the monoid structures induced by the represented
commutative group presheaves. -/
theorem isMonHom_representableByCompIso_commGrp [R.Monoidal] :
    letI := CommGrpObj.ofRepresentableBy P F hP
    letI := CommGrpObj.ofRepresentableBy Q F' hQ
    IsMonHom (adj.representableByCompIso e hP hQ).hom := by
  let U := forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat.{w}
  let e' := Functor.isoWhiskerRight e U ≪≫ Functor.associator ..
  -- Forgetting to types through `U` is definitionally the same as forgetting directly.
  let hP' : ((F ⋙ U) ⋙ CategoryTheory.forget MonCat).RepresentableBy P := hP
  let hQ' : ((F' ⋙ U) ⋙ CategoryTheory.forget MonCat).RepresentableBy Q := hQ
  have he : (adj.representableByCompIso e hP hQ).hom =
      (adj.representableByCompIso e' hP' hQ').hom := by
    apply (adj.homEquiv Q P).symm.injective
    apply hP.homEquiv'.injective
    rw [adj.homEquiv'_representableByCompIso_hom e hP hQ]
    have h := adj.homEquiv'_representableByCompIso_hom e' hP' hQ'
    refine Eq.trans ?_ h.symm
    simp only [e', Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Category.comp_id]
    -- The forgetful functors leave the underlying homomorphism unchanged.
    rfl
  rw [he]
  -- The monoid structures of the represented groups are the ones induced by `F ⋙ U`
  -- and `F' ⋙ U`.
  exact adj.isMonHom_representableByCompIso e' hP' hQ'

variable [R.Braided]

include adj in
/-- The comparison of represented commutative group presheaves as internal groups. -/
def representableByCompCommGrpIso :
    letI := CommGrpObj.ofRepresentableBy P F hP
    letI := CommGrpObj.ofRepresentableBy Q F' hQ
    CommGrp.mk Q ≅ R.mapCommGrp.obj (CommGrp.mk P) :=
  letI := CommGrpObj.ofRepresentableBy P F hP
  letI := CommGrpObj.ofRepresentableBy Q F' hQ
  letI := adj.isMonHom_representableByCompIso_commGrp e hP hQ
  CommGrp.mkIso' (adj.representableByCompIso e hP hQ)

/-- Forgetting the group structure recovers the comparison of representatives. -/
theorem representableByCompCommGrpIso_forget :
    letI := CommGrpObj.ofRepresentableBy P F hP
    letI := CommGrpObj.ofRepresentableBy Q F' hQ
    (CommGrp.forget _).mapIso (adj.representableByCompCommGrpIso e hP hQ) =
      adj.representableByCompIso e hP hQ := by
  let _ := CommGrpObj.ofRepresentableBy P F hP
  let _ := CommGrpObj.ofRepresentableBy Q F' hQ
  let _ := adj.isMonHom_representableByCompIso_commGrp e hP hQ
  apply Iso.ext
  exact CommGrp.mkIso'_hom_hom_hom_hom (adj.representableByCompIso e hP hQ)

/-- The forward map of the group comparison is the comparison of representatives. -/
@[simp]
theorem representableByCompCommGrpIso_hom_hom_hom_hom :
    letI := CommGrpObj.ofRepresentableBy P F hP
    letI := CommGrpObj.ofRepresentableBy Q F' hQ
    (adj.representableByCompCommGrpIso e hP hQ).hom.hom.hom.hom =
      (adj.representableByCompIso e hP hQ).hom :=
  congrArg Iso.hom (adj.representableByCompCommGrpIso_forget e hP hQ)

/-- The inverse map of the group comparison is the inverse comparison of representatives. -/
@[simp]
theorem representableByCompCommGrpIso_inv_hom_hom_hom :
    letI := CommGrpObj.ofRepresentableBy P F hP
    letI := CommGrpObj.ofRepresentableBy Q F' hQ
    (adj.representableByCompCommGrpIso e hP hQ).inv.hom.hom.hom =
      (adj.representableByCompIso e hP hQ).inv :=
  congrArg Iso.inv (adj.representableByCompCommGrpIso_forget e hP hQ)

end CategoryTheory.Adjunction
