/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# One-sided ideals of a ring as submodules of representables

A ring `A` enters the theory of modules over preadditive categories as the one-object category
`SingleObj Aᵐᵒᵖ`, whose unique object we write `∗`. Left `A`-modules are modules over it
(`TauCeti.moduleCatEquivModCat`), and the regular left module `A` is the representable `Hom(-, ∗)`;
right `A`-modules are modules over its opposite (`TauCeti.moduleCatMulOppositeEquivModCatOp`), and
the regular right module `A` is the representable `Hom(∗, -)`.

Through `MulOpposite.op : A → Aᵐᵒᵖ = End ∗`, a left ideal `K` of `A` becomes a submodule of
`Hom(-, ∗)` (`Submodule.yonedaSingleObj`) and a right ideal `I` a submodule of `Hom(∗, -)`
(`Submodule.yonedaSingleObjOp`). The cyclic modules `A ⧸ K` and `A ⧸ I` correspond to the
cokernels of their inclusions (`Submodule.moduleCatEquivModCatQuotientIso`,
`Submodule.moduleCatMulOppositeEquivModCatOpQuotientIso`). Results about cyclic modules over a
preadditive category, stated for quotients of representables, transfer along this dictionary to
cyclic modules over rings.

## Main definitions

* `TauCeti.moduleCatMulOppositeEquivModCatOpRegularIso`: the regular right module `A` corresponds to
  the representable `Hom(∗, -)`.
* `Submodule.yonedaSingleObj`, `Submodule.yonedaSingleObjOp`: a left ideal as a submodule of
  `Hom(-, ∗)`, and a right ideal as a submodule of `Hom(∗, -)`.
* `Submodule.moduleCatEquivModCatQuotientIso`,
  `Submodule.moduleCatMulOppositeEquivModCatOpQuotientIso`: the cyclic modules `A ⧸ K` and `A ⧸ I`
  correspond to the quotients of the representables by these submodules.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti

universe u

variable {A : Type u} [Ring A]

namespace TauCeti

variable (A) in
/-- The regular right module `A` corresponds to the right representable `Hom(∗, -)` of
`SingleObj Aᵐᵒᵖ`: an element `a` goes to the arrow `op a : ∗ ⟶ ∗`, viewed in the opposite
category. -/
def moduleCatMulOppositeEquivModCatOpRegularIso :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj (ModuleCat.of Aᵐᵒᵖ A) ≅
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)ᵒᵖ).obj (op (SingleObj.star Aᵐᵒᵖ)) :=
  (moduleCatMulOppositeEquivModCatOp.{u} A).functor.mapIso
      (MulOpposite.opLinearEquiv Aᵐᵒᵖ).toModuleIso ≪≫
    moduleCatMulOppositeEquivModCatOpSelfIso A

/-- The comparison `moduleCatMulOppositeEquivModCatOpRegularIso A` sends `a` to the arrow `op a`,
viewed in the opposite category. -/
@[simp↓]
theorem moduleCatMulOppositeEquivModCatOpRegularIso_hom_hom_app_hom_apply
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) (a : A) :
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of A)
      (Y := AddCommGrpCat.of (X.unop ⟶ op (SingleObj.star Aᵐᵒᵖ)))
      ((moduleCatMulOppositeEquivModCatOpRegularIso A).hom.hom.app X) a =
        Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := X.unop.unop) (MulOpposite.op a) := by
  rw [moduleCatMulOppositeEquivModCatOpRegularIso, Iso.trans_hom, Functor.mapIso_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatMulOppositeEquivModCatOp_functor_map_hom_app]
  -- The first factor is `MulOpposite.op`, and the self-isomorphism sends `op a` to its opposite.
  exact moduleCatMulOppositeEquivModCatOpSelfIso_hom_hom_app_hom_apply A X (MulOpposite.op a)

/-- The inverse of `moduleCatMulOppositeEquivModCatOpRegularIso A` sends an arrow `f` to the
element `unop f.unop` of `A`. -/
@[simp↓]
theorem moduleCatMulOppositeEquivModCatOpRegularIso_inv_hom_app_hom_apply
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) (f : X.unop ⟶ op (SingleObj.star Aᵐᵒᵖ)) :
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of (X.unop ⟶ op (SingleObj.star Aᵐᵒᵖ)))
      (Y := AddCommGrpCat.of A) ((moduleCatMulOppositeEquivModCatOpRegularIso A).inv.hom.app X) f =
        MulOpposite.unop (f.unop : Aᵐᵒᵖ) := by
  rw [moduleCatMulOppositeEquivModCatOpRegularIso, Iso.trans_inv, Functor.mapIso_inv,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatMulOppositeEquivModCatOp_functor_map_hom_app]
  -- The self-isomorphism sends `f` to `f.unop`, and the second factor is `MulOpposite.unop`.
  exact congrArg MulOpposite.unop
    (moduleCatMulOppositeEquivModCatOpSelfIso_inv_hom_app_hom_apply A X f)

end TauCeti

namespace Submodule

/-- A right ideal `I` of `A` as a submodule of the right representable `Hom(∗, -)` of
`SingleObj Aᵐᵒᵖ`: the arrows `op a` with `a ∈ I`. -/
def yonedaSingleObjOp (I : Submodule Aᵐᵒᵖ A) :
    ModCat.Submodule ((ModCat.yoneda (SingleObj Aᵐᵒᵖ)ᵒᵖ).obj (op (SingleObj.star Aᵐᵒᵖ))) :=
  ModCat.Submodule.range ((moduleCatMulOppositeEquivModCatOp.{u} A).functor.map
    (ModuleCat.ofHom I.subtype) ≫ (moduleCatMulOppositeEquivModCatOpRegularIso A).hom)

/-- A left ideal `K` of `A` as a submodule of the left representable `Hom(-, ∗)` of
`SingleObj Aᵐᵒᵖ`: the arrows `op a` with `a ∈ K`. -/
def yonedaSingleObj (K : Ideal A) :
    ModCat.Submodule ((ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ)) :=
  ModCat.Submodule.range ((moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom K.subtype) ≫
    (moduleCatEquivModCatSelfIso A).hom)

/-- The map defining `I.yonedaSingleObjOp` sends `i ∈ I` to the arrow `op i : ∗ ⟶ ∗`, viewed in
the opposite category. -/
private theorem yonedaSingleObjOp_hom_app (I : Submodule Aᵐᵒᵖ A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (i : I) :
    ((moduleCatMulOppositeEquivModCatOp.{u} A).functor.map (ModuleCat.ofHom I.subtype) ≫
      (moduleCatMulOppositeEquivModCatOpRegularIso A).hom).hom.app X i =
        Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := X.unop.unop) (MulOpposite.op (i : A)) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatMulOppositeEquivModCatOp_functor_map_hom_app]
  -- `I.subtype` sends `i` to `(i : A)`, which the regular comparison sends to `op i`.
  exact moduleCatMulOppositeEquivModCatOpRegularIso_hom_hom_app_hom_apply X (i : A)

/-- The map defining `K.yonedaSingleObj` sends `k ∈ K` to the arrow `op k : ∗ ⟶ ∗`. -/
private theorem yonedaSingleObj_hom_app (K : Ideal A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (k : K) :
    ((moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom K.subtype) ≫
      (moduleCatEquivModCatSelfIso A).hom).hom.app X k = (MulOpposite.op (k : A) : Aᵐᵒᵖ) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatEquivModCat_functor_map_hom_app]
  -- `K.subtype` sends `k` to `(k : A)`, which the self-isomorphism sends to `op k`.
  exact moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X (k : A)

/-- An arrow `f : ∗ ⟶ Z` lies in the right ideal `I` exactly when `f`, as an element of `A`,
does. -/
theorem op_mem_yonedaSingleObjOp_iff (I : Submodule Aᵐᵒᵖ A) {Z : SingleObj Aᵐᵒᵖ}
    (f : SingleObj.star Aᵐᵒᵖ ⟶ Z) :
    f.op ∈ I.yonedaSingleObjOp.carrier (op (op Z)) ↔ MulOpposite.unop (f : Aᵐᵒᵖ) ∈ I := by
  refine (ModCat.Submodule.mem_range _).trans ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, ?_⟩⟩
  · obtain rfl := Quiver.Hom.op_inj ((yonedaSingleObjOp_hom_app I _ a).symm.trans ha)
    exact a.property
  · exact yonedaSingleObjOp_hom_app I _ ⟨_, h⟩

/-- An arrow `g : Z ⟶ ∗` lies in the left ideal `K` exactly when `g`, as an element of `A`,
does. -/
theorem mem_yonedaSingleObj_iff (K : Ideal A) {Z : SingleObj Aᵐᵒᵖ}
    (g : Z ⟶ SingleObj.star Aᵐᵒᵖ) :
    g ∈ K.yonedaSingleObj.carrier (op Z) ↔ MulOpposite.unop (g : Aᵐᵒᵖ) ∈ K := by
  refine (ModCat.Submodule.mem_range _).trans ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, ?_⟩⟩
  · obtain rfl := (yonedaSingleObj_hom_app K _ a).symm.trans ha
    exact a.property
  · exact yonedaSingleObj_hom_app K _ ⟨_, h⟩

/-- The quotient map `M → M ⧸ p` is the cokernel projection of the inclusion of `p` followed by
the comparison of that cokernel with `M ⧸ p` that defines the quotient isomorphisms below. -/
private theorem ofHom_mkQ_eq_cokernel_π_comp {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] (p : Submodule R M) :
    ModuleCat.ofHom p.mkQ = cokernel.π (ModuleCat.ofHom p.subtype) ≫
      (ModuleCat.cokernelIsoRangeQuotient _ ≪≫
        (Submodule.quotEquivOfEq _ _ p.range_subtype).toModuleIso).symm.inv := by
  rw [Iso.symm_inv, Iso.trans_hom, ← Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  ext x
  simp

/-- The cyclic right module `A ⧸ I` corresponds to the quotient of `Hom(∗, -)` by the right
ideal `I`. -/
def moduleCatMulOppositeEquivModCatOpQuotientIso (I : Submodule Aᵐᵒᵖ A) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj (ModuleCat.of Aᵐᵒᵖ (A ⧸ I)) ≅
      cokernel I.yonedaSingleObjOp.ι :=
  (moduleCatMulOppositeEquivModCatOp.{u} A).functor.mapIso
      (ModuleCat.cokernelIsoRangeQuotient _ ≪≫
        (Submodule.quotEquivOfEq _ _ I.range_subtype).toModuleIso).symm ≪≫
    PreservesCokernel.iso _ _ ≪≫ (cokernelCompIsIso _ _).symm ≪≫
      (ModCat.Submodule.cokernelRangeIso _).symm

/-- The comparison `I.moduleCatMulOppositeEquivModCatOpQuotientIso` matches the two quotient
maps: it sends the class of `a` in `A ⧸ I` to the class of the arrow `op a`. -/
@[reassoc]
theorem map_mkQ_comp_moduleCatMulOppositeEquivModCatOpQuotientIso_hom (I : Submodule Aᵐᵒᵖ A) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.map (ModuleCat.ofHom I.mkQ) ≫
        I.moduleCatMulOppositeEquivModCatOpQuotientIso.hom =
      (moduleCatMulOppositeEquivModCatOpRegularIso A).hom ≫ cokernel.π I.yonedaSingleObjOp.ι := by
  rw [moduleCatMulOppositeEquivModCatOpQuotientIso, ofHom_mkQ_eq_cokernel_π_comp, Iso.trans_hom,
    Functor.mapIso_hom, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp [yonedaSingleObjOp]

/-- The comparison `I.moduleCatMulOppositeEquivModCatOpQuotientIso` sends the class of `a` in
`A ⧸ I` to the class of the arrow `op a`. -/
@[simp↓]
theorem moduleCatMulOppositeEquivModCatOpQuotientIso_hom_hom_app_mk (I : Submodule Aᵐᵒᵖ A)
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) (a : A) :
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of (A ⧸ I))
      (Y := (cokernel I.yonedaSingleObjOp.ι).obj.obj X)
      (I.moduleCatMulOppositeEquivModCatOpQuotientIso.hom.hom.app X) (Submodule.Quotient.mk a) =
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of (X.unop ⟶ op (SingleObj.star Aᵐᵒᵖ)))
      ((cokernel.π I.yonedaSingleObjOp.ι).hom.app X)
      (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := X.unop.unop) (MulOpposite.op a)) := by
  -- Evaluate the compatibility square at `a`, viewed in the value of the regular module at `X`.
  have h := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app X)
    (map_mkQ_comp_moduleCatMulOppositeEquivModCatOpQuotientIso_hom I))
    (show ((moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj (ModuleCat.of Aᵐᵒᵖ A)).obj.obj X
      from a)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h
  -- Composites of group homomorphisms evaluate as composite functions.
  exact h.trans (congrArg ((cokernel.π I.yonedaSingleObjOp.ι).hom.app X).hom
    (moduleCatMulOppositeEquivModCatOpRegularIso_hom_hom_app_hom_apply X a))

/-- The cyclic left module `A ⧸ K` corresponds to the quotient of `Hom(-, ∗)` by the left
ideal `K`. -/
def moduleCatEquivModCatQuotientIso (K : Ideal A) :
    (moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A (A ⧸ K)) ≅
      cokernel K.yonedaSingleObj.ι :=
  (moduleCatEquivModCat.{u} A).functor.mapIso
      (ModuleCat.cokernelIsoRangeQuotient _ ≪≫
        (Submodule.quotEquivOfEq _ _ K.range_subtype).toModuleIso).symm ≪≫
    PreservesCokernel.iso _ _ ≪≫ (cokernelCompIsIso _ _).symm ≪≫
      (ModCat.Submodule.cokernelRangeIso _).symm

/-- The comparison `K.moduleCatEquivModCatQuotientIso` matches the two quotient maps: it sends the
class of `a` in `A ⧸ K` to the class of the arrow `op a`. -/
@[reassoc]
theorem map_mkQ_comp_moduleCatEquivModCatQuotientIso_hom (K : Ideal A) :
    (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom (Submodule.mkQ K)) ≫
        K.moduleCatEquivModCatQuotientIso.hom =
      (moduleCatEquivModCatSelfIso A).hom ≫ cokernel.π K.yonedaSingleObj.ι := by
  rw [moduleCatEquivModCatQuotientIso, ofHom_mkQ_eq_cokernel_π_comp, Iso.trans_hom,
    Functor.mapIso_hom, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp [yonedaSingleObj]

/-- The comparison `K.moduleCatEquivModCatQuotientIso` sends the class of `a` in `A ⧸ K` to the
class of the arrow `op a`. -/
@[simp↓]
theorem moduleCatEquivModCatQuotientIso_hom_hom_app_mk (K : Ideal A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ)
    (a : A) :
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of (A ⧸ K))
      (Y := (cokernel K.yonedaSingleObj.ι).obj.obj X)
      (K.moduleCatEquivModCatQuotientIso.hom.hom.app X) (Submodule.Quotient.mk a) =
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of (X.unop ⟶ SingleObj.star Aᵐᵒᵖ))
      ((cokernel.π K.yonedaSingleObj.ι).hom.app X) (MulOpposite.op a : Aᵐᵒᵖ) := by
  -- Evaluate the compatibility square at `a`, viewed in the value of the regular module at `X`.
  have h := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app X)
    (map_mkQ_comp_moduleCatEquivModCatQuotientIso_hom K))
    (show ((moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A A)).obj.obj X from a)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h
  -- Composites of group homomorphisms evaluate as composite functions.
  exact h.trans (congrArg ((cokernel.π K.yonedaSingleObj.ι).hom.app X).hom
    (moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X a))

end Submodule
