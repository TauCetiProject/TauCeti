/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import TauCeti.CategoryTheory.Preadditive.ModCat.QuotientModule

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
`Submodule.moduleCatMulOppositeEquivModCatOpQuotientIso`), by the general comparison
`CategoryTheory.Functor.mapQuotientIso` for functors preserving cokernels. Results about cyclic
modules over a preadditive category, stated for quotients of representables, transfer along this
dictionary to cyclic modules over rings.

## Main definitions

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
  exact moduleCatMulOppositeEquivModCatOpRegularIso_hom_hom_app_hom_apply A X (i : A)

/-- The map defining `K.yonedaSingleObj` sends `k ∈ K` to the arrow `op k : ∗ ⟶ ∗`. -/
private theorem yonedaSingleObj_hom_app (K : Ideal A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (k : K) :
    ((moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom K.subtype) ≫
      (moduleCatEquivModCatSelfIso A).hom).hom.app X k = (MulOpposite.op (k : A) : Aᵐᵒᵖ) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatEquivModCat_functor_map_hom_app]
  -- `K.subtype` sends `k` to `(k : A)`, which the self-isomorphism sends to `op k`.
  exact moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X (k : A)

/-- An arrow `f : Y ⟶ op ∗` of the opposite category lies in the right ideal `I` exactly when
`f.unop`, as an element of `A`, does. Like the comparison lemmas
`moduleCatMulOppositeEquivModCatOpRegularIso_hom_hom_app_hom_apply` and its siblings in
`TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic`, this is a `simp↓` lemma: `simp` would
otherwise first rewrite the type of `f` inside the membership statement, after which the lemma no
longer matches. -/
@[simp↓]
theorem mem_yonedaSingleObjOp_iff (I : Submodule Aᵐᵒᵖ A) {Y : (SingleObj Aᵐᵒᵖ)ᵒᵖ}
    (f : Y ⟶ op (SingleObj.star Aᵐᵒᵖ)) :
    f ∈ I.yonedaSingleObjOp.carrier (op Y) ↔ MulOpposite.unop (f.unop : Aᵐᵒᵖ) ∈ I := by
  refine (ModCat.Submodule.mem_range _).trans ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, ?_⟩⟩
  · obtain rfl := (yonedaSingleObjOp_hom_app I _ a).symm.trans ha
    exact a.property
  · exact yonedaSingleObjOp_hom_app I _ ⟨_, h⟩

/-- An arrow `f : ∗ ⟶ Z` lies in the right ideal `I` exactly when `f`, as an element of `A`,
does. -/
theorem op_mem_yonedaSingleObjOp_iff (I : Submodule Aᵐᵒᵖ A) {Z : SingleObj Aᵐᵒᵖ}
    (f : SingleObj.star Aᵐᵒᵖ ⟶ Z) :
    f.op ∈ I.yonedaSingleObjOp.carrier (op (op Z)) ↔ MulOpposite.unop (f : Aᵐᵒᵖ) ∈ I :=
  I.mem_yonedaSingleObjOp_iff f.op

/-- An arrow `g : Z ⟶ ∗` lies in the left ideal `K` exactly when `g`, as an element of `A`,
does. -/
@[simp↓]
theorem mem_yonedaSingleObj_iff (K : Ideal A) {Z : SingleObj Aᵐᵒᵖ}
    (g : Z ⟶ SingleObj.star Aᵐᵒᵖ) :
    g ∈ K.yonedaSingleObj.carrier (op Z) ↔ MulOpposite.unop (g : Aᵐᵒᵖ) ∈ K := by
  refine (ModCat.Submodule.mem_range _).trans ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, ?_⟩⟩
  · obtain rfl := (yonedaSingleObj_hom_app K _ a).symm.trans ha
    exact a.property
  · exact yonedaSingleObj_hom_app K _ ⟨_, h⟩

/-- The cyclic right module `A ⧸ I` corresponds to the quotient of `Hom(∗, -)` by the right
ideal `I`. -/
def moduleCatMulOppositeEquivModCatOpQuotientIso (I : Submodule Aᵐᵒᵖ A) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj (ModuleCat.of Aᵐᵒᵖ (A ⧸ I)) ≅
      cokernel I.yonedaSingleObjOp.ι :=
  (moduleCatMulOppositeEquivModCatOp.{u} A).functor.mapQuotientIso
    (moduleCatMulOppositeEquivModCatOpRegularIso A) I

/-- The comparison `I.moduleCatMulOppositeEquivModCatOpQuotientIso` matches the two quotient
maps: it sends the class of `a` in `A ⧸ I` to the class of the arrow `op a`. -/
@[reassoc (attr := simp)]
theorem map_mkQ_comp_moduleCatMulOppositeEquivModCatOpQuotientIso_hom (I : Submodule Aᵐᵒᵖ A) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.map (ModuleCat.ofHom I.mkQ) ≫
        I.moduleCatMulOppositeEquivModCatOpQuotientIso.hom =
      (moduleCatMulOppositeEquivModCatOpRegularIso A).hom ≫ cokernel.π I.yonedaSingleObjOp.ι :=
  Functor.map_mkQ_comp_mapQuotientIso_hom _ _ I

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
      (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := X.unop.unop) (MulOpposite.op a)) :=
  -- The functor sends `I.mkQ` to the quotient map on values, and the regular comparison sends `a`
  -- to `op a`.
  (Functor.mapQuotientIso_hom_hom_app_apply _ (moduleCatMulOppositeEquivModCatOpRegularIso A) I X
    a).trans
    (congrArg ((cokernel.π I.yonedaSingleObjOp.ι).hom.app X).hom
      (moduleCatMulOppositeEquivModCatOpRegularIso_hom_hom_app_hom_apply A X a))

/-- The cyclic left module `A ⧸ K` corresponds to the quotient of `Hom(-, ∗)` by the left
ideal `K`. -/
def moduleCatEquivModCatQuotientIso (K : Ideal A) :
    (moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A (A ⧸ K)) ≅
      cokernel K.yonedaSingleObj.ι :=
  (moduleCatEquivModCat.{u} A).functor.mapQuotientIso (moduleCatEquivModCatSelfIso A) K

/-- The comparison `K.moduleCatEquivModCatQuotientIso` matches the two quotient maps: it sends the
class of `a` in `A ⧸ K` to the class of the arrow `op a`. -/
@[reassoc (attr := simp)]
theorem map_mkQ_comp_moduleCatEquivModCatQuotientIso_hom (K : Ideal A) :
    (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom (Submodule.mkQ K)) ≫
        K.moduleCatEquivModCatQuotientIso.hom =
      (moduleCatEquivModCatSelfIso A).hom ≫ cokernel.π K.yonedaSingleObj.ι :=
  Functor.map_mkQ_comp_mapQuotientIso_hom _ _ K

/-- The comparison `K.moduleCatEquivModCatQuotientIso` sends the class of `a` in `A ⧸ K` to the
class of the arrow `op a`. -/
@[simp↓]
theorem moduleCatEquivModCatQuotientIso_hom_hom_app_mk (K : Ideal A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ)
    (a : A) :
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of (A ⧸ K))
      (Y := (cokernel K.yonedaSingleObj.ι).obj.obj X)
      (K.moduleCatEquivModCatQuotientIso.hom.hom.app X) (Submodule.Quotient.mk a) =
    AddCommGrpCat.Hom.hom (X := AddCommGrpCat.of (X.unop ⟶ SingleObj.star Aᵐᵒᵖ))
      ((cokernel.π K.yonedaSingleObj.ι).hom.app X) (MulOpposite.op a : Aᵐᵒᵖ) :=
  -- The functor sends `K.mkQ` to the quotient map on values, and the self-isomorphism sends `a`
  -- to `op a`.
  (Functor.mapQuotientIso_hom_hom_app_apply _ (moduleCatEquivModCatSelfIso A) K X a).trans
    (congrArg ((cokernel.π K.yonedaSingleObj.ι).hom.app X).hom
      (moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X a))

end Submodule
