/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import TauCeti.Algebra.Category.ModuleCat.Kernels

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

/-- An arrow `f : Y ⟶ op ∗` of the opposite category lies in the right ideal `I` exactly when
`f.unop`, as an element of `A`, does. Like the comparison lemmas above, this is a `simp↓` lemma:
`simp` would otherwise first rewrite the type of `f` inside the membership statement, after which
the lemma no longer matches. -/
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

section Transport

/-! The left and right versions of the comparison of cyclic modules with quotients of representables
are instances of one construction, for a functor `G` from modules over a ring to modules over a
preadditive category. -/

universe v w

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {C : Type w} [Category.{v} C] [Preadditive C] (G : ModuleCat.{u} R ⥤ ModCat.{u} C)
  [G.PreservesZeroMorphisms] [PreservesColimitsOfShape WalkingParallelPair G]
  {P : ModCat.{u} C} (e : G.obj (ModuleCat.of R M) ≅ P) (p : Submodule R M)

/-- If `G` preserves cokernels and `e` identifies `G(M)` with `P`, then `G(M ⧸ p)` is the quotient
of `P` by the image of `G(p)`. -/
private def mapQuotientIso :
    G.obj (ModuleCat.of R (M ⧸ p)) ≅
      cokernel (ModCat.Submodule.range (G.map (ModuleCat.ofHom p.subtype) ≫ e.hom)).ι :=
  G.mapIso (ModuleCat.cokernelSubtypeIso p).symm ≪≫ PreservesCokernel.iso _ _ ≪≫
    (cokernelCompIsIso _ _).symm ≪≫ (ModCat.Submodule.cokernelRangeIso _).symm

/-- The comparison `mapQuotientIso G e p` matches the two quotient maps. -/
private theorem map_mkQ_comp_mapQuotientIso_hom :
    G.map (ModuleCat.ofHom p.mkQ) ≫ (mapQuotientIso G e p).hom =
      e.hom ≫ cokernel.π
        (ModCat.Submodule.range (G.map (ModuleCat.ofHom p.subtype) ≫ e.hom)).ι := by
  rw [mapQuotientIso, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, Iso.symm_hom,
    ModuleCat.ofHom_mkQ_cokernelSubtypeIso_inv]
  simp

/-- The compatibility square of `mapQuotientIso G e p`, evaluated at an element `x` of `G(M)`. -/
private theorem mapQuotientIso_hom_hom_app_apply (X : Cᵒᵖ)
    (x : (G.obj (ModuleCat.of R M)).obj.obj X) :
    (mapQuotientIso G e p).hom.hom.app X ((G.map (ModuleCat.ofHom p.mkQ)).hom.app X x) =
      (cokernel.π (ModCat.Submodule.range (G.map (ModuleCat.ofHom p.subtype) ≫ e.hom)).ι).hom.app X
        (e.hom.hom.app X x) := by
  simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app X)
      (map_mkQ_comp_mapQuotientIso_hom G e p)) x

end Transport

/-- The cyclic right module `A ⧸ I` corresponds to the quotient of `Hom(∗, -)` by the right
ideal `I`. -/
def moduleCatMulOppositeEquivModCatOpQuotientIso (I : Submodule Aᵐᵒᵖ A) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj (ModuleCat.of Aᵐᵒᵖ (A ⧸ I)) ≅
      cokernel I.yonedaSingleObjOp.ι :=
  mapQuotientIso (moduleCatMulOppositeEquivModCatOp.{u} A).functor
    (moduleCatMulOppositeEquivModCatOpRegularIso A) I

/-- The comparison `I.moduleCatMulOppositeEquivModCatOpQuotientIso` matches the two quotient
maps: it sends the class of `a` in `A ⧸ I` to the class of the arrow `op a`. -/
@[reassoc]
theorem map_mkQ_comp_moduleCatMulOppositeEquivModCatOpQuotientIso_hom (I : Submodule Aᵐᵒᵖ A) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.map (ModuleCat.ofHom I.mkQ) ≫
        I.moduleCatMulOppositeEquivModCatOpQuotientIso.hom =
      (moduleCatMulOppositeEquivModCatOpRegularIso A).hom ≫ cokernel.π I.yonedaSingleObjOp.ι :=
  map_mkQ_comp_mapQuotientIso_hom _ _ I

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
  (mapQuotientIso_hom_hom_app_apply _ (moduleCatMulOppositeEquivModCatOpRegularIso A) I X a).trans
    (congrArg ((cokernel.π I.yonedaSingleObjOp.ι).hom.app X).hom
      (moduleCatMulOppositeEquivModCatOpRegularIso_hom_hom_app_hom_apply X a))

/-- The cyclic left module `A ⧸ K` corresponds to the quotient of `Hom(-, ∗)` by the left
ideal `K`. -/
def moduleCatEquivModCatQuotientIso (K : Ideal A) :
    (moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A (A ⧸ K)) ≅
      cokernel K.yonedaSingleObj.ι :=
  mapQuotientIso (moduleCatEquivModCat.{u} A).functor (moduleCatEquivModCatSelfIso A) K

/-- The comparison `K.moduleCatEquivModCatQuotientIso` matches the two quotient maps: it sends the
class of `a` in `A ⧸ K` to the class of the arrow `op a`. -/
@[reassoc]
theorem map_mkQ_comp_moduleCatEquivModCatQuotientIso_hom (K : Ideal A) :
    (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom (Submodule.mkQ K)) ≫
        K.moduleCatEquivModCatQuotientIso.hom =
      (moduleCatEquivModCatSelfIso A).hom ≫ cokernel.π K.yonedaSingleObj.ι :=
  map_mkQ_comp_mapQuotientIso_hom _ _ K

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
  (mapQuotientIso_hom_hom_app_apply _ (moduleCatEquivModCatSelfIso A) K X a).trans
    (congrArg ((cokernel.π K.yonedaSingleObj.ι).hom.app X).hom
      (moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X a))

end Submodule
