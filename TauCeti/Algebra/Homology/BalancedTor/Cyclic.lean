/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Cyclic

/-!
# `Tor₁` of cyclic modules over a ring

For a right ideal `I` and a left ideal `K` of a ring `A`,

  `Tor₁^A(A ⧸ I, A ⧸ K) ≃+ (I ∩ K) ⧸ I K`

(`TauCeti.nonempty_balancedTorOneQuotientEquiv`), where `I K` is the additive subgroup generated
by the products `i * k` with `i ∈ I` and `k ∈ K`. In particular `Tor₁^A(A ⧸ J, A ⧸ J) ≃+ J ⧸ J²`
for a two-sided ideal `J`.

This is the one-object case of the formula for `Tor₁` of cyclic modules over a preadditive
category (`TauCeti.ModCat.torOneCokernelIso`). Under the equivalences `moduleCatEquivModCat` and
`moduleCatMulOppositeEquivModCatOp`, the left ideal `K` becomes a submodule of the representable
`Hom(-, ∗)` of `SingleObj Aᵐᵒᵖ` and the right ideal `I` a submodule of `Hom(∗, -)`, both through
`MulOpposite.op : A → Aᵐᵒᵖ = End ∗`; this turns the product `i * k` in `A` into the composite
`op i ≫ op k` in `SingleObj Aᵐᵒᵖ`. The comparison `TauCeti.balancedTorForgetIso` of `BalancedTor`
with `ModCat.tor` then transports the categorical formula.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Stud. Adv. Math. 38,
  Cambridge University Press, 1994, Exercise 3.1.3, p. 68.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti

variable {A : Type u} [Ring A]

namespace BalancedTorCyclic

variable (A) in
/-- The right regular module `A` corresponds to the right representable `Hom(∗, -)` of
`SingleObj Aᵐᵒᵖ`. -/
private def rightSelfIso :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj (ModuleCat.of Aᵐᵒᵖ A) ≅
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)ᵒᵖ).obj (op (SingleObj.star Aᵐᵒᵖ)) :=
  (moduleCatMulOppositeEquivModCatOp.{u} A).functor.mapIso
      (MulOpposite.opLinearEquiv Aᵐᵒᵖ).toModuleIso ≪≫
    moduleCatMulOppositeEquivModCatOpSelfIso A

/-- The right ideal `I` as a submodule of `Hom(∗, -)`. -/
private def rightIdeal (I : Submodule Aᵐᵒᵖ A) :
    ModCat.Submodule ((ModCat.yoneda (SingleObj Aᵐᵒᵖ)ᵒᵖ).obj (op (SingleObj.star Aᵐᵒᵖ))) :=
  ModCat.Submodule.range ((moduleCatMulOppositeEquivModCatOp.{u} A).functor.map
    (ModuleCat.ofHom I.subtype) ≫ (rightSelfIso A).hom)

/-- The left ideal `K` as a submodule of `Hom(-, ∗)`. -/
private def leftIdeal (K : Ideal A) :
    ModCat.Submodule ((ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ)) :=
  ModCat.Submodule.range ((moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom K.subtype) ≫
    (moduleCatEquivModCatSelfIso A).hom)

/-- `A ⧸ I` corresponds to the quotient of `Hom(∗, -)` by `I`. -/
private def rightQuotientIso (I : Submodule Aᵐᵒᵖ A) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj (ModuleCat.of Aᵐᵒᵖ (A ⧸ I)) ≅
      cokernel (rightIdeal I).ι :=
  (moduleCatMulOppositeEquivModCatOp.{u} A).functor.mapIso
      (ModuleCat.cokernelIsoRangeQuotient _ ≪≫
        (Submodule.quotEquivOfEq _ _ I.range_subtype).toModuleIso).symm ≪≫
    PreservesCokernel.iso _ _ ≪≫ (cokernelCompIsIso _ _).symm ≪≫
      (ModCat.Submodule.cokernelRangeIso _).symm

/-- `A ⧸ K` corresponds to the quotient of `Hom(-, ∗)` by `K`. -/
private def leftQuotientIso (K : Ideal A) :
    (moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A (A ⧸ K)) ≅
      cokernel (leftIdeal K).ι :=
  (moduleCatEquivModCat.{u} A).functor.mapIso
      (ModuleCat.cokernelIsoRangeQuotient _ ≪≫
        (Submodule.quotEquivOfEq _ _ K.range_subtype).toModuleIso).symm ≪≫
    PreservesCokernel.iso _ _ ≪≫ (cokernelCompIsIso _ _).symm ≪≫
      (ModCat.Submodule.cokernelRangeIso _).symm

/-- The map defining `rightIdeal I` sends `i ∈ I` to the arrow `op i : ∗ ⟶ ∗`, viewed in the
opposite category. -/
private theorem rightIdeal_hom_app (I : Submodule Aᵐᵒᵖ A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) (i : I) :
    ((moduleCatMulOppositeEquivModCatOp.{u} A).functor.map (ModuleCat.ofHom I.subtype) ≫
      (rightSelfIso A).hom).hom.app X i =
        Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := X.unop.unop) (MulOpposite.op (i : A)) := by
  rw [rightSelfIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatMulOppositeEquivModCatOp_functor_map_hom_app]
  -- The composite `I.subtype` then `MulOpposite.op` sends `i` to `op i`, and the self-isomorphism
  -- sends `op i` to `Quiver.Hom.op (op i)`; the two sides differ only in how the objects
  -- `AddCommGrpCat.of Aᵐᵒᵖ` and the values of the functor are written.
  exact moduleCatMulOppositeEquivModCatOpSelfIso_hom_hom_app_hom_apply (A := A) X
    (MulOpposite.op (i : A))

/-- The map defining `leftIdeal K` sends `k ∈ K` to the arrow `op k : ∗ ⟶ ∗`. -/
private theorem leftIdeal_hom_app (K : Ideal A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (k : K) :
    ((moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom K.subtype) ≫
      (moduleCatEquivModCatSelfIso A).hom).hom.app X k = (MulOpposite.op (k : A) : Aᵐᵒᵖ) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatEquivModCat_functor_map_hom_app]
  -- `K.subtype` sends `k` to `(k : A)`, which the self-isomorphism sends to `op k`.
  exact moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X (k : A)

variable (I : Submodule Aᵐᵒᵖ A) (K : Ideal A)

/-- An arrow `f : ∗ ⟶ Z` lies in the right ideal `I` exactly when `f`, as an element of `A`,
does. -/
private theorem op_mem_rightIdeal {Z : SingleObj Aᵐᵒᵖ} (f : SingleObj.star Aᵐᵒᵖ ⟶ Z) :
    f.op ∈ (rightIdeal I).carrier (op (op Z)) ↔ MulOpposite.unop (f : Aᵐᵒᵖ) ∈ I := by
  refine (ModCat.Submodule.mem_range _).trans ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, ?_⟩⟩
  · obtain rfl := Quiver.Hom.op_inj ((rightIdeal_hom_app I _ a).symm.trans ha)
    exact a.property
  · exact rightIdeal_hom_app I _ ⟨_, h⟩

/-- An arrow `g : Z ⟶ ∗` lies in the left ideal `K` exactly when `g`, as an element of `A`,
does. -/
private theorem mem_leftIdeal {Z : SingleObj Aᵐᵒᵖ} (g : Z ⟶ SingleObj.star Aᵐᵒᵖ) :
    g ∈ (leftIdeal K).carrier (op Z) ↔ MulOpposite.unop (g : Aᵐᵒᵖ) ∈ K := by
  refine (ModCat.Submodule.mem_range _).trans ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, ?_⟩⟩
  · obtain rfl := (leftIdeal_hom_app K _ a).symm.trans ha
    exact a.property
  · exact leftIdeal_hom_app K _ ⟨_, h⟩

/-- The subgroup of `K` of the categorical formula: the arrows of `K` lying in `I`. -/
private abbrev interSubgroup : AddSubgroup ((leftIdeal K).carrier (op (SingleObj.star Aᵐᵒᵖ))) :=
  (ModCat.yonedaTensorSubgroup (rightIdeal I)
    ((ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ))).comap
      ((leftIdeal K).ι.hom.app (op (SingleObj.star Aᵐᵒᵖ))).hom

/-- An arrow of `K` lies in the subgroup `interSubgroup I K` exactly when, as an element of `A`,
it lies in `I`. -/
private theorem mem_interSubgroup (x : (leftIdeal K).carrier (op (SingleObj.star Aᵐᵒᵖ))) :
    x ∈ interSubgroup I K ↔ MulOpposite.unop (x.val : Aᵐᵒᵖ) ∈ I :=
  -- `ι_hom_app_apply` is transported by `congrArg`, since `rw` cannot match it: the goal
  -- applies `AddCommGrpCat.Hom.hom` on `(leftIdeal K).toModCat`, not on the carrier subtype.
  AddSubgroup.mem_comap.trans <| (congrArg (· ∈ ModCat.yonedaTensorSubgroup (rightIdeal I) _)
    (ModCat.Submodule.ι_hom_app_apply _ _ x)).to_iff.trans <|
      (ModCat.mem_yonedaTensorSubgroup_yoneda_obj_iff (rightIdeal I)
        (Y := SingleObj.star Aᵐᵒᵖ) x.val).trans (op_mem_rightIdeal I _)

/-- The subgroup of `K` of the categorical formula is `I ∩ K` through `MulOpposite.op`. -/
private def interSubgroupEquiv :
    interSubgroup I K ≃+ ↥(I.toAddSubgroup ⊓ K.toAddSubgroup) where
  toFun x := ⟨MulOpposite.unop (x.val.val : Aᵐᵒᵖ),
    AddSubgroup.mem_inf.2 ⟨(mem_interSubgroup I K _).1 x.property,
      (mem_leftIdeal K (Z := SingleObj.star Aᵐᵒᵖ) _).1 x.val.property⟩⟩
  invFun a := ⟨⟨MulOpposite.op a.val,
    (mem_leftIdeal K (Z := SingleObj.star Aᵐᵒᵖ) _).2 (AddSubgroup.mem_inf.1 a.property).right⟩,
      (mem_interSubgroup I K _).2 (AddSubgroup.mem_inf.1 a.property).left⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- An arrow of `K` lies in the subgroup generated by the action of `I` exactly when, as an
element of `A`, it lies in `I K`. -/
private theorem mem_yonedaTensorSubgroup_iff
    (x : (leftIdeal K).carrier (op (SingleObj.star Aᵐᵒᵖ))) :
    x ∈ ModCat.yonedaTensorSubgroup (rightIdeal I) (leftIdeal K).toModCat ↔
      MulOpposite.unop (x.val : Aᵐᵒᵖ) ∈
        AddSubgroup.closure (Set.image2 (· * ·) (I : Set A) (K : Set A)) := by
  -- The composites `f ≫ g` with `f ∈ I` and `g ∈ K` are the products `op (unop f * unop g)`.
  have hs : {h : SingleObj.star Aᵐᵒᵖ ⟶ SingleObj.star Aᵐᵒᵖ | ∃ (Z : SingleObj Aᵐᵒᵖ)
      (f : SingleObj.star Aᵐᵒᵖ ⟶ Z) (g : Z ⟶ SingleObj.star Aᵐᵒᵖ),
        f.op ∈ (rightIdeal I).carrier (op (op Z)) ∧ g ∈ (leftIdeal K).carrier (op Z) ∧
          f ≫ g = h} =
      MulOpposite.opAddEquiv.toAddMonoidHom '' Set.image2 (· * ·) (I : Set A) (K : Set A) := by
    ext h
    refine ⟨fun ⟨Z, f, g, hf, hg, hfg⟩ ↦ ⟨_, Set.mem_image2_of_mem ((op_mem_rightIdeal I f).1 hf)
      ((mem_leftIdeal K g).1 hg), hfg⟩, ?_⟩
    rintro ⟨_, ⟨i, hi, k, hk, rfl⟩, rfl⟩
    exact ⟨SingleObj.star Aᵐᵒᵖ, MulOpposite.op i, MulOpposite.op k, (op_mem_rightIdeal I _).2 hi,
      (mem_leftIdeal K _).2 hk, rfl⟩
  -- As in `mem_interSubgroup`, `ι_hom_app_apply` is transported by `congrArg`.
  refine (AddSubgroup.mem_map_iff_mem ((leftIdeal K).ι_hom_app_injective _)).symm.trans <|
    (congrArg (_ ∈ ·) (ModCat.map_yonedaTensorSubgroup_toModCat _ _)).to_iff.trans <|
      (congrArg (· ∈ _) (ModCat.Submodule.ι_hom_app_apply _ _ x)).to_iff.trans ?_
  rw [hs, ← AddMonoidHom.map_closure]
  exact AddSubgroup.mem_map_equiv

/-- Under `interSubgroupEquiv`, the subgroup generated by the action of `I` on `K` is `I K`. -/
private theorem map_interSubgroupEquiv :
    ((ModCat.yonedaTensorSubgroup (rightIdeal I) (leftIdeal K).toModCat).addSubgroupOf
        (interSubgroup I K)).map (interSubgroupEquiv I K : interSubgroup I K →+ _) =
      (AddSubgroup.closure (Set.image2 (· * ·) (I : Set A) (K : Set A))).addSubgroupOf
        (I.toAddSubgroup ⊓ K.toAddSubgroup) :=
  AddSubgroup.ext fun _ ↦ AddSubgroup.mem_map_equiv.trans <| AddSubgroup.mem_addSubgroupOf.trans <|
    (mem_yonedaTensorSubgroup_iff I K _).trans AddSubgroup.mem_addSubgroupOf.symm

end BalancedTorCyclic

open BalancedTorCyclic in
variable (A) in
/-- **`Tor₁` of cyclic modules**: for a right ideal `I` and a left ideal `K` of a ring `A`,
`Tor₁^A(A ⧸ I, A ⧸ K)` is the quotient of `I ∩ K` by the subgroup `I K` generated by the products
`i * k` with `i ∈ I` and `k ∈ K`.

This is `ModCat.torOneCokernelIso` over the one-object category `SingleObj Aᵐᵒᵖ`, transported along
`balancedTorForgetIso`. See Weibel, *An introduction to homological algebra*, Exercise 3.1.3. -/
theorem nonempty_balancedTorOneQuotientEquiv (I : Submodule Aᵐᵒᵖ A) (K : Ideal A) :
    Nonempty ((((BalancedTor.{u} ℤ A 1).obj (ModuleCat.of Aᵐᵒᵖ (A ⧸ I))).obj
        (ModuleCat.of A (A ⧸ K))) ≃+
      ↥(I.toAddSubgroup ⊓ K.toAddSubgroup) ⧸
        (AddSubgroup.closure (Set.image2 (· * ·) (I : Set A) (K : Set A))).addSubgroupOf
          (I.toAddSubgroup ⊓ K.toAddSubgroup)) :=
  ⟨(((balancedTorForgetIso ℤ A 1).app _).app _ ≪≫
      ((ModCat.tor 1).mapIso (rightQuotientIso I)).app _ ≪≫
        ((ModCat.tor 1).obj _).mapIso (leftQuotientIso K) ≪≫
          ModCat.torOneCokernelIso (rightIdeal I) (leftIdeal K)).addCommGroupIsoToAddEquiv.trans
    (QuotientAddGroup.congr _ _ (interSubgroupEquiv I K) (map_interSubgroupEquiv I K))⟩

end TauCeti
