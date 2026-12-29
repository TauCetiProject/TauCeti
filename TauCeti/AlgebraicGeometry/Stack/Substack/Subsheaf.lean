/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid
public import TauCeti.AlgebraicGeometry.Stack.Substack.Descent
import TauCeti.CategoryTheory.Sites.IsSheafFor
import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Substacks and invariant subspaces of a presentation

The substacks of the stack of an fppf sheaf `F`, for instance of an algebraic space, are the
subsheaves of `F`. A substack is open, closed or locally closed exactly when the inclusion of the
subsheaf is representable by open immersions, closed immersions or immersions of schemes, that is,
when the subsheaf is an open, closed or locally closed subspace of `F`.

Let `p : U ⟶ X` be a morphism from an fppf sheaf to a stack in groupoids such that every object of
`X` comes fppf locally from a section of `U`, for instance a smooth atlas. Let `R = U ×_X U` be the
sheaf of arrows of the groupoid of isomorphisms of `p`, with source and target `s, t : R ⟶ U`. A
subsheaf `H` of `U` is `R`-invariant if `s⁻¹ H = t⁻¹ H`. Then `Z ↦ U ×_X Z` is a bijection from
the open (closed, locally closed) substacks of `X` to the `R`-invariant open (closed, locally
closed) subspaces of `U` (Stacks, Lemma 100.9.11). For the inverse see
`TauCeti.AlgebraicGeometry.Substack.descentOrderIso`: an object of `X` belongs to the substack of
`H` when all its local lifts to `U` belong to `H`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Substack.toSubfunctor`: the subsheaf of `F` given by a substack of the
  stack of `F`.
* `TauCeti.AlgebraicGeometry.Substack.subsheafOrderIso`: the correspondence between substacks of the
  stack of `F` and subsheaves of `F`.
* `TauCeti.AlgebraicGeometry.Substack.openSubspaceOrderIso`,
  `TauCeti.AlgebraicGeometry.Substack.closedSubspaceOrderIso` and
  `TauCeti.AlgebraicGeometry.Substack.locallyClosedSubspaceOrderIso`: open, closed and locally
  closed substacks of `X` and invariant subspaces of `U`.

## Main results

* `TauCeti.AlgebraicGeometry.Substack.isOpen_iff_presheaf`,
  `TauCeti.AlgebraicGeometry.Substack.isClosed_iff_presheaf` and
  `TauCeti.AlgebraicGeometry.Substack.isLocallyClosed_iff_presheaf`: the kinds of substacks of the
  stack of a sheaf.
* `TauCeti.AlgebraicGeometry.Substack.isInvariant_iff_preimage_eq`: a substack of the stack of `U`
  is invariant exactly when the inverse images of its subsheaf in `R` agree.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids TauCeti.CategoryTheory

universe u

/-! ### Substacks of the stack of a sheaf -/

section Sheaf

variable {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}

/-- The subsheaf of `F` given by a substack `Z` of the stack of `F`: its sections are the sections
of `F` which, as objects of the stack of `F`, belong to `Z`. -/
def toSubfunctor (Z : Substack (ofSheaf F)) : Subfunctor F.obj where
  obj T := {s | Z.prop (.mk T) ((ofSheaf.objEquiv F T.unop).symm s)}
  map {T T'} i s hs := by
    refine (Z.prop _).prop_of_iso (eqToIso ?_) (Z.map_obj hs i.toLoc)
    refine (ofSheaf.objEquiv F T'.unop).injective ?_
    rw [Equiv.apply_symm_apply]
    exact (ofSheaf.objEquiv_map_toFunctor_obj F i.unop _).trans
      (congrArg _ (Equiv.apply_symm_apply _ _))

/-- A section belongs to the subsheaf of `Z` when its object of the stack of `F` belongs to `Z`. -/
theorem mem_toSubfunctor_iff {Z : Substack (ofSheaf F)} {T : Scheme.{u}} {s : F.obj.obj (op T)} :
    s ∈ Z.toSubfunctor.obj (op T) ↔ Z.prop _ ((ofSheaf.objEquiv F T).symm s) :=
  Iff.rfl

/-- The section of `F` given by an object of the stack of `F` belongs to the subsheaf of `Z`
exactly when the object belongs to `Z`. -/
@[simp]
theorem objEquiv_mem_toSubfunctor_iff {Z : Substack (ofSheaf F)} {T : Scheme.{u}}
    {x : (ofSheaf F).toSchPseudofunctor.obj (.mk (op T))} :
    ofSheaf.objEquiv F T x ∈ Z.toSubfunctor.obj (op T) ↔ Z.prop _ x := by
  rw [mem_toSubfunctor_iff, Equiv.symm_apply_apply]

/-- The correspondence between substacks and subsheaves preserves and reflects inclusions. -/
@[simp]
theorem toSubfunctor_le_iff {Z Z' : Substack (ofSheaf F)} :
    Z.toSubfunctor ≤ Z'.toSubfunctor ↔ Z ≤ Z' := by
  refine ⟨fun h ↦ le_iff.2 fun T x hx ↦ ?_, fun h T s hs ↦ le_iff.1 h (T := T.unop) _ hs⟩
  exact objEquiv_mem_toSubfunctor_iff.1 (h _ (objEquiv_mem_toSubfunctor_iff.2 hx))

/-- A substack of the stack of `F` is determined by its subsheaf. -/
@[simp]
theorem toSubfunctor_inj {Z Z' : Substack (ofSheaf F)} :
    Z.toSubfunctor = Z'.toSubfunctor ↔ Z = Z' := by
  rw [le_antisymm_iff, toSubfunctor_le_iff, toSubfunctor_le_iff, ← le_antisymm_iff]

/-- The subsheaf of the largest substack is `F`. -/
@[simp]
theorem toSubfunctor_top : (⊤ : Substack (ofSheaf F)).toSubfunctor = ⊤ := by
  ext T s
  exact iff_of_true (mem_toSubfunctor_iff.2 (top_prop _)) (Set.mem_univ _)

/-- The subsheaf of the inverse image of a substack under the morphism of stacks induced by `α` is
the inverse image under `α`. -/
@[simp]
theorem toSubfunctor_comap_ofSheafMap (α : F ⟶ G) (Z : Substack (ofSheaf G)) :
    (Z.comap (ofSheafMap α)).toSubfunctor = Z.toSubfunctor.preimage α.hom := by
  ext ⟨T⟩ s
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_toSubfunctor_iff, comap_prop_iff,
    ← objEquiv_mem_toSubfunctor_iff, ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj,
    Equiv.apply_symm_apply]

/-- The subfunctor of `F` given by a substack is a sheaf for the fppf topology. -/
theorem isSheaf_toSubfunctor (Z : Substack (ofSheaf F)) :
    Presieve.IsSheaf Scheme.fppfTopology Z.toSubfunctor.toFunctor := by
  refine (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1 F.property)).2
    fun ⟨T⟩ s hs ↦ ?_
  refine Z.isLocal.prop_of_covering hs fun V f hf ↦ ?_
  rw [← objEquiv_mem_toSubfunctor_iff, ofSheaf.objEquiv_map_toFunctor_obj, Equiv.apply_symm_apply]
  exact hf

/-- For a morphism `α : F ⟶ G` of fppf sheaves which is fully faithful on fibres, that is, a
monomorphism, the subsheaf of the range of the induced morphism of stacks is the image of `α`. -/
@[simp]
theorem toSubfunctor_range_ofSheafMap (α : F ⟶ G)
    (hα : Hom.IsFiberwiseFullyFaithful (ofSheafMap α)) :
    (range (ofSheafMap α) hα).toSubfunctor = Subfunctor.range α.hom := by
  ext ⟨T⟩ s
  rw [mem_toSubfunctor_iff, range_ofSheafMap_prop_iff, Equiv.apply_symm_apply]
  exact Iff.rfl

variable (F) in
/-- **Substacks of the stack of a sheaf are subsheaves**: the substacks of the stack of an fppf
sheaf `F` correspond to the subfunctors of `F` which are sheaves for the fppf topology. -/
def subsheafOrderIso : Substack (ofSheaf F) ≃o
    {H : Subfunctor F.obj // Presieve.IsSheaf Scheme.fppfTopology H.toFunctor} where
  toFun Z := ⟨Z.toSubfunctor, Z.isSheaf_toSubfunctor⟩
  invFun H :=
    range (Y := ofSheaf ⟨H.val.toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2 H.property⟩)
      (ofSheafMap ⟨H.val.ι⟩) ((Hom.isFiberwiseFullyFaithful_ofSheafMap_iff _).2
        (Sheaf.Hom.mono_of_presheaf_mono _ _ _))
  left_inv Z := le_antisymm (toSubfunctor_le_iff.1 (by simp)) (toSubfunctor_le_iff.1 (by simp))
  right_inv H := Subtype.ext (by simp)
  map_rel_iff' := toSubfunctor_le_iff

@[simp]
theorem coe_subsheafOrderIso_apply (Z : Substack (ofSheaf F)) :
    (subsheafOrderIso F Z).val = Z.toSubfunctor :=
  (rfl)

@[simp]
theorem toSubfunctor_subsheafOrderIso_symm
    (H : {H : Subfunctor F.obj // Presieve.IsSheaf Scheme.fppfTopology H.toFunctor}) :
    ((subsheafOrderIso F).symm H).toSubfunctor = H.val := by
  rw [← coe_subsheafOrderIso_apply, OrderIso.apply_symm_apply]

/-- For a property `Q` of morphisms of schemes stable under base change, the inclusion of a substack
`Z` of the stack of `F` is representable by morphisms with `Q` exactly when the inclusion of the
subsheaf of `Z` is. -/
theorem representableProperty_presheaf_ι_iff {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] (Z : Substack (ofSheaf F)) :
    RepresentableProperty Q.presheaf Z.ι ↔ Q.presheaf Z.toSubfunctor.ι := by
  obtain ⟨H, rfl⟩ := (subsheafOrderIso F).symm.surjective Z
  rw [toSubfunctor_subsheafOrderIso_symm]
  exact (representableProperty_range_ι_iff _ _ _).trans
    (representableProperty_presheaf_ofSheafMap_iff _)

/-- A substack of the stack of `F` is open exactly when its subsheaf is an open subspace of `F`. -/
theorem isOpen_iff_presheaf {Z : Substack (ofSheaf F)} :
    Z.IsOpen ↔ MorphismProperty.presheaf @IsOpenImmersion Z.toSubfunctor.ι :=
  Z.isOpen_iff.trans ((Hom.isOpenImmersion_iff_representableProperty _).trans
    Z.representableProperty_presheaf_ι_iff)

/-- A substack of the stack of `F` is closed exactly when its subsheaf is a closed subspace of
`F`. -/
theorem isClosed_iff_presheaf {Z : Substack (ofSheaf F)} :
    Z.IsClosed ↔ MorphismProperty.presheaf @IsClosedImmersion Z.toSubfunctor.ι :=
  Z.isClosed_iff.trans ((Hom.isClosedImmersion_iff_representableProperty _).trans
    Z.representableProperty_presheaf_ι_iff)

/-- A substack of the stack of `F` is locally closed exactly when its subsheaf is a locally closed
subspace of `F`. -/
theorem isLocallyClosed_iff_presheaf {Z : Substack (ofSheaf F)} :
    Z.IsLocallyClosed ↔ MorphismProperty.presheaf @IsImmersion Z.toSubfunctor.ι :=
  Z.isLocallyClosed_iff.trans ((Hom.isImmersion_iff_representableProperty _).trans
    Z.representableProperty_presheaf_ι_iff)

end Sheaf

/-! ### Invariant subspaces of a presentation -/

section Presentation

variable {X : StackInGroupoids.{u}} {U : Sheaf Scheme.fppfTopology.{u} (Type u)}
  (p : (ofSheaf U).Hom X)

/-- The value of `p` at the object of the stack of `U` given by a section `x` is the value of `p` at
`x` used in the definition of the groupoid `p.isomGroupoid`. -/
private theorem app_obj_objEquiv_symm {T : Scheme.{u}} (x : U.obj.obj (op T)) :
    (p.app (.mk (op T))).toFunctor.obj ((ofSheaf.objEquiv U T).symm x) =
      Pseudofunctor.StrongTrans.objApp (P := U.obj) p (a := .mk (op T)) x := by
  rw [ofSheaf.objEquiv_def]
  -- `objApp` is by definition the value of `p` at the object `ofPresheaf.objEquiv.symm x`.
  rfl

/-- An arrow `r` of `p.isomGroupoid` belongs to the inverse image of `W` under the source map
exactly when the object of the stack of `U` given by the source of `r` belongs to `W`. -/
private theorem mem_preimage_s_iff {W : Substack (ofSheaf U)} {T : Scheme.{u}}
    (r : GroupoidObject.IsomArrow (P := U.obj) p (op T)) :
    r ∈ (W.toSubfunctor.preimage p.isomGroupoid.s).obj (op T) ↔
      W.prop _ ((ofSheaf.objEquiv U T).symm r.source) := by
  -- `rw` does not apply here, because `p.isomGroupoid.X` is `U.obj` only after unfolding.
  exact (iff_of_eq (congrArg (· ∈ W.toSubfunctor.obj (op T))
    (GroupoidObject.isom.s_app_apply (P := U.obj) p r))).trans mem_toSubfunctor_iff

/-- An arrow `r` of `p.isomGroupoid` belongs to the inverse image of `W` under the target map
exactly when the object of the stack of `U` given by the target of `r` belongs to `W`. -/
private theorem mem_preimage_t_iff {W : Substack (ofSheaf U)} {T : Scheme.{u}}
    (r : GroupoidObject.IsomArrow (P := U.obj) p (op T)) :
    r ∈ (W.toSubfunctor.preimage p.isomGroupoid.t).obj (op T) ↔
      W.prop _ ((ofSheaf.objEquiv U T).symm r.target) := by
  -- `rw` does not apply here, because `p.isomGroupoid.X` is `U.obj` only after unfolding.
  exact (iff_of_eq (congrArg (· ∈ W.toSubfunctor.obj (op T))
    (GroupoidObject.isom.t_app_apply (P := U.obj) p r))).trans mem_toSubfunctor_iff

/-- A substack `W` of the stack of `U` is invariant under the relation of `p : U ⟶ X` exactly when
the inverse images of its subsheaf under the source and the target of the groupoid
`U ×_X U ⇉ U` agree. -/
theorem isInvariant_iff_preimage_eq (W : Substack (ofSheaf U)) :
    W.IsInvariant p ↔
      W.toSubfunctor.preimage p.isomGroupoid.s = W.toSubfunctor.preimage p.isomGroupoid.t := by
  rw [isInvariant_iff]
  refine ⟨fun h ↦ ?_, fun h T y z e ↦ ?_⟩
  · ext ⟨T⟩ (r : GroupoidObject.IsomArrow (P := U.obj) p (op T))
    exact (mem_preimage_s_iff p r).trans ((h _ _ (eqToIso (app_obj_objEquiv_symm p r.source) ≪≫
      asIso r.hom ≪≫ eqToIso (app_obj_objEquiv_symm p r.target).symm)).trans
        (mem_preimage_t_iff p r).symm)
  · obtain ⟨y, rfl⟩ := (ofSheaf.objEquiv U T).symm.surjective y
    obtain ⟨z, rfl⟩ := (ofSheaf.objEquiv U T).symm.surjective z
    let r : GroupoidObject.IsomArrow (P := U.obj) p (op T) :=
      ⟨y, z, eqToHom (app_obj_objEquiv_symm p y).symm ≫ e.hom ≫
        eqToHom (app_obj_objEquiv_symm p z)⟩
    have hr := congrArg (fun H : Subfunctor p.isomGroupoid.R ↦ r ∈ H.obj (op T)) h
    exact (mem_preimage_s_iff p r).symm.trans ((iff_of_eq hr).trans (mem_preimage_t_iff p r))

/-- The invariance of a substack `W` of the stack of `U` can be tested on any presheaf `R` with a
locally surjective morphism `w` to the arrows of the groupoid `U ×_X U ⇉ U`, for instance on an
étale atlas `R` of the algebraic space `U ×_X U`. -/
theorem isInvariant_iff_preimage_comp_eq {R : SchemePresheaf.{u}} (w : R ⟶ p.isomGroupoid.R)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology w] (W : Substack (ofSheaf U)) :
    W.IsInvariant p ↔ W.toSubfunctor.preimage (w ≫ p.isomGroupoid.s) =
      W.toSubfunctor.preimage (w ≫ p.isomGroupoid.t) :=
  (isInvariant_iff_preimage_eq p W).trans (Subfunctor.preimage_comp_eq_preimage_comp_iff
    ((isSheaf_iff_isSheaf_of_type _ _).1 U.property).isSeparated W.isSheaf_toSubfunctor w).symm

variable [p.IsLocallyEssSurj Scheme.fppfTopology]

section OrderIsoOfIff

variable {A : Substack X → Prop} {B : Subfunctor U.obj → Prop}
  (hB : ∀ H, B H → Presieve.IsSheaf Scheme.fppfTopology H.toFunctor)
  (h : ∀ Z, A Z ↔ B (Z.comap p).toSubfunctor)

/-- The correspondence between the substacks of `X` with a property `A` and the invariant
subfunctors of `U` with a property `B`, if `B` only holds for sheaves, and holds for the subsheaf of
the inverse image of `Z` exactly when `A` holds for `Z`. -/
private def orderIsoOfIff : {Z : Substack X // A Z} ≃o
    {H : Subfunctor U.obj // B H ∧ H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t} :=
  orderIsoOfComap p (fun H ↦ (subsheafOrderIso U).symm ⟨H.val, hB _ H.property.1⟩)
    (fun _ _ ↦ (subsheafOrderIso U).symm.le_iff_le)
    (fun H ↦ by
      rw [isInvariant_iff_preimage_eq, toSubfunctor_subsheafOrderIso_symm]
      exact H.property.2)
    (fun Z H hZ ↦ by
      rw [h, ← hZ, toSubfunctor_subsheafOrderIso_symm]
      exact H.property.1)
    fun Z hZ ↦ ⟨⟨(Z.comap p).toSubfunctor, (h Z).1 hZ,
      (isInvariant_iff_preimage_eq p _).1 (isInvariant_comap p Z)⟩,
        (subsheafOrderIso U).symm_apply_apply (Z.comap p)⟩

private theorem comap_orderIsoOfIff_symm (H : {H : Subfunctor U.obj //
    B H ∧ H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t}) :
    ((orderIsoOfIff p hB h).symm H).val.comap p =
      (subsheafOrderIso U).symm ⟨H.val, hB _ H.property.1⟩ := by
  rw [orderIsoOfIff, comap_orderIsoOfComap_symm]

private theorem coe_orderIsoOfIff_apply (Z : {Z : Substack X // A Z}) :
    (orderIsoOfIff p hB h Z).val = (Z.val.comap p).toSubfunctor := by
  obtain ⟨H, rfl⟩ := (orderIsoOfIff p hB h).symm.surjective Z
  rw [OrderIso.apply_symm_apply, comap_orderIsoOfIff_symm, toSubfunctor_subsheafOrderIso_symm]

end OrderIsoOfIff

/-- **Substacks and invariant subsheaves of a presentation.** Let `p : U ⟶ X` be a morphism from an
fppf sheaf through which the objects of `X` factor fppf locally. The substacks `Z` of `X` correspond
to the subsheaves of `U` which are invariant under `U ×_X U`, by `Z ↦ U ×_X Z`. -/
def invariantSubsheafOrderIso : Substack X ≃o
    {H : Subfunctor U.obj // Presieve.IsSheaf Scheme.fppfTopology H.toFunctor ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t} :=
  OrderIso.Set.univ.symm.trans (orderIsoOfIff p (A := (· ∈ Set.univ)) (fun _ ↦ id)
    fun _ ↦ iff_of_true trivial (isSheaf_toSubfunctor _))

@[simp]
theorem coe_invariantSubsheafOrderIso_apply (Z : Substack X) :
    (invariantSubsheafOrderIso p Z).val = (Z.comap p).toSubfunctor :=
  coe_orderIsoOfIff_apply p _ _ (⟨Z, Set.mem_univ Z⟩ : {Z : Substack X // Z ∈ Set.univ})

/-- The subsheaf of the inverse image in `U` of the substack corresponding to an invariant subsheaf
`H` is `H`. -/
@[simp]
theorem toSubfunctor_comap_invariantSubsheafOrderIso_symm
    (H : {H : Subfunctor U.obj // Presieve.IsSheaf Scheme.fppfTopology H.toFunctor ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t}) :
    (((invariantSubsheafOrderIso p).symm H).comap p).toSubfunctor = H.val := by
  rw [← coe_invariantSubsheafOrderIso_apply, OrderIso.apply_symm_apply]

private theorem isSheaf_of_presheaf {Q : MorphismProperty Scheme.{u}} (H : Subfunctor U.obj)
    (hH : Q.presheaf H.ι) : Presieve.IsSheaf Scheme.fppfTopology H.toFunctor :=
  NatTrans.isSheaf_of_relativelyRepresentable
    ((isSheaf_iff_isSheaf_of_type _ _).1 U.property) hH.rep

/-- **Open substacks and invariant open subspaces of a presentation** (Stacks, Lemma 100.9.11): for
`p : U ⟶ X` through which the objects of `X` factor fppf locally, the open substacks `Z` of `X`
correspond to the open subspaces of `U` which are invariant under `U ×_X U`, by `Z ↦ U ×_X Z`. -/
def openSubspaceOrderIso : {Z : Substack X // Z.IsOpen} ≃o
    {H : Subfunctor U.obj // MorphismProperty.presheaf @IsOpenImmersion H.ι ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t} :=
  orderIsoOfIff p isSheaf_of_presheaf fun Z ↦ (isOpen_comap_iff p Z).symm.trans isOpen_iff_presheaf

@[simp]
theorem coe_openSubspaceOrderIso_apply (Z : {Z : Substack X // Z.IsOpen}) :
    (openSubspaceOrderIso p Z).val = (Z.val.comap p).toSubfunctor :=
  coe_orderIsoOfIff_apply p _ _ Z

/-- The subsheaf of the inverse image in `U` of the open substack corresponding to an invariant
open subspace `H` is `H`. -/
@[simp]
theorem toSubfunctor_comap_openSubspaceOrderIso_symm
    (H : {H : Subfunctor U.obj // MorphismProperty.presheaf @IsOpenImmersion H.ι ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t}) :
    (((openSubspaceOrderIso p).symm H).val.comap p).toSubfunctor = H.val := by
  rw [← coe_openSubspaceOrderIso_apply, OrderIso.apply_symm_apply]

/-- **Closed substacks and invariant closed subspaces of a presentation** (Stacks, Lemma 100.9.11):
for `p : U ⟶ X` through which the objects of `X` factor fppf locally, the closed substacks `Z` of
`X` correspond to the closed subspaces of `U` which are invariant under `U ×_X U`, by
`Z ↦ U ×_X Z`. -/
def closedSubspaceOrderIso : {Z : Substack X // Z.IsClosed} ≃o
    {H : Subfunctor U.obj // MorphismProperty.presheaf @IsClosedImmersion H.ι ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t} :=
  orderIsoOfIff p isSheaf_of_presheaf fun Z ↦
    (isClosed_comap_iff p Z).symm.trans isClosed_iff_presheaf

@[simp]
theorem coe_closedSubspaceOrderIso_apply (Z : {Z : Substack X // Z.IsClosed}) :
    (closedSubspaceOrderIso p Z).val = (Z.val.comap p).toSubfunctor :=
  coe_orderIsoOfIff_apply p _ _ Z

/-- The subsheaf of the inverse image in `U` of the closed substack corresponding to an invariant
closed subspace `H` is `H`. -/
@[simp]
theorem toSubfunctor_comap_closedSubspaceOrderIso_symm
    (H : {H : Subfunctor U.obj // MorphismProperty.presheaf @IsClosedImmersion H.ι ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t}) :
    (((closedSubspaceOrderIso p).symm H).val.comap p).toSubfunctor = H.val := by
  rw [← coe_closedSubspaceOrderIso_apply, OrderIso.apply_symm_apply]

/-- **Locally closed substacks and invariant locally closed subspaces of a presentation** (Stacks,
Lemma 100.9.11): for `p : U ⟶ X` through which the objects of `X` factor fppf locally, the locally
closed substacks `Z` of `X` correspond to the locally closed subspaces of `U` which are invariant
under `U ×_X U`, by `Z ↦ U ×_X Z`. -/
def locallyClosedSubspaceOrderIso : {Z : Substack X // Z.IsLocallyClosed} ≃o
    {H : Subfunctor U.obj // MorphismProperty.presheaf @IsImmersion H.ι ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t} :=
  orderIsoOfIff p isSheaf_of_presheaf fun Z ↦
    (isLocallyClosed_comap_iff p Z).symm.trans isLocallyClosed_iff_presheaf

@[simp]
theorem coe_locallyClosedSubspaceOrderIso_apply (Z : {Z : Substack X // Z.IsLocallyClosed}) :
    (locallyClosedSubspaceOrderIso p Z).val = (Z.val.comap p).toSubfunctor :=
  coe_orderIsoOfIff_apply p _ _ Z

/-- The subsheaf of the inverse image in `U` of the locally closed substack corresponding to an
invariant locally closed subspace `H` is `H`. -/
@[simp]
theorem toSubfunctor_comap_locallyClosedSubspaceOrderIso_symm
    (H : {H : Subfunctor U.obj // MorphismProperty.presheaf @IsImmersion H.ι ∧
      H.preimage p.isomGroupoid.s = H.preimage p.isomGroupoid.t}) :
    (((locallyClosedSubspaceOrderIso p).symm H).val.comap p).toSubfunctor = H.val := by
  rw [← coe_locallyClosedSubspaceOrderIso_apply, OrderIso.apply_symm_apply]

end Presentation

end TauCeti.AlgebraicGeometry.Substack
