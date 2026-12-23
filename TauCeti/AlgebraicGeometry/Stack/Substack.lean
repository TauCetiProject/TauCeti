/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Immersion
public import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty

/-!
# Substacks

A *substack* of a stack in groupoids `X` over schemes is a strictly full one: a class of objects of
the fibres of `X` which is closed under isomorphism and pullback, and which contains an object as
soon as it contains its pullbacks along the arrows of an fppf covering sieve. The full subgroupoids
on these objects form a stack in groupoids `Z.toStack`, with a fully faithful inclusion
`Z.ι : Z.toStack ⟶ X`. The substack is *open*, *closed* or *locally closed* if `Z.ι` is an open
immersion, a closed immersion or an immersion (Stacks, Definition 100.9.9). Two substacks are equal
when they have the same objects, so equivalent stacks can be different substacks.

A morphism `f : Y ⟶ X` which is fully faithful on fibres has a *range*, the substack of the objects
of `X` isomorphic to a value of `f`, and `f` is an equivalence onto its range followed by the
inclusion. The range is the only substack with this property. An immersion is fully faithful on
fibres, and its range is locally closed; this is the factorization of Stacks, Lemma 100.9.10. It
follows that substacks of `X` are the same as morphisms to `X` fully faithful on fibres, up to
equivalence over `X`, with the locally closed substacks corresponding to the immersions, and the
open and closed ones to the open and closed immersions.

Stacks asks in addition that a substack of an algebraic stack be an algebraic stack. Here `X` is any
stack in groupoids, and nothing is required of `Z.toStack` beyond the condition on `Z.ι`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Substack`: substacks of a stack in groupoids, ordered by inclusion.
* `TauCeti.AlgebraicGeometry.Substack.toStack`, `TauCeti.AlgebraicGeometry.Substack.ι`: the stack in
  groupoids of a substack and its inclusion.
* `TauCeti.AlgebraicGeometry.Substack.IsOpen`, `TauCeti.AlgebraicGeometry.Substack.IsClosed`,
  `TauCeti.AlgebraicGeometry.Substack.IsLocallyClosed`: open, closed and locally closed substacks.
* `TauCeti.AlgebraicGeometry.Substack.exists_comp_ι_iso_iff`: a morphism factors through a substack
  exactly when its values belong to it.
* `TauCeti.AlgebraicGeometry.Substack.range`: the range of a morphism fully faithful on fibres.
* `TauCeti.AlgebraicGeometry.Substack.existsUnique_isLocallyClosed_isFiberwiseEquiv`, and its
  variants for open and closed immersions: an immersion factors uniquely as an equivalence onto a
  locally closed substack followed by the inclusion.
* `TauCeti.AlgebraicGeometry.Substack.range_eq_range_iff`: two morphisms fully faithful on fibres
  have the same range exactly when they are equivalent over `X`.
* `TauCeti.AlgebraicGeometry.Substack.comap`: the inverse image of a substack, which is open, closed
  or locally closed when the substack is.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry (Scheme)

universe u

/-- A (strictly full) *substack* of a stack in groupoids `X` over schemes: a property of the objects
of the fibres of `X` which is stable under pullback, invariant under isomorphism, and local for the
fppf topology. -/
structure Substack (X : StackInGroupoids.{u}) extends
    Pseudofunctor.ObjectProperty X.toSchPseudofunctor where
  /-- The pullbacks of an object of a substack belong to it. -/
  isClosedUnderMapObj : toObjectProperty.IsClosedUnderMapObj
  /-- The objects isomorphic to an object of a substack belong to it. -/
  isClosedUnderIsomorphisms : toObjectProperty.IsClosedUnderIsomorphisms
  /-- An object belongs to a substack if its pullbacks along an fppf covering sieve do. -/
  isLocal : toObjectProperty.IsLocal Scheme.fppfTopology

namespace Substack

attribute [instance] isClosedUnderMapObj isClosedUnderIsomorphisms isLocal

variable {X Y Y' : StackInGroupoids.{u}}

/-- Two substacks with the same objects are equal. -/
@[ext]
lemma ext {Z Z' : Substack X}
    (h : ∀ ⦃T : Scheme.{u}⦄ (x : X.toSchPseudofunctor.obj (.mk (op T))),
      Z.prop _ x ↔ Z'.prop _ x) : Z = Z' := by
  obtain ⟨⟨P⟩, _, _, _⟩ := Z
  obtain ⟨⟨P'⟩, _, _, _⟩ := Z'
  obtain rfl : P = P' := funext fun S ↦ funext fun x ↦ propext (h (T := S.as.unop) x)
  rfl

/-- Substacks are ordered by inclusion. -/
instance partialOrder : PartialOrder (Substack X) :=
  .lift (fun Z ↦ Z.prop) fun _ _ h ↦ Substack.ext fun _ x ↦ iff_of_eq (congrFun (congrFun h _) x)

lemma le_iff {Z Z' : Substack X} :
    Z ≤ Z' ↔ ∀ ⦃T : Scheme.{u}⦄ (x : X.toSchPseudofunctor.obj (.mk (op T))),
      Z.prop _ x → Z'.prop _ x :=
  ⟨fun h _ x ↦ h _ x, fun h S x ↦ h (T := S.as.unop) x⟩

/-- The largest substack of `X` contains all the objects of `X`. -/
instance orderTop : OrderTop (Substack X) where
  top :=
    { prop _ := ⊤
      isClosedUnderMapObj := ⟨fun _ _ ↦ trivial⟩
      isClosedUnderIsomorphisms := ⟨fun _ ↦ ⟨fun _ _ ↦ trivial⟩⟩
      isLocal := ⟨fun _ _ ↦ trivial⟩ }
  le_top _ _ _ _ := trivial

@[simp]
lemma top_prop {T : Scheme.{u}} (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (⊤ : Substack X).prop _ x :=
  trivial

/-! ### The stack of a substack and its inclusion -/

variable (Z : Substack X)

/-- The stack in groupoids of a substack: its fibre over a scheme is the full subgroupoid of the
fibre of `X` on the objects of the substack. -/
@[expose, simps toSchPseudofunctor]
def toStack : StackInGroupoids.{u} where
  toSchPseudofunctor := Z.toObjectProperty.fullsubcategory
  isGroupoid T := ⟨fun f ↦ isIso_of_fully_faithful (Z.prop (.mk (op T))).ι f⟩
  isStack := inferInstance

/-- The inclusion of a substack of `X` in `X`. -/
@[expose]
def ι : Z.toStack.Hom X :=
  Pseudofunctor.ObjectProperty.ι Z.toObjectProperty

/-- The component of the inclusion of a substack over a scheme is the inclusion of a full
subcategory. -/
@[simp]
lemma ι_app_toFunctor (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (Z.ι.app S).toFunctor = (Z.prop S).ι :=
  (rfl)

/-- The inclusion of a substack is fully faithful on fibres. -/
theorem isFiberwiseFullyFaithful_ι : Z.ι.IsFiberwiseFullyFaithful :=
  (StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff _).2 fun _ ↦ by
    rw [ι_app_toFunctor]
    exact ⟨ObjectProperty.full_ι _, ObjectProperty.faithful_ι _⟩

/-- An object of `X` is isomorphic to one coming from a substack exactly when it belongs to it. -/
lemma essImage_ι_app_iff {T : Scheme.{u}} (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (Z.ι.app (.mk (op T))).toFunctor.essImage x ↔ Z.prop _ x :=
  ⟨fun ⟨z, ⟨e⟩⟩ ↦ (Z.prop _).prop_of_iso e z.property, fun h ↦ ⟨⟨x, h⟩, ⟨Iso.refl _⟩⟩⟩

/-- A substack is *open* if its inclusion is an open immersion (Stacks, Definition 100.9.9). -/
def IsOpen : Prop :=
  Z.ι.IsOpenImmersion

lemma isOpen_iff : Z.IsOpen ↔ Z.ι.IsOpenImmersion :=
  Iff.rfl

/-- A substack is *closed* if its inclusion is a closed immersion (Stacks, Definition 100.9.9). -/
def IsClosed : Prop :=
  Z.ι.IsClosedImmersion

lemma isClosed_iff : Z.IsClosed ↔ Z.ι.IsClosedImmersion :=
  Iff.rfl

/-- A substack is *locally closed* if its inclusion is an immersion (Stacks, Definition 100.9.9). -/
def IsLocallyClosed : Prop :=
  Z.ι.IsImmersion

lemma isLocallyClosed_iff : Z.IsLocallyClosed ↔ Z.ι.IsImmersion :=
  Iff.rfl

variable {Z}

/-- An open substack is locally closed. -/
lemma IsOpen.isLocallyClosed (h : Z.IsOpen) : Z.IsLocallyClosed :=
  StackInGroupoids.Hom.IsOpenImmersion.isImmersion h

/-- A closed substack is locally closed. -/
lemma IsClosed.isLocallyClosed (h : Z.IsClosed) : Z.IsLocallyClosed :=
  StackInGroupoids.Hom.IsClosedImmersion.isImmersion h

/-! ### Factorization of morphisms through a substack -/

section Lift

variable (Z) (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (h : ∀ ⦃T : Scheme.{u}⦄ (y : Y.toSchPseudofunctor.obj (.mk (op T))),
    Z.prop _ ((f.app _).toFunctor.obj y))

/-- A morphism whose values belong to a substack factors through it. -/
def lift : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor :=
  Z.toObjectProperty.lift f fun S y ↦ h (T := S.as.unop) y

/-- The factorization of `f` through a substack, followed by the inclusion, is `f`. -/
def liftCompι : Z.lift f h ≫ Z.ι ≅ f :=
  Z.toObjectProperty.liftCompι f _

/-- The object of `X` underlying the value at `y` of the factorization of `f` through a substack is
`f y`. -/
@[simp]
lemma lift_app_toFunctor_obj_obj (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : Y.toSchPseudofunctor.obj S) :
    (((Z.lift f h).app S).toFunctor.obj y).obj = (f.app S).toFunctor.obj y :=
  Z.toObjectProperty.lift_app_toFunctor_obj_obj f _ S y

variable {f} in
/-- A morphism `f : Y ⟶ X` factors through a substack exactly when all its values belong to the
substack. -/
theorem exists_comp_ι_iso_iff :
    (∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor, Nonempty (g ≫ Z.ι ≅ f)) ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : Y.toSchPseudofunctor.obj (.mk (op T))),
        Z.prop _ ((f.app _).toFunctor.obj y) :=
  ⟨fun ⟨g, ⟨e⟩⟩ _ y ↦ (Z.prop _).prop_of_iso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e _)).app y)
      ((g.app _).toFunctor.obj y).property,
    fun h ↦ ⟨Z.lift f h, ⟨Z.liftCompι f h⟩⟩⟩

end Lift

/-! ### The range of a fully faithful morphism -/

section Range

variable (f : Y.Hom X) (hf : f.IsFiberwiseFullyFaithful)

/-- The *range* of a morphism `f : Y ⟶ X` which is fully faithful on fibres: the substack of the
objects of `X` isomorphic to a value of `f`. Membership is local because `Y` is a stack. -/
def range : Substack X where
  toObjectProperty := f.essImageObjectProperty
  isClosedUnderMapObj := inferInstance
  isClosedUnderIsomorphisms := inferInstance
  isLocal :=
    have hf := (StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff f).1 hf
    have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (f.app S).toFunctor.Full := (hf S.as.unop).1
    have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (f.app S).toFunctor.Faithful := (hf S.as.unop).2
    inferInstance

/-- An object of `X` belongs to the range of `f` when it is isomorphic to a value of `f`. -/
@[simp]
lemma range_prop_iff {S : LocallyDiscrete Scheme.{u}ᵒᵖ} (x : X.toSchPseudofunctor.obj S) :
    (range f hf).prop S x ↔ (f.app S).toFunctor.essImage x :=
  iff_of_eq (congrFun (Pseudofunctor.StrongTrans.essImageObjectProperty_prop f S) x)

/-- The range of the inclusion of a substack is the substack. -/
@[simp]
lemma range_ι (Z : Substack X) : range Z.ι Z.isFiberwiseFullyFaithful_ι = Z :=
  Substack.ext fun _ x ↦ (range_prop_iff _ _ x).trans (Z.essImage_ι_app_iff x)

/-- For a morphism of stacks in setoids induced by a monomorphism `α : F ⟶ G` of fppf sheaves, the
range consists of the sections of `G` in the image of `α`. -/
lemma range_ofSheafMap_prop_iff {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (α : F ⟶ G)
    (hα : StackInGroupoids.Hom.IsFiberwiseFullyFaithful (StackInGroupoids.ofSheafMap α))
    {T : Scheme.{u}} (M : (StackInGroupoids.ofSheaf G).toSchPseudofunctor.obj (.mk (op T))) :
    (range (StackInGroupoids.ofSheafMap α) hα).prop _ M ↔
      ∃ s, α.hom.app (op T) s = StackInGroupoids.ofSheaf.objEquiv G T M := by
  refine (range_prop_iff _ _ M).trans ⟨fun ⟨N, ⟨e⟩⟩ ↦
    ⟨StackInGroupoids.ofSheaf.objEquiv F T N, ?_⟩, fun ⟨s, hs⟩ ↦
    ⟨(StackInGroupoids.ofSheaf.objEquiv F T).symm s, ⟨eqToIso ?_⟩⟩⟩
  · rw [← StackInGroupoids.ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj,
      IsDiscrete.eq_of_hom e.hom]
  · refine (StackInGroupoids.ofSheaf.objEquiv G T).injective ?_
    rw [StackInGroupoids.ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj, Equiv.apply_symm_apply, hs]

/-- The range of `f` is contained in a substack exactly when the values of `f` belong to it. -/
lemma range_le_iff :
    range f hf ≤ Z ↔ ∀ ⦃T : Scheme.{u}⦄ (y : Y.toSchPseudofunctor.obj (.mk (op T))),
      Z.prop _ ((f.app _).toFunctor.obj y) :=
  le_iff.trans ⟨fun h _ y ↦
      h _ ((range_prop_iff f hf _).2 ((f.app _).toFunctor.obj_mem_essImage y)),
    fun h _ x hx ↦
      let ⟨y, ⟨e⟩⟩ := (range_prop_iff f hf x).1 hx
      (Z.prop _).prop_of_iso e (h y)⟩

/-- The morphism from `Y` to the range of `f : Y ⟶ X`. -/
def toRange : Y.toSchPseudofunctor ⟶ (range f hf).toStack.toSchPseudofunctor :=
  (range f hf).lift f fun _ y ↦ (range_prop_iff f hf _).2 ((f.app _).toFunctor.obj_mem_essImage y)

/-- The morphism to the range of `f`, followed by the inclusion, is `f`. -/
def toRangeCompι : toRange f hf ≫ (range f hf).ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f) :=
  (range f hf).liftCompι f _

variable {f hf}

/-- Let `f : Y ⟶ X` be fully faithful on fibres, with values in a substack `Z`. If every object of
`Z` is isomorphic to a value of `f`, then the factorization of `f` through `Z` is an equivalence. -/
theorem isFiberwiseEquiv_of_comp_ι_iso (hf : f.IsFiberwiseFullyFaithful)
    {g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor}
    (e : g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) (h : Z ≤ range f hf) :
    StackInGroupoids.Hom.IsFiberwiseEquiv g := by
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T ↦ ?_
  have := ((StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff f).1 hf T).1
  have := ((StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff f).1 hf T).2
  -- Over `T`, the functor `g ⋙ ι` is isomorphic to `f`.
  let i : (g.app (.mk (op T))).toFunctor ⋙ (Z.prop (.mk (op T))).ι ≅
      (f.app (.mk (op T))).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e _)
  have hfull : ((g.app (.mk (op T))).toFunctor ⋙ (Z.prop (.mk (op T))).ι).Full := .of_iso i.symm
  have hfaithful : ((g.app (.mk (op T))).toFunctor ⋙ (Z.prop (.mk (op T))).ι).Faithful :=
    .of_iso i.symm
  exact
    { full := @Functor.Full.of_comp_faithful _ _ _ _ _ _ (g.app (.mk (op T))).toFunctor _ hfull
        (ObjectProperty.faithful_ι _)
      faithful := .of_comp _ (Z.prop (.mk (op T))).ι
      essSurj := ⟨fun z ↦ by
        obtain ⟨y, ⟨a⟩⟩ := (range_prop_iff f hf _).1 (le_iff.1 h z.obj z.property)
        exact ⟨y, ⟨(Z.prop (.mk (op T))).isoMk (i.app y ≪≫ a)⟩⟩⟩ }

variable (f hf) in
/-- A morphism which is fully faithful on fibres is an equivalence onto its range. -/
theorem isFiberwiseEquiv_toRange : StackInGroupoids.Hom.IsFiberwiseEquiv (toRange f hf) :=
  isFiberwiseEquiv_of_comp_ι_iso hf (toRangeCompι f hf) le_rfl

/-- **Uniqueness of the range.** If `f` is an equivalence onto a substack `Z` followed by the
inclusion of `Z`, then `Z` is the range of `f`. -/
theorem eq_range_of_comp_ι_iso {g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor}
    (hg : StackInGroupoids.Hom.IsFiberwiseEquiv g)
    (e : g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) : Z = range f hf := by
  refine le_antisymm (le_iff.2 fun T x hx ↦ ?_)
    ((range_le_iff f hf).2 ((Z.exists_comp_ι_iso_iff).1 ⟨g, ⟨e⟩⟩))
  have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff g).1 hg T
  let z : Z.toStack.toSchPseudofunctor.obj (.mk (op T)) := ⟨x, hx⟩
  let G := (g.app (.mk (op T))).toFunctor
  exact (range_prop_iff f _ x).2 ⟨G.objPreimage z,
    ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op T)))).app _).symm ≪≫
      (Z.prop _).ι.mapIso (G.objObjPreimageIso z)⟩⟩

/-- **Substacks and fully faithful morphisms.** Two morphisms `f : Y ⟶ X` and `f' : Y' ⟶ X` which
are fully faithful on fibres have the same range exactly when they are equivalent over `X`. -/
theorem range_eq_range_iff {f' : Y'.Hom X} {hf' : f'.IsFiberwiseFullyFaithful} :
    range f hf = range f' hf' ↔
      ∃ e : Y.toSchPseudofunctor ⟶ Y'.toSchPseudofunctor,
        StackInGroupoids.Hom.IsFiberwiseEquiv e ∧
          Nonempty (e ≫ f' ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he, ⟨i⟩⟩ ↦ ?_⟩
  · -- Compose the factorization of `f` through the range of `f'` with an inverse of `toRange f'`.
    obtain ⟨g, ⟨i⟩⟩ := (exists_comp_ι_iso_iff (range f' hf') (f := f)).2
      ((range_le_iff f hf).1 h.le)
    have hg := isFiberwiseEquiv_of_comp_ι_iso hf i h.ge
    have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((toRange f' hf').app S).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 (isFiberwiseEquiv_toRange f' hf') S.as.unop
    have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (g.app S).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hg S.as.unop
    let E := (toRange f' hf').equivalenceOfIsEquivalence
    exact ⟨g ≫ E.inv, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T ↦ inferInstance,
      ⟨whiskerLeftIso _ (toRangeCompι f' hf').symm ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso g ((α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _) ≪≫ i⟩⟩
  · refine (eq_range_of_comp_ι_iso (he.comp (isFiberwiseEquiv_toRange f' hf')) ?_).symm
    exact α_ _ _ _ ≪≫ whiskerLeftIso e (toRangeCompι f' hf') ≪≫ i

end Range

/-! ### Immersions and locally closed substacks -/

section Immersion

variable (f : Y.Hom X) (hf : f.IsFiberwiseFullyFaithful)

/-- For a property `P` of morphisms of algebraic spaces, the inclusion of the range of `f` has the
representable property `P` exactly when `f` does. -/
theorem representableProperty_range_ι_iff (P : MorphismProperty SchemePresheaf.{u}) :
    RepresentableProperty P (range f hf).ι ↔ RepresentableProperty P f :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((toRange f hf).app S).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 (isFiberwiseEquiv_toRange f hf) S.as.unop
  (representableProperty_iff_of_sourceEquiv (toRange f hf) (toRangeCompι f hf).symm).symm

/-- The range of `f` is an open substack exactly when `f` is an open immersion. -/
@[simp]
theorem isOpen_range_iff : (range f hf).IsOpen ↔ f.IsOpenImmersion := by
  rw [isOpen_iff, StackInGroupoids.Hom.isOpenImmersion_iff_representableProperty,
    StackInGroupoids.Hom.isOpenImmersion_iff_representableProperty,
    representableProperty_range_ι_iff]

/-- The range of `f` is a closed substack exactly when `f` is a closed immersion. -/
@[simp]
theorem isClosed_range_iff : (range f hf).IsClosed ↔ f.IsClosedImmersion := by
  rw [isClosed_iff, StackInGroupoids.Hom.isClosedImmersion_iff_representableProperty,
    StackInGroupoids.Hom.isClosedImmersion_iff_representableProperty,
    representableProperty_range_ι_iff]

/-- The range of `f` is a locally closed substack exactly when `f` is an immersion. -/
@[simp]
theorem isLocallyClosed_range_iff : (range f hf).IsLocallyClosed ↔ f.IsImmersion := by
  rw [isLocallyClosed_iff, StackInGroupoids.Hom.isImmersion_iff_representableProperty,
    StackInGroupoids.Hom.isImmersion_iff_representableProperty,
    representableProperty_range_ι_iff]

variable {f}

/-- **Immersions and locally closed substacks** (Stacks, Lemma 100.9.10). An immersion `f : Y ⟶ X`
factors as an equivalence onto a locally closed substack followed by its inclusion, for a unique
substack of `X`. -/
theorem existsUnique_isLocallyClosed_isFiberwiseEquiv (hf : f.IsImmersion) :
    ∃! Z : Substack X, Z.IsLocallyClosed ∧
      ∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
        StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
          Nonempty (g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  ⟨range f hf.isFiberwiseFullyFaithful, ⟨(isLocallyClosed_range_iff f _).2 hf, toRange f _,
    isFiberwiseEquiv_toRange f _, ⟨toRangeCompι f _⟩⟩,
    fun _ ⟨_, _, hg, ⟨e⟩⟩ ↦ eq_range_of_comp_ι_iso hg e⟩

/-- **Open immersions and open substacks.** An open immersion factors as an equivalence onto an open
substack followed by its inclusion, for a unique substack. -/
theorem existsUnique_isOpen_isFiberwiseEquiv (hf : f.IsOpenImmersion) :
    ∃! Z : Substack X, Z.IsOpen ∧
      ∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
        StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
          Nonempty (g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  ⟨range f hf.isImmersion.isFiberwiseFullyFaithful, ⟨(isOpen_range_iff f _).2 hf, toRange f _,
    isFiberwiseEquiv_toRange f _, ⟨toRangeCompι f _⟩⟩,
    fun _ ⟨_, _, hg, ⟨e⟩⟩ ↦ eq_range_of_comp_ι_iso hg e⟩

/-- **Closed immersions and closed substacks.** A closed immersion factors as an equivalence onto a
closed substack followed by its inclusion, for a unique substack. -/
theorem existsUnique_isClosed_isFiberwiseEquiv (hf : f.IsClosedImmersion) :
    ∃! Z : Substack X, Z.IsClosed ∧
      ∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
        StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
          Nonempty (g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  ⟨range f hf.isImmersion.isFiberwiseFullyFaithful, ⟨(isClosed_range_iff f _).2 hf, toRange f _,
    isFiberwiseEquiv_toRange f _, ⟨toRangeCompι f _⟩⟩,
    fun _ ⟨_, _, hg, ⟨e⟩⟩ ↦ eq_range_of_comp_ι_iso hg e⟩

/-- The largest substack is open. -/
lemma isOpen_top : (⊤ : Substack X).IsOpen := by
  rw [eq_range_of_comp_ι_iso (Z := ⊤) (f := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (hf := StackInGroupoids.Hom.isFiberwiseFullyFaithful_id X) (g := (⊤ : Substack X).lift (𝟙 _)
      fun _ _ ↦ trivial) ?_ (liftCompι _ _ _), isOpen_range_iff]
  · exact StackInGroupoids.Hom.isOpenImmersion_id X
  · exact isFiberwiseEquiv_of_comp_ι_iso (StackInGroupoids.Hom.isFiberwiseFullyFaithful_id X)
      (liftCompι _ _ _) (le_iff.2 fun _ x _ ↦
        (range_prop_iff _ _ x).2 ⟨x, ⟨Iso.refl _⟩⟩)

end Immersion

/-! ### Inverse images -/

section Comap

variable (f : Y.Hom X) (Z : Substack X)

/-- The *inverse image* of a substack `Z` of `X` under `f : Y ⟶ X`: the substack of the objects of
`Y` whose image under `f` belongs to `Z`. -/
def comap : Substack Y where
  prop S := (Z.prop S).inverseImage (f.app S).toFunctor
  isClosedUnderMapObj := ⟨fun {_ _ y} hy g ↦
    (Z.prop _).prop_of_iso (f.naturalityObjIso g y).symm (Z.map_obj hy g)⟩
  isClosedUnderIsomorphisms := ⟨fun _ ↦ inferInstance⟩
  isLocal := ⟨fun {_ y _} hR h ↦ Z.isLocal.prop_of_covering hR fun _ g hg ↦
    (Z.prop _).prop_of_iso (f.naturalityObjIso g.op.toLoc y) (h g hg)⟩

/-- An object belongs to the inverse image of `Z` when its image belongs to `Z`. -/
@[simp]
lemma comap_prop_iff {S : LocallyDiscrete Scheme.{u}ᵒᵖ} (y : Y.toSchPseudofunctor.obj S) :
    (Z.comap f).prop S y ↔ Z.prop S ((f.app S).toFunctor.obj y) :=
  Iff.rfl

/-- The inverse image of `Z` under `f` is the range of the projection `Y ×_X Z ⟶ Y`. -/
theorem range_twoFiberProduct_fst :
    range (Y := StackInGroupoids.twoFiberProduct f Z.ι) (Stack.twoFiberProduct.fst.{u + 1, u} f Z.ι)
      (StackInGroupoids.twoFiberProduct.isFiberwiseFullyFaithful_fst f Z.ι
        Z.isFiberwiseFullyFaithful_ι) = Z.comap f :=
  Substack.ext fun _ y ↦ (range_prop_iff _ _ y).trans ⟨fun ⟨w, ⟨e⟩⟩ ↦ (Z.prop _).prop_of_iso
      (w.iso.symm ≪≫ (f.app _).toFunctor.mapIso e) w.snd.property,
    fun h ↦ ⟨⟨y, ⟨_, h⟩, Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩

variable {Z}

/-- The inverse image of an open substack is open. -/
theorem IsOpen.comap (h : Z.IsOpen) : (Z.comap f).IsOpen := by
  rw [← range_twoFiberProduct_fst]
  exact (isOpen_range_iff (Y := StackInGroupoids.twoFiberProduct f Z.ι) _ _).2
    (StackInGroupoids.twoFiberProduct.isOpenImmersion_fst f Z.ι h)

/-- The inverse image of a closed substack is closed. -/
theorem IsClosed.comap (h : Z.IsClosed) : (Z.comap f).IsClosed := by
  rw [← range_twoFiberProduct_fst]
  exact (isClosed_range_iff (Y := StackInGroupoids.twoFiberProduct f Z.ι) _ _).2
    (StackInGroupoids.twoFiberProduct.isClosedImmersion_fst f Z.ι h)

/-- The inverse image of a locally closed substack is locally closed. -/
theorem IsLocallyClosed.comap (h : Z.IsLocallyClosed) : (Z.comap f).IsLocallyClosed := by
  rw [← range_twoFiberProduct_fst]
  exact (isLocallyClosed_range_iff (Y := StackInGroupoids.twoFiberProduct f Z.ι) _ _).2
    (StackInGroupoids.twoFiberProduct.isImmersion_fst f Z.ι h)

end Comap

end Substack

end TauCeti.AlgebraicGeometry
