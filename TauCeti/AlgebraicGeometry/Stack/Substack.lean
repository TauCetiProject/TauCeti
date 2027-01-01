/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Immersion
public import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty
import TauCeti.AlgebraicGeometry.Sites.Fpqc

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
* `TauCeti.AlgebraicGeometry.Substack.existsUnique_isFiberwiseEquiv`: a morphism fully faithful on
  fibres factors uniquely as an equivalence onto a substack followed by the inclusion.
* `TauCeti.AlgebraicGeometry.Substack.existsUnique_isLocallyClosed_isFiberwiseEquiv`, and its
  variants for open and closed immersions: the substack is locally closed for an immersion.
* `TauCeti.AlgebraicGeometry.Substack.ofMono`: the substack of the stack of a scheme given by a
  monomorphism of schemes. It is open, closed or locally closed exactly when the monomorphism is an
  open immersion, a closed immersion or an immersion.
* `TauCeti.AlgebraicGeometry.Substack.range_eq_range_iff`: two morphisms fully faithful on fibres
  have the same range exactly when they are equivalent over `X`.
* `TauCeti.AlgebraicGeometry.Substack.comap`: the inverse image of a substack, which is open, closed
  or locally closed when the substack is.
* `TauCeti.AlgebraicGeometry.Substack.comap_ofMono_of_isPullback`: the inverse image of the substack
  given by a monomorphism is given by its base change.
* `TauCeti.AlgebraicGeometry.Substack.ofLocus`: the substack of the objects which satisfy a
  pointwise condition at every point of the base. It determines the condition, it is open if the
  condition is open on the base of every object, and its inverse images are again given by a
  pointwise condition.
* `TauCeti.AlgebraicGeometry.Substack.kernMap` is right adjoint to inverse image.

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

/-- A substack which contains all the objects over affine schemes contains all objects. -/
theorem eq_top_of_forall_isAffine {Z : Substack X}
    (h : ∀ ⦃T : Scheme.{u}⦄ [_root_.AlgebraicGeometry.IsAffine T]
      (x : X.toSchPseudofunctor.obj (.mk (op T))), Z.prop _ x) : Z = ⊤ := by
  -- Every scheme has an affine open cover.
  refine top_unique (le_iff.2 fun T x _ ↦ Z.isLocal.prop_of_covering
    (Scheme.ofArrows_opens_mem_fppfTopology (fun U : T.affineOpens ↦ (U : T.Opens))
      (_root_.AlgebraicGeometry.iSup_affineOpens_eq_top T)) ?_)
  rintro S f ⟨_, g, _, ⟨U⟩, rfl⟩
  have : _root_.AlgebraicGeometry.IsAffine U.val := U.property
  exact (Z.prop _).prop_of_iso (X.toSchPseudofunctor.compIso U.val.ι.op g.op _ rfl x).symm
    (Z.map_obj (h _) g.op.toLoc)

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

/-- The naturality isomorphisms of the inclusion of a substack are identities. -/
@[simp]
lemma ι_naturality {S T : LocallyDiscrete Scheme.{u}ᵒᵖ} (g : S ⟶ T) :
    Z.ι.naturality g = Iso.refl _ :=
  (rfl)

/-- The inclusion of a substack is fully faithful on fibres. -/
theorem isFiberwiseFullyFaithful_ι : Z.ι.IsFiberwiseFullyFaithful :=
  (StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff _).2 fun _ ↦ by
    rw [ι_app_toFunctor]
    exact ⟨ObjectProperty.full_ι _, ObjectProperty.faithful_ι _⟩

/-- An object of `X` is isomorphic to one coming from a substack exactly when it belongs to it. -/
lemma essImage_ι_app_iff {T : Scheme.{u}} (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (Z.ι.app (.mk (op T))).toFunctor.essImage x ↔ Z.prop _ x :=
  iff_of_eq (congrFun ((ObjectProperty.essImage_ι _).trans (ObjectProperty.isoClosure_eq_self _)) x)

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
def liftCompιIso : Z.lift f h ≫ Z.ι ≅ f :=
  Z.toObjectProperty.liftCompιIso f _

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
    fun h ↦ ⟨Z.lift f h, ⟨Z.liftCompιIso f h⟩⟩⟩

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

/-- The object of `X` underlying the value of `toRange f` at `y` is `f y`. -/
@[simp]
lemma toRange_app_toFunctor_obj_obj (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : Y.toSchPseudofunctor.obj S) :
    (((toRange f hf).app S).toFunctor.obj y).obj = (f.app S).toFunctor.obj y :=
  lift_app_toFunctor_obj_obj _ f _ S y

/-- The morphism to the range of `f`, followed by the inclusion, is `f`. -/
def toRangeCompιIso : toRange f hf ≫ (range f hf).ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f) :=
  (range f hf).liftCompιIso f _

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
  have := ((StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff _).1 Z.isFiberwiseFullyFaithful_ι T).2
  -- Over `T`, the functor `g ⋙ ι` is isomorphic to `f`.
  let i : (g.app (.mk (op T))).toFunctor ⋙ (Z.ι.app (.mk (op T))).toFunctor ≅
      (f.app (.mk (op T))).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e _)
  exact
    { full := .of_comp_faithful_iso i
      faithful := .of_comp_iso i
      essSurj := ⟨fun z ↦ by
        obtain ⟨y, ⟨a⟩⟩ := (range_prop_iff f hf _).1 (le_iff.1 h z.obj z.property)
        exact ⟨y, ⟨(Z.prop (.mk (op T))).isoMk (i.app y ≪≫ a)⟩⟩⟩ }

variable (f hf) in
/-- A morphism which is fully faithful on fibres is an equivalence onto its range. -/
theorem isFiberwiseEquiv_toRange : StackInGroupoids.Hom.IsFiberwiseEquiv (toRange f hf) :=
  isFiberwiseEquiv_of_comp_ι_iso hf (toRangeCompιIso f hf) le_rfl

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
    obtain ⟨e, he, -, ⟨c⟩⟩ := (isFiberwiseEquiv_toRange f' hf').exists_inv
    exact ⟨g ≫ e, hg.comp he,
      ⟨whiskerLeftIso _ (toRangeCompιIso f' hf').symm ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso g ((α_ _ _ _).symm ≪≫ whiskerRightIso c _ ≪≫ λ_ _) ≪≫ i⟩⟩
  · refine (eq_range_of_comp_ι_iso (he.comp (isFiberwiseEquiv_toRange f' hf')) ?_).symm
    exact α_ _ _ _ ≪≫ whiskerLeftIso e (toRangeCompιIso f' hf') ≪≫ i

/-- **Factorization of fully faithful morphisms.** A morphism `f : Y ⟶ X` which is fully faithful on
fibres factors as an equivalence onto a substack followed by its inclusion, for a unique substack
of `X`. -/
theorem existsUnique_isFiberwiseEquiv (hf : f.IsFiberwiseFullyFaithful) :
    ∃! Z : Substack X, ∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
      StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
        Nonempty (g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  ⟨range f hf, ⟨toRange f hf, isFiberwiseEquiv_toRange f hf, ⟨toRangeCompιIso f hf⟩⟩,
    fun _ ⟨_, hg, ⟨e⟩⟩ ↦ eq_range_of_comp_ι_iso hg e⟩

/-- If the range of `f` has a property `P`, the factorization of `f` is also unique among those
through a substack with `P`. -/
theorem existsUnique_and_isFiberwiseEquiv (hf : f.IsFiberwiseFullyFaithful)
    {P : Substack X → Prop} (hP : P (range f hf)) :
    ∃! Z : Substack X, P Z ∧ ∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
      StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
        Nonempty (g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  have h := existsUnique_isFiberwiseEquiv hf
  have h' : ∃ g, StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
      Nonempty (g ≫ (range f hf).ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
    ⟨toRange f hf, isFiberwiseEquiv_toRange f hf, ⟨toRangeCompιIso f hf⟩⟩
  ⟨range f hf, ⟨hP, h'⟩, fun _ hZ ↦ h.unique hZ.2 h'⟩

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
  (representableProperty_iff_of_sourceEquiv (toRange f hf) (toRangeCompιIso f hf).symm).symm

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

/-- The inclusion of the range of `f` is a monomorphism exactly when `f` is. -/
@[simp]
theorem isMonomorphism_range_ι_iff : (range f hf).ι.IsMonomorphism ↔ f.IsMonomorphism := by
  rw [StackInGroupoids.Hom.isMonomorphism_iff_representableProperty,
    StackInGroupoids.Hom.isMonomorphism_iff_representableProperty,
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
  existsUnique_and_isFiberwiseEquiv hf.isFiberwiseFullyFaithful
    ((isLocallyClosed_range_iff f _).2 hf)

/-- **Open immersions and open substacks.** An open immersion factors as an equivalence onto an open
substack followed by its inclusion, for a unique substack. -/
theorem existsUnique_isOpen_isFiberwiseEquiv (hf : f.IsOpenImmersion) :
    ∃! Z : Substack X, Z.IsOpen ∧
      ∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
        StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
          Nonempty (g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  existsUnique_and_isFiberwiseEquiv hf.isImmersion.isFiberwiseFullyFaithful
    ((isOpen_range_iff f _).2 hf)

/-- **Closed immersions and closed substacks.** A closed immersion factors as an equivalence onto a
closed substack followed by its inclusion, for a unique substack. -/
theorem existsUnique_isClosed_isFiberwiseEquiv (hf : f.IsClosedImmersion) :
    ∃! Z : Substack X, Z.IsClosed ∧
      ∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
        StackInGroupoids.Hom.IsFiberwiseEquiv g ∧
          Nonempty (g ≫ Z.ι ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  existsUnique_and_isFiberwiseEquiv hf.isImmersion.isFiberwiseFullyFaithful
    ((isClosed_range_iff f _).2 hf)

/-- The range of the identity is the largest substack. -/
@[simp]
lemma range_id : range (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (StackInGroupoids.Hom.isFiberwiseFullyFaithful_id X) = ⊤ :=
  Substack.ext fun _ x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (range_prop_iff _ _ x).2 ⟨x, ⟨Iso.refl _⟩⟩⟩

/-- The range of a morphism `f` which is fully faithful on fibres is the largest substack exactly
when `f` is an equivalence. -/
@[simp]
theorem range_eq_top_iff {hf : f.IsFiberwiseFullyFaithful} :
    range f hf = ⊤ ↔ f.IsFiberwiseEquiv := by
  have hf' := (StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff f).1 hf
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  refine ⟨fun h T ↦
    { full := (hf' T).1
      faithful := (hf' T).2
      essSurj := ⟨fun x ↦ (range_prop_iff f hf x).1 (h ▸ top_prop x)⟩ }, fun h ↦ ?_⟩
  exact top_unique (le_iff.2 fun T x _ ↦
    (range_prop_iff f hf x).2 ((h T).essSurj.mem_essImage x))

/-- The inclusion of a substack is an equivalence exactly when the substack is the largest one. -/
@[simp]
theorem isFiberwiseEquiv_ι_iff {Z : Substack X} : Z.ι.IsFiberwiseEquiv ↔ Z = ⊤ := by
  rw [← range_eq_top_iff (hf := Z.isFiberwiseFullyFaithful_ι), range_ι]

/-- The largest substack is open. -/
@[simp]
lemma isOpen_top : (⊤ : Substack X).IsOpen := by
  rw [← range_id, isOpen_range_iff]
  exact StackInGroupoids.Hom.isOpenImmersion_id X

/-- The largest substack is closed. -/
@[simp]
lemma isClosed_top : (⊤ : Substack X).IsClosed := by
  rw [← range_id, isClosed_range_iff]
  exact StackInGroupoids.Hom.isClosedImmersion_id X

/-- The largest substack is locally closed. -/
@[simp]
lemma isLocallyClosed_top : (⊤ : Substack X).IsLocallyClosed :=
  isOpen_top.isLocallyClosed

/-- The substack of the stack of `S` given by a monomorphism of schemes `j : U ⟶ S`, for instance by
an immersion: its objects are the morphisms to `S` which factor through `j`. -/
def ofMono {U S : Scheme.{u}} (j : U ⟶ S) [Mono j] : Substack (StackInGroupoids.ofScheme S) :=
  range (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map j))
    ((StackInGroupoids.Hom.isFiberwiseFullyFaithful_ofSheafMap_iff _).2 inferInstance)

section OfMono

variable {S U V : Scheme.{u}} (j : U ⟶ S) [Mono j]

/-- A morphism `T ⟶ S` belongs to the substack given by `j : U ⟶ S` when it factors through `j`. -/
@[simp]
lemma ofMono_prop_iff {T : Scheme.{u}}
    (M : (StackInGroupoids.ofScheme S).toSchPseudofunctor.obj (.mk (op T))) :
    (ofMono j).prop _ M ↔ ∃ t : T ⟶ U, t ≫ j = StackInGroupoids.ofScheme.objEquiv S T M := by
  rw [ofMono, StackInGroupoids.ofScheme.objEquiv_def]
  exact range_ofSheafMap_prop_iff (Scheme.fppfTopology.yoneda.map j) _ M

/-- The substack given by a monomorphism `j` is the range of the morphism of stacks induced by
`j`. -/
lemma ofMono_eq_range :
    ofMono j = range (X := StackInGroupoids.ofScheme S) (Y := StackInGroupoids.ofScheme U)
      (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map j))
      ((StackInGroupoids.Hom.isFiberwiseFullyFaithful_ofSheafMap_iff _).2 inferInstance) :=
  (rfl)

/-- The substack given by a monomorphism of schemes `j` is open exactly when `j` is an open
immersion. -/
@[simp]
theorem isOpen_ofMono_iff : (ofMono j).IsOpen ↔ _root_.AlgebraicGeometry.IsOpenImmersion j :=
  (isOpen_range_iff _ _).trans (StackInGroupoids.isOpenImmersion_ofSheafMap_yoneda_map_iff j)

/-- The substack given by a monomorphism of schemes `j` is closed exactly when `j` is a closed
immersion. -/
@[simp]
theorem isClosed_ofMono_iff : (ofMono j).IsClosed ↔ _root_.AlgebraicGeometry.IsClosedImmersion j :=
  (isClosed_range_iff _ _).trans (StackInGroupoids.isClosedImmersion_ofSheafMap_yoneda_map_iff j)

/-- The substack given by a monomorphism of schemes `j` is locally closed exactly when `j` is an
immersion. -/
@[simp]
theorem isLocallyClosed_ofMono_iff :
    (ofMono j).IsLocallyClosed ↔ _root_.AlgebraicGeometry.IsImmersion j :=
  (isLocallyClosed_range_iff _ _).trans (StackInGroupoids.isImmersion_ofSheafMap_yoneda_map_iff j)

/-- The substack given by a monomorphism of schemes `j` is the largest one exactly when `j` is an
isomorphism. -/
@[simp]
theorem ofMono_eq_top_iff : ofMono j = ⊤ ↔ IsIso j := by
  refine ⟨fun h ↦ ?_, fun _ ↦ top_unique (le_iff.2 fun T M _ ↦ (ofMono_prop_iff j M).2
    ⟨StackInGroupoids.ofScheme.objEquiv S T M ≫ inv j, by simp⟩)⟩
  -- The identity of `S` belongs to the largest substack, so it factors through `j`.
  obtain ⟨t, ht⟩ := (ofMono_prop_iff j ((StackInGroupoids.ofScheme.objEquiv S S).symm (𝟙 S))).1
    (by rw [h]; exact top_prop _)
  rw [Equiv.apply_symm_apply] at ht
  have : IsSplitEpi j := ⟨⟨t, ht⟩⟩
  exact isIso_of_mono_of_isSplitEpi j

variable {j} in
/-- The substack given by `j` is contained in the one given by `k` exactly when `j` factors through
`k`. -/
@[simp]
theorem ofMono_le_ofMono_iff {k : V ⟶ S} [Mono k] :
    ofMono j ≤ ofMono k ↔ ∃ g : U ⟶ V, g ≫ k = j := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ le_iff.2 fun T M hM ↦ ?_⟩
  · simpa using le_iff.1 h ((StackInGroupoids.ofScheme.objEquiv S U).symm j)
      (by simpa using ⟨𝟙 U, Category.id_comp j⟩)
  · obtain ⟨t, ht⟩ := (ofMono_prop_iff j M).1 hM
    exact (ofMono_prop_iff k M).2 ⟨t ≫ g, by rw [Category.assoc, hg, ht]⟩

/-- The open substack of `V` is contained in the open substack of `V'` exactly when `V ≤ V'`. -/
@[simp high]
theorem ofMono_ι_le_iff {V V' : S.Opens} : ofMono V.ι ≤ ofMono V'.ι ↔ V ≤ V' := by
  refine ofMono_le_ofMono_iff.trans ⟨fun ⟨k, hk⟩ x hx ↦ ?_, fun h ↦ ⟨S.homOfLE h, S.homOfLE_ι h⟩⟩
  have hx' : V.ι ⟨x, hx⟩ = x := V.ι_apply ⟨x, hx⟩
  rw [← hx', ← hk]
  exact (k ⟨x, hx⟩).property

/-- Different open subschemes have different open substacks. -/
@[simp]
theorem ofMono_ι_inj {V V' : S.Opens} : ofMono V.ι = ofMono V'.ι ↔ V = V' := by
  rw [le_antisymm_iff, ofMono_ι_le_iff, ofMono_ι_le_iff, ← le_antisymm_iff]

/-- The stack of `U` is equivalent to the substack given by a monomorphism `j : U ⟶ S`. -/
theorem exists_isFiberwiseEquiv_ofMono :
    ∃ g : (StackInGroupoids.ofScheme U).Hom (ofMono j).toStack, g.IsFiberwiseEquiv :=
  ⟨_, isFiberwiseEquiv_toRange _ _⟩

end OfMono

end Immersion

/-! ### Inverse images -/

section Comap

variable (f : Y.Hom X) (Z : Substack X)

/-- The *inverse image* of a substack `Z` of `X` under `f : Y ⟶ X`: the substack of the objects of
`Y` whose image under `f` belongs to `Z`. -/
def comap : Substack Y where
  toObjectProperty := Z.toObjectProperty.inverseImage f
  isClosedUnderMapObj := inferInstance
  isClosedUnderIsomorphisms := inferInstance
  isLocal := inferInstance

/-- An object belongs to the inverse image of `Z` when its image belongs to `Z`. -/
@[simp]
lemma comap_prop_iff {S : LocallyDiscrete Scheme.{u}ᵒᵖ} (y : Y.toSchPseudofunctor.obj S) :
    (Z.comap f).prop S y ↔ Z.prop S ((f.app S).toFunctor.obj y) :=
  Z.toObjectProperty.inverseImage_prop_iff f y

section OfMono

open _root_.AlgebraicGeometry StackInGroupoids

variable {S T U V : Scheme.{u}}

/-- Substacks given by monomorphisms are compatible with base change: the inverse image of the
substack given by `j` under a morphism of schemes `f` is given by the base change of `j`. -/
theorem comap_ofMono_of_isPullback {j : U ⟶ S} [Mono j] {j' : V ⟶ T} [Mono j'] {f : T ⟶ S}
    {g : V ⟶ U} (h : IsPullback g j' j f) :
    (ofMono j).comap (Y := ofScheme T) (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) =
      ofMono j' := by
  refine Substack.ext fun W M ↦ ?_
  refine (comap_prop_iff (X := ofScheme S) (Y := ofScheme T) _ _ M).trans ?_
  rw [ofMono_prop_iff, ofMono_prop_iff,
    ofScheme.objEquiv_ofSheafMap_yoneda_map_app_toFunctor_obj]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨h.lift k _ hk, h.lift_snd _ _ _⟩,
    fun ⟨k, hk⟩ ↦ ⟨k ≫ g, by rw [Category.assoc, h.w, reassoc_of% hk]⟩⟩

/-- The inverse image of the open substack of an open subscheme under a morphism of schemes `f` is
the open substack of the inverse image. -/
@[simp]
theorem comap_ofMono_ι (V : S.Opens) (f : T ⟶ S) :
    (ofMono V.ι).comap (Y := ofScheme T) (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) =
      ofMono (f ⁻¹ᵁ V).ι :=
  comap_ofMono_of_isPullback (isPullback_morphismRestrict f V)

end OfMono

/-- The inverse image of the largest substack is the largest substack. -/
@[simp]
lemma comap_top : (⊤ : Substack X).comap f = ⊤ :=
  Substack.ext fun _ _ ↦ iff_of_true ((comap_prop_iff _ _ _).2 (top_prop _)) (top_prop _)

/-- Taking inverse images preserves inclusions. -/
lemma comap_mono : Monotone (comap f) := fun _ _ h ↦
  le_iff.2 fun _ _ hy ↦ (comap_prop_iff _ _ _).2 (le_iff.1 h _ ((comap_prop_iff _ _ _).1 hy))

/-- The inverse image under the identity is the substack itself. -/
@[simp]
lemma comap_id : Z.comap (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) = Z :=
  -- The components of the identity transformation are identity functors by definition.
  Substack.ext fun _ _ ↦ comap_prop_iff _ _ _

/-- The inverse image under a composite is the iterated inverse image. -/
lemma comap_comp (g : Y'.Hom Y) :
    Z.comap (Pseudofunctor.StrongTrans.vcomp g f) = (Z.comap f).comap g :=
  -- The components of `vcomp g f` are the composites of those of `g` and `f` by definition.
  Substack.ext fun _ _ ↦ (comap_prop_iff _ _ _).trans
    ((comap_prop_iff _ _ _).trans (comap_prop_iff _ _ _)).symm

/-- The largest substack of `X` whose inverse image lies in `W`. An object belongs if every
lift to `Y` after any change of base belongs to `W`. -/
def kernMap (W : Substack Y) : Substack X where
  prop S x := ∀ ⦃T⦄ (a : S ⟶ T) (y : Y.toSchPseudofunctor.obj T),
    ((f.app T).toFunctor.obj y ≅ (X.toSchPseudofunctor.map a).toFunctor.obj x) → W.prop T y
  isClosedUnderMapObj := ⟨fun {_ _ x} hx a _ b y e ↦
    hx (a ≫ b) y (e ≪≫ ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp a b)).app x).symm)⟩
  isClosedUnderIsomorphisms := ⟨fun _ ↦ ⟨fun e hx _ a y i ↦
    hx a y (i ≪≫ (X.toSchPseudofunctor.map a).toFunctor.mapIso e.symm)⟩⟩
  isLocal := by
    constructor
    intro S x R hR h T a y e
    refine W.isLocal.prop_of_covering (Scheme.fppfTopology.pullback_stable a.as.unop hR)
      fun V b hb ↦ ?_
    -- Restrict the lift along the pulled-back sieve and use the composite arrow in R.
    exact h (b ≫ a.as.unop) hb (𝟙 _) _
      (f.restrictImageIso (f := a.as.unop) b
        ((X.toSchPseudofunctor.map b.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app _).symm)

/-- Membership in `kernMap` tests lifts after arbitrary restriction. -/
@[simp]
theorem kernMap_prop_iff (W : Substack Y) {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (x : X.toSchPseudofunctor.obj S) :
    (W.kernMap f).prop S x ↔ ∀ ⦃T⦄ (a : S ⟶ T) (y : Y.toSchPseudofunctor.obj T),
      ((f.app T).toFunctor.obj y ≅ (X.toSchPseudofunctor.map a).toFunctor.obj x) → W.prop T y :=
  Iff.rfl

/-- Inverse image is left adjoint to universal quantification over lifts. -/
theorem gc_comap_kernMap : GaloisConnection (comap f) (kernMap f) := by
  intro Z W
  rw [le_iff, le_iff]
  constructor
  · intro h T x hx
    rw [kernMap_prop_iff]
    intro S a y e
    exact h (T := S.as.unop) y ((comap_prop_iff f Z y).2
      ((Z.prop _).prop_of_iso e.symm (Z.map_obj hx a)))
  · intro h T y hy
    rw [comap_prop_iff] at hy
    exact (kernMap_prop_iff f W _).1 (h _ hy) (𝟙 _) y
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app _).symm

/-- Universal quantification along the identity leaves a substack unchanged. -/
@[simp]
theorem kernMap_id : Z.kernMap (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) = Z :=
  (gc_comap_kernMap (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)).u_unique
    GaloisConnection.id comap_id

/-- Universal quantification preserves the largest substack. -/
@[simp]
theorem kernMap_top : (⊤ : Substack Y).kernMap f = ⊤ :=
  (gc_comap_kernMap f).u_top

/-- Quantifying over lifts along a composite amounts to quantifying in two stages. -/
theorem kernMap_comp (g : Y'.Hom Y) (W : Substack Y') :
    W.kernMap (Pseudofunctor.StrongTrans.vcomp g f) = (W.kernMap g).kernMap f :=
  (gc_comap_kernMap (Pseudofunctor.StrongTrans.vcomp g f)).u_unique
    ((gc_comap_kernMap f).compose (gc_comap_kernMap g)) (fun V ↦ comap_comp f V g)

/-- The inverse image of `Z` under `f` is the range of the projection `Y ×_X Z ⟶ Y`. -/
theorem range_twoFiberProduct_fst :
    range (Y := StackInGroupoids.twoFiberProduct f Z.ι) (Stack.twoFiberProduct.fst.{u + 1, u} f Z.ι)
      (StackInGroupoids.twoFiberProduct.isFiberwiseFullyFaithful_fst f Z.ι
        Z.isFiberwiseFullyFaithful_ι) = Z.comap f :=
  Substack.ext fun _ y ↦ (range_prop_iff _ _ y).trans ⟨fun ⟨w, ⟨e⟩⟩ ↦
      (comap_prop_iff f Z y).2 <| (Z.prop _).prop_of_iso
        (w.iso.symm ≪≫ (f.app _).toFunctor.mapIso e) w.snd.property,
    fun h ↦ ⟨⟨y, ⟨_, (comap_prop_iff f Z y).1 h⟩, Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩

variable {Z}

/-- A substack is open as soon as its inverse images in schemes are open subschemes. -/
theorem isOpen_of_forall_comap_eq
    (H : ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).Hom X), ∃ V : T.Opens,
      Z.comap y = ofMono V.ι) : Z.IsOpen := by
  refine Z.isOpen_iff.2 ((StackInGroupoids.Hom.isOpenImmersion_iff _).2 fun T y ↦ ?_)
  obtain ⟨V, hV⟩ := H y
  obtain ⟨e, he, ⟨i⟩⟩ := range_eq_range_iff.1 <|
    (ofMono_eq_range V.ι).symm.trans (hV.symm.trans (range_twoFiberProduct_fst y Z).symm)
  exact ⟨V.toScheme, V.ι, e, fun S ↦ (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).1 he S.as.unop,
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete i, inferInstance⟩

section OfLocus

variable (U : ∀ ⦃T : Scheme.{u}⦄, X.toSchPseudofunctor.obj (.mk (op T)) → Set T)
  (hiso : ∀ ⦃T : Scheme.{u}⦄ {x y : X.toSchPseudofunctor.obj (.mk (op T))}, (x ≅ y) → U x = U y)
  (hmap : ∀ ⦃T T' : Scheme.{u}⦄ (g : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))),
    U ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹' U x)

/-- **Substacks defined by pointwise conditions.** Attach to every object `x` of `X` over a
scheme `T` a subset `U x` of `T`, which only depends on the isomorphism class of `x` and is
compatible with pullback. The objects `x` with `U x = T` form a substack of `X`. -/
def ofLocus : Substack X where
  prop S x := U (T := S.as.unop) x = Set.univ
  isClosedUnderMapObj := ⟨fun {_ _ x} hx g ↦
    (hmap g.as.unop x).trans (by rw [hx, Set.preimage_univ])⟩
  isClosedUnderIsomorphisms := ⟨fun _ ↦ ⟨fun e hx ↦ (hiso e).symm.trans hx⟩⟩
  isLocal := ⟨fun {T x R} hR h ↦ Set.eq_univ_of_forall fun t ↦ by
    obtain ⟨V, g, hg, v, rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
    have hv : v ∈ g ⁻¹' U x := by
      rw [← hmap g x]
      exact (h g hg).symm ▸ Set.mem_univ v
    exact hv⟩

/-- An object `x` over `T` belongs to the substack of the condition `U` when `U x = T`. -/
@[simp]
theorem ofLocus_prop_iff {T : Scheme.{u}} {x : X.toSchPseudofunctor.obj (.mk (op T))} :
    (ofLocus U hiso hmap).prop _ x ↔ U x = Set.univ :=
  Iff.rfl

/-- The pullback of `x` to the residue field of a point `t` belongs to the substack of the condition
`U` exactly when `t` lies in `U x`. So the substack determines the condition. -/
theorem ofLocus_prop_map_fromSpecResidueField_iff {T : Scheme.{u}}
    {x : X.toSchPseudofunctor.obj (.mk (op T))} {t : T} :
    (ofLocus U hiso hmap).prop _
      ((X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x) ↔
        t ∈ U x := by
  rw [ofLocus_prop_iff, hmap, Set.preimage_eq_univ_iff, Scheme.range_fromSpecResidueField,
    Set.singleton_subset_iff]

section Order

variable {U hiso hmap} {U' : ∀ ⦃T : Scheme.{u}⦄, X.toSchPseudofunctor.obj (.mk (op T)) → Set T}
  {hiso' : ∀ ⦃T : Scheme.{u}⦄ {x y : X.toSchPseudofunctor.obj (.mk (op T))},
    (x ≅ y) → U' x = U' y}
  {hmap' : ∀ ⦃T T' : Scheme.{u}⦄ (g : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))),
    U' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹' U' x}

/-- The substack of the condition `U` is contained in that of `U'` exactly when `U` is stronger
than `U'`. -/
@[simp]
theorem ofLocus_le_ofLocus_iff : ofLocus U hiso hmap ≤ ofLocus U' hiso' hmap' ↔
    ∀ ⦃T : Scheme.{u}⦄ (x : X.toSchPseudofunctor.obj (.mk (op T))), U x ⊆ U' x := by
  refine ⟨fun h T x t ht ↦ ?_, fun h ↦ le_iff.2 fun T x hx ↦ ?_⟩
  · exact (ofLocus_prop_map_fromSpecResidueField_iff U' hiso' hmap').1
      (le_iff.1 h _ ((ofLocus_prop_map_fromSpecResidueField_iff U hiso hmap).2 ht))
  · rw [ofLocus_prop_iff] at hx ⊢
    exact Set.eq_univ_of_subset (h x) hx

/-- Two pointwise conditions define the same substack exactly when they agree on every object. -/
@[simp]
theorem ofLocus_eq_ofLocus_iff : ofLocus U hiso hmap = ofLocus U' hiso' hmap' ↔
    ∀ ⦃T : Scheme.{u}⦄ (x : X.toSchPseudofunctor.obj (.mk (op T))), U x = U' x := by
  simp only [le_antisymm_iff (a := ofLocus U hiso hmap), ofLocus_le_ofLocus_iff,
    Set.Subset.antisymm_iff, forall_and]

end Order

/-- The inverse image under `f : Y ⟶ X` of the substack of the condition `U` is the substack of the
condition `U` on the images under `f` of the objects of `Y`. -/
@[simp]
theorem comap_ofLocus (f : Y.Hom X) :
    (ofLocus U hiso hmap).comap f =
      ofLocus (fun T y ↦ U ((f.app (.mk (op T))).toFunctor.obj y))
        (fun _ _ _ e ↦ hiso ((f.app _).toFunctor.mapIso e))
        (fun _ _ g y ↦ (hiso (f.naturalityObjIso g.op.toLoc y)).trans (hmap g _)) :=
  Substack.ext fun _ _ ↦ by rw [comap_prop_iff, ofLocus_prop_iff, ofLocus_prop_iff]

/-- The inverse image of the substack of the condition `U` under a morphism `y` from a scheme `T` is
the open subscheme `V` of `T`, if `V` is the set attached by `U` to the object over `T` which
corresponds to `y`. -/
theorem comap_ofLocus_eq_ofMono {T : Scheme.{u}} (y : (StackInGroupoids.ofScheme T).Hom X)
    (V : T.Opens) (hV : (V : Set T) = U ((y.app (.mk (op T))).toFunctor.obj
      ((StackInGroupoids.ofScheme.objEquiv T T).symm (𝟙 T)))) :
    (ofLocus U hiso hmap).comap y = ofMono V.ι := by
  refine Substack.ext fun S M ↦ ?_
  -- By the 2-Yoneda lemma, `y` sends `g : S ⟶ T` to the pullback along `g` of the object which
  -- corresponds to `y`, which is by definition the value of `yonedaPullbackApp` at `g`.
  have key : U ((y.app (.mk (op S))).toFunctor.obj M) =
      StackInGroupoids.ofScheme.objEquiv T S M ⁻¹' V := by
    simp only [hV, ← hmap, StackInGroupoids.ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
    exact hiso ((Cat.Hom.toNatIso
      (Pseudofunctor.yonedaUnitApp.{u + 1} X.toSchPseudofunctor T y (.mk (op S)))).app M)
  rw [comap_prop_iff, ofLocus_prop_iff, key, ofMono_prop_iff, Set.preimage_eq_univ_iff]
  refine ⟨fun h ↦ ⟨_root_.AlgebraicGeometry.IsOpenImmersion.lift V.ι _ (by simpa using h),
    _root_.AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _⟩, ?_⟩
  rintro ⟨g, hg⟩ _ ⟨s, rfl⟩
  rw [← hg]
  exact (g s).property

/-- A substack defined by a pointwise condition is open as soon as the condition is open on the
base of every object. The converse also holds, see `isOpen_ofLocus_iff`. -/
theorem isOpen_ofLocus (hU : ∀ ⦃T : Scheme.{u}⦄ (x : X.toSchPseudofunctor.obj (.mk (op T))),
    _root_.IsOpen (U x)) : (ofLocus U hiso hmap).IsOpen :=
  isOpen_of_forall_comap_eq fun _ y ↦ ⟨⟨_, hU _⟩, comap_ofLocus_eq_ofMono U hiso hmap y _ rfl⟩

end OfLocus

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

/-- If the inclusion of a substack is a monomorphism, so is that of its inverse images. -/
theorem isMonomorphism_comap_ι (h : Z.ι.IsMonomorphism) : (Z.comap f).ι.IsMonomorphism := by
  rw [← range_twoFiberProduct_fst]
  exact (isMonomorphism_range_ι_iff (Y := StackInGroupoids.twoFiberProduct f Z.ι) _ _).2
    (StackInGroupoids.twoFiberProduct.isMonomorphism_fst f Z.ι h)

/-- The inverse image of a locally closed substack is locally closed. -/
theorem IsLocallyClosed.comap (h : Z.IsLocallyClosed) : (Z.comap f).IsLocallyClosed := by
  rw [← range_twoFiberProduct_fst]
  exact (isLocallyClosed_range_iff (Y := StackInGroupoids.twoFiberProduct f Z.ι) _ _).2
    (StackInGroupoids.twoFiberProduct.isImmersion_fst f Z.ι h)

/-- A substack is closed as soon as its inverse images in schemes are closed. -/
theorem isClosed_of_forall_isClosed_comap
    (H : ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).Hom X), (Z.comap y).IsClosed) :
    Z.IsClosed := by
  rw [isClosed_iff, StackInGroupoids.Hom.isClosedImmersion_iff_representableProperty,
    representableProperty_iff_forall_fst]
  intro T y
  have h := H y
  rw [← range_twoFiberProduct_fst] at h
  exact (StackInGroupoids.Hom.isClosedImmersion_iff_representableProperty _).1
    ((isClosed_range_iff (Y := StackInGroupoids.twoFiberProduct y Z.ι) _ _).1 h)

end Comap

end Substack

end TauCeti.AlgebraicGeometry
