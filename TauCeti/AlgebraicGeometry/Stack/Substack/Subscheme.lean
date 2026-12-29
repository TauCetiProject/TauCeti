/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic
public import TauCeti.AlgebraicGeometry.Stack.Substack.Subsheaf
public import TauCeti.AlgebraicGeometry.Stack.Substack.Support

/-!
# Substacks and invariant subschemes of an atlas

The open, closed and locally closed substacks of the stack of a scheme `S` are the open, closed and
locally closed subschemes of `S`. A closed substack is given by an ideal sheaf, and inverse images
of closed substacks are given by inverse images of ideal sheaves.

Let `a : U ⟶ X` be a morphism from a scheme to a stack in groupoids through which the objects of
`X` factor fppf locally, for instance a smooth atlas of an algebraic stack. Choose a scheme `R` with
a morphism `w : R ⟶ U ×_X U` which is surjective locally for the fppf topology, for instance
`U ×_X U` itself if it is a scheme, and an étale atlas of it in general. Let `s, t : R ⟶ U` be the
two projections. Then `Z ↦ U ×_X Z` is a bijection from the open, closed or locally closed substacks
of `X` to the open, closed or locally closed subschemes of `U` whose inverse images under `s` and
`t` agree (Stacks, Lemma 100.9.11). In particular, a closed substack of `X` is an ideal sheaf on `U`
with the same inverse image ideal sheaf under `s` and `t`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Substack.openSubschemeOrderIso`,
  `TauCeti.AlgebraicGeometry.Substack.closedSubschemeOrderIso` and
  `TauCeti.AlgebraicGeometry.Substack.locallyClosedSubschemeOrderIso`: open, closed and locally
  closed substacks of `X` and invariant subschemes of `U`.

## Main results

* `TauCeti.AlgebraicGeometry.Substack.exists_ofMono_eq`: a substack of the stack of a scheme whose
  inclusion is representable by morphisms of schemes with a property `Q` is given by a monomorphism
  with `Q`.
* `TauCeti.AlgebraicGeometry.Substack.isClosed_iff_exists_subschemeι`: closed substacks of the stack
  of a scheme and ideal sheaves.
* `TauCeti.AlgebraicGeometry.Substack.comap_ofMono_subschemeι`: inverse images of closed substacks.
* `TauCeti.AlgebraicGeometry.Substack.preimage_support_ofMono`: the points of the substack given by
  a monomorphism of schemes.
* `TauCeti.AlgebraicGeometry.Substack.exists_etaleAtlas_isomGroupoid_R`: the schemes `R` exist if
  `a` is representable by algebraic spaces.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

/-! ### Substacks of the stack of a scheme -/

section Scheme

variable {S T U V : Scheme.{u}}

/-- Substacks given by monomorphisms are compatible with base change: the inverse image of the
substack given by `j` under a morphism of schemes `f` is given by the base change of `j`. -/
theorem comap_ofMono_of_isPullback {j : U ⟶ S} [Mono j] {j' : V ⟶ T} [Mono j'] {f : T ⟶ S}
    {g : V ⟶ U} (h : IsPullback g j' j f) :
    (ofMono j).comap (Y := ofScheme T) (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) =
      ofMono j' := by
  refine Substack.ext fun W M ↦ ?_
  have hM : ofScheme.objEquiv S W (((ofSheafMap (Scheme.fppfTopology.yoneda.map f)).app
      (.mk (op W))).toFunctor.obj M) = ofScheme.objEquiv T W M ≫ f := by
    rw [ofScheme.objEquiv_def, ofScheme.objEquiv_def]
    exact ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj _ _ _
  refine (comap_prop_iff (X := ofScheme S) (Y := ofScheme T) _ _ M).trans ?_
  rw [ofMono_prop_iff, ofMono_prop_iff, hM]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨h.lift k _ hk, h.lift_snd _ _ _⟩,
    fun ⟨k, hk⟩ ↦ ⟨k ≫ g, by rw [Category.assoc, h.w, reassoc_of% hk]⟩⟩

/-- The subsheaf of the substack given by a monomorphism `j` consists of the morphisms which factor
through `j`. -/
@[simp]
theorem toSubfunctor_ofMono (j : U ⟶ S) [Mono j] :
    (ofMono j).toSubfunctor = Subfunctor.range (yoneda.map j) := by
  rw [ofMono_eq_range]
  exact toSubfunctor_range_ofSheafMap _ _

/-- Let `Q` be a property of morphisms of schemes. A substack of the stack of `S` whose inclusion is
representable by morphisms of schemes with `Q` is given by a monomorphism of schemes with `Q`. -/
theorem exists_ofMono_eq {Q : MorphismProperty Scheme.{u}} [Q.IsStableUnderBaseChange]
    (Z : Substack (ofScheme S)) (hZ : RepresentableProperty Q.presheaf Z.ι) :
    ∃ (V : Scheme.{u}) (j : V ⟶ S) (_ : Mono j), Q j ∧ ofMono j = Z := by
  have h : Q.presheaf Z.toSubfunctor.ι := Z.representableProperty_presheaf_ι_iff.1 hZ
  -- The subsheaf of `Z` is represented by its base change along the identity of `S`.
  have sq := h.rep.isPullback (𝟙 (yoneda.obj S))
  have : IsIso (h.rep.fst (𝟙 (yoneda.obj S))) := sq.isIso_fst_of_isIso
  have e : yoneda.map (h.rep.snd (𝟙 (yoneda.obj S))) =
      h.rep.fst (𝟙 (yoneda.obj S)) ≫ Z.toSubfunctor.ι :=
    ((Category.comp_id _).symm.trans sq.w.symm :)
  have : Mono (yoneda.map (h.rep.snd (𝟙 (yoneda.obj S)))) := by rw [e]; infer_instance
  have hj : Mono (h.rep.snd (𝟙 (yoneda.obj S))) := yoneda.mono_of_mono_map this
  refine ⟨_, _, hj, h.property _ _ _ sq, le_antisymm (toSubfunctor_le_iff.1 ?_)
    (toSubfunctor_le_iff.1 ?_)⟩ <;>
  · rw [toSubfunctor_ofMono, e, Subfunctor.range_comp, Subfunctor.range_eq_top,
      Subfunctor.image_top, Subfunctor.range_ι]

/-- The support of the substack given by a monomorphism of schemes `j` is the image of `j`. -/
theorem preimage_support_ofMono (j : U ⟶ S) [Mono j] :
    schemeEquivPointSet S ⁻¹' (ofMono j).support = Set.range j := by
  rw [ofMono_eq_range]
  refine (congrArg _ (support_range (X := ofScheme S) (Y := ofScheme U) _ _)).trans ?_
  ext x
  rw [Set.mem_preimage, Set.mem_range, (schemeEquivPointSet U).surjective.exists, Set.mem_range]
  refine exists_congr fun v ↦ ?_
  rw [← (schemeEquivPointSet S).injective.eq_iff]
  exact iff_of_eq (congrArg (· = _) ((pointSetMap_schemeEquivPointSet _ v).trans
    (pointSetOfHom_ofSheafMap_yoneda_map j v)))

/-- A morphism `T ⟶ S` belongs to the closed substack of an ideal sheaf `I` exactly when `I` is
contained in its kernel. -/
theorem ofMono_subschemeι_prop_iff {I : S.IdealSheafData}
    {M : (ofScheme S).toSchPseudofunctor.obj (.mk (op T))} :
    (ofMono I.subschemeι).prop _ M ↔ I ≤ (ofScheme.objEquiv S T M).ker := by
  rw [ofMono_prop_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨IsClosedImmersion.lift I.subschemeι _ ?_,
    IsClosedImmersion.lift_fac _ _ _⟩⟩
  · rw [← hk]
    simpa using Scheme.Hom.le_ker_comp k I.subschemeι
  · simpa using h

/-- The closed substack of `I` is contained in the closed substack of `J` exactly when `J` is
contained in `I`. -/
theorem ofMono_subschemeι_le_iff {I J : S.IdealSheafData} :
    ofMono I.subschemeι ≤ ofMono J.subschemeι ↔ J ≤ I := by
  refine ofMono_le_ofMono_iff.trans ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦
    ⟨_, Scheme.IdealSheafData.inclusion_subschemeι h⟩⟩
  simpa [hk] using Scheme.Hom.le_ker_comp k J.subschemeι

/-- Different ideal sheaves have different closed substacks. -/
theorem ofMono_subschemeι_inj {I J : S.IdealSheafData} :
    ofMono I.subschemeι = ofMono J.subschemeι ↔ I = J := by
  rw [le_antisymm_iff, ofMono_subschemeι_le_iff, ofMono_subschemeι_le_iff, and_comm,
    ← le_antisymm_iff]

/-- The inverse image of the closed substack of an ideal sheaf under a morphism of schemes `f` is
the closed substack of the inverse image ideal sheaf. -/
theorem comap_ofMono_subschemeι (I : S.IdealSheafData) (f : T ⟶ S) :
    (ofMono I.subschemeι).comap (Y := ofScheme T) (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) =
      ofMono (I.comap f).subschemeι := by
  refine comap_ofMono_of_isPullback (g := (I.comapIso f).hom ≫ pullback.snd f I.subschemeι) ?_
  exact (IsPullback.of_hasPullback f I.subschemeι).flip.of_iso (I.comapIso f).symm (.refl _)
    (.refl _) (.refl _) (by rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
    (by simp) (by simp) (by simp)

/-- The closed substacks of the stack of a scheme are those given by ideal sheaves. -/
theorem isClosed_iff_exists_subschemeι {Z : Substack (ofScheme S)} :
    Z.IsClosed ↔ ∃ I : S.IdealSheafData, ofMono I.subschemeι = Z := by
  refine ⟨fun hZ ↦ ?_, ?_⟩
  · obtain ⟨V, j, _, hj, rfl⟩ := exists_ofMono_eq Z
      ((Hom.isClosedImmersion_iff_representableProperty _).1 (Z.isClosed_iff.1 hZ))
    have : IsClosedImmersion j := hj
    refine ⟨j.ker, le_antisymm (ofMono_le_ofMono_iff.2 ?_) (ofMono_le_ofMono_iff.2 ?_)⟩
    · exact ⟨IsClosedImmersion.lift j _ (by simp), IsClosedImmersion.lift_fac _ _ _⟩
    · exact ⟨IsClosedImmersion.lift j.ker.subschemeι j (by simp), IsClosedImmersion.lift_fac _ _ _⟩
  · rintro ⟨I, rfl⟩
    exact (isClosed_ofMono_iff _).2 inferInstance

/-- The open substack of `V` is contained in the open substack of `V'` exactly when `V ≤ V'`. -/
theorem ofMono_ι_le_iff {V V' : S.Opens} : ofMono V.ι ≤ ofMono V'.ι ↔ V ≤ V' := by
  refine ofMono_le_ofMono_iff.trans ⟨fun ⟨k, hk⟩ x hx ↦ ?_, fun h ↦ ⟨S.homOfLE h, S.homOfLE_ι h⟩⟩
  have hx' : V.ι ⟨x, hx⟩ = x := rfl
  rw [← hx', ← hk]
  exact (k ⟨x, hx⟩).property

/-- Different open subschemes have different open substacks. -/
theorem ofMono_ι_inj {V V' : S.Opens} : ofMono V.ι = ofMono V'.ι ↔ V = V' := by
  rw [le_antisymm_iff, ofMono_ι_le_iff, ofMono_ι_le_iff, ← le_antisymm_iff]

/-- The inverse image of the open substack of an open subscheme under a morphism of schemes `f` is
the open substack of the inverse image. -/
theorem comap_ofMono_ι (V : S.Opens) (f : T ⟶ S) :
    (ofMono V.ι).comap (Y := ofScheme T) (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) =
      ofMono (f ⁻¹ᵁ V).ι :=
  comap_ofMono_of_isPullback (isPullback_morphismRestrict f V)

/-- The open substacks of the stack of a scheme are those given by open subschemes. -/
theorem isOpen_iff_exists_opens {Z : Substack (ofScheme S)} :
    Z.IsOpen ↔ ∃ V : S.Opens, ofMono V.ι = Z := by
  refine ⟨fun hZ ↦ ?_, ?_⟩
  · obtain ⟨V, j, _, hj, rfl⟩ := exists_ofMono_eq Z
      ((Hom.isOpenImmersion_iff_representableProperty _).1 (Z.isOpen_iff.1 hZ))
    have : IsOpenImmersion j := hj
    exact ⟨j.opensRange, le_antisymm
      (ofMono_le_ofMono_iff.2 ⟨j.isoOpensRange.inv, j.isoOpensRange_inv_comp⟩)
      (ofMono_le_ofMono_iff.2 ⟨j.isoOpensRange.hom, j.isoOpensRange_hom_ι⟩)⟩
  · rintro ⟨V, rfl⟩
    exact (isOpen_ofMono_iff _).2 inferInstance

/-- The substack of the subobject given by a monomorphism is the substack of the monomorphism. -/
@[simp]
theorem ofMono_arrow_mk (j : V ⟶ S) [Mono j] : ofMono (Subobject.mk j).arrow = ofMono j :=
  le_antisymm (ofMono_le_ofMono_iff.2 ⟨_, Subobject.underlyingIso_hom_comp_eq_mk j⟩)
    (ofMono_le_ofMono_iff.2 ⟨_, Subobject.underlyingIso_arrow j⟩)

/-- The substacks given by subobjects of a scheme are ordered as the subobjects. -/
theorem ofMono_arrow_le_iff {P P' : Subobject S} : ofMono P.arrow ≤ ofMono P'.arrow ↔ P ≤ P' :=
  ofMono_le_ofMono_iff.trans
    ⟨fun ⟨k, hk⟩ ↦ Subobject.le_of_comm k hk, fun h ↦ ⟨P.ofLE P' h, P.ofLE_arrow h⟩⟩

/-- Different subobjects of a scheme have different substacks. -/
theorem ofMono_arrow_inj {P P' : Subobject S} : ofMono P.arrow = ofMono P'.arrow ↔ P = P' := by
  rw [le_antisymm_iff, ofMono_arrow_le_iff, ofMono_arrow_le_iff, ← le_antisymm_iff]

/-- The inverse image of the substack given by a subobject of a scheme is given by the pullback of
the subobject. -/
theorem comap_ofMono_arrow (P : Subobject S) (f : T ⟶ S) :
    (ofMono P.arrow).comap (Y := ofScheme T) (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) =
      ofMono ((Subobject.pullback f).obj P).arrow :=
  comap_ofMono_of_isPullback (Subobject.isPullback f P)

/-- The locally closed substacks of the stack of a scheme are those given by immersed
subschemes. -/
theorem isLocallyClosed_iff_exists_subobject {Z : Substack (ofScheme S)} :
    Z.IsLocallyClosed ↔ ∃ P : Subobject S, IsImmersion P.arrow ∧ ofMono P.arrow = Z := by
  refine ⟨fun hZ ↦ ?_, ?_⟩
  · obtain ⟨V, j, _, hj : IsImmersion j, rfl⟩ := exists_ofMono_eq Z
      ((Hom.isImmersion_iff_representableProperty _).1 (Z.isLocallyClosed_iff.1 hZ))
    refine ⟨Subobject.mk j, ?_, ofMono_arrow_mk j⟩
    rw [← isLocallyClosed_ofMono_iff, ofMono_arrow_mk, isLocallyClosed_ofMono_iff]
    exact hj
  · rintro ⟨P, hP, rfl⟩
    exact (isLocallyClosed_ofMono_iff _).2 hP

end Scheme

/-! ### Invariant subschemes of an atlas -/

section Atlas

variable {X : StackInGroupoids.{u}} {U : Scheme.{u}} (a : (ofScheme U).Hom X)

/-- **Schemes over the relation of an atlas.** If `a : U ⟶ X` is representable by algebraic spaces,
for instance if it is a smooth atlas, then `U ×_X U` has an étale atlas `w : R ⟶ U ×_X U`, which is
locally surjective for the fppf topology by `Spaces.EtaleAtlas.isLocallySurjective`. The two
projections to `U` are morphisms of schemes `s, t : R ⟶ U`. -/
theorem exists_etaleAtlas_isomGroupoid_R (ha : IsRepresentableBySpaces a) :
    ∃ (R : Scheme.{u}) (s t : R ⟶ U) (w : yoneda.obj R ⟶ (Hom.isomGroupoid a).R),
      Spaces.EtaleAtlas w ∧ w ≫ (Hom.isomGroupoid a).s = yoneda.map s ∧
        w ≫ (Hom.isomGroupoid a).t = yoneda.map t := by
  obtain ⟨R, w, hw⟩ :=
    (Hom.isAlgebraicSpace_isomGroupoid_R ha (.yoneda_obj U)).exists_etaleAtlas
  obtain ⟨s, hs⟩ := yoneda.map_surjective (w ≫ (Hom.isomGroupoid a).s)
  obtain ⟨t, ht⟩ := yoneda.map_surjective (w ≫ (Hom.isomGroupoid a).t)
  exact ⟨R, s, t, w, hw, hs.symm, ht.symm⟩

variable {a} {R : Scheme.{u}} {s t : R ⟶ U} {w : yoneda.obj R ⟶ (Hom.isomGroupoid a).R}
  [Presheaf.IsLocallySurjective Scheme.fppfTopology w]
  (hs : w ≫ (Hom.isomGroupoid a).s = yoneda.map s) (ht : w ≫ (Hom.isomGroupoid a).t = yoneda.map t)

include hs ht

/-- A substack of the stack of `U` is invariant under the relation of `a : U ⟶ X` exactly when its
inverse images under the two projections `s, t : R ⟶ U` agree, where `R` is a scheme with a locally
surjective morphism to `U ×_X U`. -/
theorem isInvariant_iff_comap_yoneda_map_eq (W : Substack (ofScheme U)) :
    W.IsInvariant a ↔
      W.comap (Y := ofScheme R) (ofSheafMap (Scheme.fppfTopology.yoneda.map s)) =
        W.comap (Y := ofScheme R) (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) := by
  have h {f : R ⟶ U} : toSubfunctor (F := Scheme.fppfTopology.yoneda.obj R)
      (W.comap (Y := ofScheme R) (ofSheafMap (Scheme.fppfTopology.yoneda.map f))) =
        (toSubfunctor W).preimage (yoneda.map f) :=
    toSubfunctor_comap_ofSheafMap _ W
  have hst := congrArg₂ (fun f g ↦ (toSubfunctor W).preimage f = (toSubfunctor W).preimage g) hs ht
  refine (isInvariant_iff_preimage_comp_eq a w W).trans ((iff_of_eq hst).trans ?_)
  rw [← h, ← h]
  exact toSubfunctor_inj

/-- The closed substack of an ideal sheaf on `U` is invariant exactly when the inverse images of the
ideal sheaf under the two projections agree. -/
theorem isInvariant_ofMono_subschemeι_iff (I : U.IdealSheafData) :
    (ofMono I.subschemeι).IsInvariant a ↔ I.comap s = I.comap t := by
  rw [isInvariant_iff_comap_yoneda_map_eq hs ht, comap_ofMono_subschemeι, comap_ofMono_subschemeι,
    ofMono_subschemeι_inj]

/-- The open substack of an open subscheme of `U` is invariant exactly when the inverse images of
the open subscheme under the two projections agree. -/
theorem isInvariant_ofMono_ι_iff (V : U.Opens) :
    (ofMono V.ι).IsInvariant a ↔ s ⁻¹ᵁ V = t ⁻¹ᵁ V := by
  rw [isInvariant_iff_comap_yoneda_map_eq hs ht, comap_ofMono_ι, comap_ofMono_ι,
    ofMono_ι_inj]

/-- The substack of a subobject of `U` is invariant exactly when the inverse images of the subobject
under the two projections agree. -/
theorem isInvariant_ofMono_arrow_iff (P : Subobject U) :
    (ofMono P.arrow).IsInvariant a ↔
      (Subobject.pullback s).obj P = (Subobject.pullback t).obj P := by
  rw [isInvariant_iff_comap_yoneda_map_eq hs ht, comap_ofMono_arrow, comap_ofMono_arrow,
    ofMono_arrow_inj]

variable [a.IsLocallyEssSurj Scheme.fppfTopology]

/-- **Open substacks and invariant open subschemes of an atlas** (Stacks, Lemma 100.9.11): the open
substacks `Z` of `X` correspond to the open subschemes `V` of `U` with `s⁻¹ V = t⁻¹ V`. The open
subscheme of `Z` is `U ×_X Z`, by `ofMono_openSubschemeOrderIso`. -/
def openSubschemeOrderIso :
    {Z : Substack X // Z.IsOpen} ≃o {V : U.Opens // s ⁻¹ᵁ V = t ⁻¹ᵁ V} :=
  orderIsoOfComap a (fun V ↦ ofMono V.val.ι) ofMono_ι_le_iff
    (fun V ↦ (isInvariant_ofMono_ι_iff hs ht _).2 V.property)
    (fun h ↦ (isOpen_comap_iff a _).1 (isOpen_iff_exists_opens.2 ⟨_, h⟩))
    fun {Z} hZ ↦ by
      obtain ⟨V, hV⟩ := isOpen_iff_exists_opens.1 ((isOpen_comap_iff a Z).2 hZ)
      exact ⟨⟨V, (isInvariant_ofMono_ι_iff hs ht _).1 (hV ▸ isInvariant_comap a Z)⟩, hV⟩

/-- The inverse image in `U` of the open substack corresponding to an invariant open subscheme `V`
is `V`. -/
@[simp]
theorem comap_openSubschemeOrderIso_symm (V : {V : U.Opens // s ⁻¹ᵁ V = t ⁻¹ᵁ V}) :
    ((openSubschemeOrderIso hs ht).symm V).val.comap a = ofMono V.val.ι := by
  unfold openSubschemeOrderIso
  generalize_proofs _ h₁ h₂ h₃ h₄
  exact comap_orderIsoOfComap_symm a _ h₁ h₂ h₃ h₄ V

/-- The open subscheme of `U` of an open substack `Z` is the inverse image of `Z`. -/
@[simp]
theorem ofMono_openSubschemeOrderIso (Z : {Z : Substack X // Z.IsOpen}) :
    ofMono (openSubschemeOrderIso hs ht Z).val.ι = Z.val.comap a := by
  rw [← comap_openSubschemeOrderIso_symm hs ht, OrderIso.symm_apply_apply]

/-- **Closed substacks and invariant ideal sheaves on an atlas** (Stacks, Lemma 100.9.11): the
closed substacks `Z` of `X` correspond to the ideal sheaves `I` on `U` whose inverse image ideal
sheaves under `s` and `t` agree, with the order reversed. The closed subscheme of `I` is `U ×_X Z`,
by `ofMono_closedSubschemeOrderIso`. -/
def closedSubschemeOrderIso :
    {Z : Substack X // Z.IsClosed} ≃o {I : U.IdealSheafData // I.comap s = I.comap t}ᵒᵈ :=
  orderIsoOfComap a (fun I ↦ ofMono (OrderDual.ofDual I).val.subschemeι)
    ofMono_subschemeι_le_iff
    (fun I ↦ (isInvariant_ofMono_subschemeι_iff hs ht _).2 (OrderDual.ofDual I).property)
    (fun h ↦ (isClosed_comap_iff a _).1 (isClosed_iff_exists_subschemeι.2 ⟨_, h⟩))
    fun {Z} hZ ↦ by
      obtain ⟨I, hI⟩ := isClosed_iff_exists_subschemeι.1 ((isClosed_comap_iff a Z).2 hZ)
      exact ⟨.toDual ⟨I, (isInvariant_ofMono_subschemeι_iff hs ht _).1
        (hI ▸ isInvariant_comap a Z)⟩, hI⟩

/-- The inverse image in `U` of the closed substack corresponding to an invariant ideal sheaf `I` is
the closed subscheme of `I`. -/
@[simp]
theorem comap_closedSubschemeOrderIso_symm
    (I : {I : U.IdealSheafData // I.comap s = I.comap t}ᵒᵈ) :
    ((closedSubschemeOrderIso hs ht).symm I).val.comap a =
      ofMono (OrderDual.ofDual I).val.subschemeι := by
  unfold closedSubschemeOrderIso
  generalize_proofs _ h₁ h₂ h₃ h₄
  exact comap_orderIsoOfComap_symm a _ h₁ h₂ h₃ h₄ I

/-- The closed subscheme of `U` of a closed substack `Z` is the inverse image of `Z`. -/
@[simp]
theorem ofMono_closedSubschemeOrderIso (Z : {Z : Substack X // Z.IsClosed}) :
    ofMono (OrderDual.ofDual (closedSubschemeOrderIso hs ht Z)).val.subschemeι = Z.val.comap a := by
  rw [← comap_closedSubschemeOrderIso_symm hs ht, OrderIso.symm_apply_apply]

/-- **Locally closed substacks and invariant immersed subschemes of an atlas** (Stacks, Lemma
100.9.11): the locally closed substacks `Z` of `X` correspond to the immersed subschemes `P` of `U`
whose pullbacks under `s` and `t` agree as subobjects of `R`. The subscheme of `Z` is `U ×_X Z`, by
`ofMono_locallyClosedSubschemeOrderIso`. -/
def locallyClosedSubschemeOrderIso : {Z : Substack X // Z.IsLocallyClosed} ≃o
    {P : Subobject U // IsImmersion P.arrow ∧
      (Subobject.pullback s).obj P = (Subobject.pullback t).obj P} :=
  orderIsoOfComap a (fun P ↦ ofMono P.val.arrow) ofMono_arrow_le_iff
    (fun P ↦ (isInvariant_ofMono_arrow_iff hs ht _).2 P.property.2)
    (fun {_ P} h ↦ (isLocallyClosed_comap_iff a _).1
      (isLocallyClosed_iff_exists_subobject.2 ⟨_, P.property.1, h⟩))
    fun {Z} hZ ↦ by
      obtain ⟨P, hP, h⟩ :=
        isLocallyClosed_iff_exists_subobject.1 ((isLocallyClosed_comap_iff a Z).2 hZ)
      exact ⟨⟨P, hP, (isInvariant_ofMono_arrow_iff hs ht _).1 (h ▸ isInvariant_comap a Z)⟩, h⟩

/-- The inverse image in `U` of the locally closed substack corresponding to an invariant immersed
subscheme `P` is `P`. -/
@[simp]
theorem comap_locallyClosedSubschemeOrderIso_symm (P : {P : Subobject U // IsImmersion P.arrow ∧
    (Subobject.pullback s).obj P = (Subobject.pullback t).obj P}) :
    ((locallyClosedSubschemeOrderIso hs ht).symm P).val.comap a = ofMono P.val.arrow := by
  unfold locallyClosedSubschemeOrderIso
  generalize_proofs _ h₁ h₂ h₃ h₄
  exact comap_orderIsoOfComap_symm a _ h₁ h₂ h₃ h₄ P

/-- The immersed subscheme of `U` of a locally closed substack `Z` is the inverse image of `Z`. -/
@[simp]
theorem ofMono_locallyClosedSubschemeOrderIso (Z : {Z : Substack X // Z.IsLocallyClosed}) :
    ofMono (locallyClosedSubschemeOrderIso hs ht Z).val.arrow = Z.val.comap a := by
  rw [← comap_locallyClosedSubschemeOrderIso_symm hs ht, OrderIso.symm_apply_apply]

end Atlas

end TauCeti.AlgebraicGeometry.Substack
