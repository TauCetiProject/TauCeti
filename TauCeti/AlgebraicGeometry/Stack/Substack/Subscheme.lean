/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic
public import TauCeti.AlgebraicGeometry.Stack.Substack.Subsheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Substacks and invariant subschemes of an atlas

The open, closed and locally closed substacks of the stack of a scheme `S` are the open, closed and
locally closed subschemes of `S`. A closed substack is given by an ideal sheaf, and inverse images
of closed substacks are given by inverse images of ideal sheaves.

Let `a : U ⟶ X` be a morphism from a scheme to a stack in groupoids through which the objects of
`X` factor fppf locally, for instance a smooth atlas of an algebraic stack. Choose a scheme `R` with
a morphism `w : R ⟶ U ×_X U` which is surjective locally for the fppf topology, for instance
`U ×_X U` itself if it is a scheme, or an étale atlas of it if `a` is representable by algebraic
spaces, for instance if `a` is a smooth atlas. Let `s, t : R ⟶ U` be the two projections. Then
`Z ↦ U ×_X Z` is a bijection from the open, closed or locally closed substacks of `X` to the open,
closed or locally closed subschemes of `U` whose inverse images under `s` and `t` agree (Stacks,
Lemma 100.9.11). In particular, a closed substack of `X` is an ideal sheaf on `U` with the same
inverse image ideal sheaf under `s` and `t`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Substack.openSubschemeOrderIso`,
  `TauCeti.AlgebraicGeometry.Substack.closedSubschemeOrderIso` and
  `TauCeti.AlgebraicGeometry.Substack.locallyClosedSubschemeOrderIso`: open, closed and locally
  closed substacks of `X` and invariant subschemes of `U`.

## Main results

* `TauCeti.AlgebraicGeometry.Substack.exists_ofMono_eq`: a substack of the stack of a scheme whose
  inclusion is representable by morphisms of schemes with a property `Q` stable under base change is
  given by a monomorphism with `Q`.
* `TauCeti.AlgebraicGeometry.Substack.isClosed_iff_exists_subschemeι`: closed substacks of the stack
  of a scheme and ideal sheaves.
* `TauCeti.AlgebraicGeometry.Substack.isClosed_iff_forall_exists_le_ker`: closed substacks of any
  stack as closed conditions on families over affine schemes.
* `TauCeti.AlgebraicGeometry.Substack.comap_ofMono_subschemeι`: inverse images of closed substacks.

The schemes `R` exist if `a` is representable by algebraic spaces, by
`TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.exists_etaleAtlas_isomGroupoid_R`.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

/-! ### Substacks of the stack of a scheme -/

section Scheme

variable {S T U V : Scheme.{u}}

/-- The subsheaf of the substack given by a monomorphism `j` consists of the morphisms which factor
through `j`. -/
@[simp]
theorem toSubfunctor_ofMono (j : U ⟶ S) [Mono j] :
    (ofMono j).toSubfunctor = Subfunctor.range (yoneda.map j) := by
  rw [ofMono_eq_range]
  -- `ofScheme S` is by definition the stack of the sheaf represented by `S`, whose underlying
  -- presheaf is `yoneda.obj S`. `rw` does not apply, because it does not unfold `ofScheme`.
  exact toSubfunctor_range_ofSheafMap _ _

/-- Let `Q` be a property of morphisms of schemes stable under base change. A substack of the stack
of `S` whose inclusion is representable by morphisms of schemes with `Q` is given by a monomorphism
of schemes with `Q`. -/
theorem exists_ofMono_eq {Q : MorphismProperty Scheme.{u}} [Q.IsStableUnderBaseChange]
    (Z : Substack (ofScheme S)) (hZ : RepresentableProperty Q.presheaf Z.ι) :
    ∃ (V : Scheme.{u}) (j : V ⟶ S) (_ : Mono j), Q j ∧ ofMono j = Z := by
  have h : Q.presheaf Z.toSubfunctor.ι := Z.representableProperty_presheaf_ι_iff.1 hZ
  -- The subsheaf of `Z` is represented by its base change along the identity of `S`. It is a
  -- subfunctor of `yoneda.obj S`, because `ofScheme S` is by definition the stack of the sheaf
  -- represented by `S`, whose underlying presheaf is `yoneda.obj S`.
  have sq := h.rep.isPullback (𝟙 (yoneda.obj S))
  have : IsIso (h.rep.fst (𝟙 (yoneda.obj S))) := sq.isIso_fst_of_isIso
  have e : yoneda.map (h.rep.snd (𝟙 (yoneda.obj S))) =
      h.rep.fst (𝟙 (yoneda.obj S)) ≫ Z.toSubfunctor.ι := by
    rw [sq.w, Category.comp_id]
  have : Mono (yoneda.map (h.rep.snd (𝟙 (yoneda.obj S)))) := by rw [e]; infer_instance
  have hj : Mono (h.rep.snd (𝟙 (yoneda.obj S))) := yoneda.mono_of_mono_map this
  refine ⟨_, _, hj, h.property _ _ _ sq, le_antisymm (toSubfunctor_le_iff.1 ?_)
    (toSubfunctor_le_iff.1 ?_)⟩ <;>
  · rw [toSubfunctor_ofMono, e, Subfunctor.range_comp, Subfunctor.range_eq_top,
      Subfunctor.image_top, Subfunctor.range_ι]

/-- A morphism `T ⟶ S` belongs to the closed substack of an ideal sheaf `I` exactly when `I` is
contained in its kernel. -/
theorem ofMono_subschemeι_prop_iff {I : S.IdealSheafData}
    {M : (ofScheme S).toSchPseudofunctor.obj (.mk (op T))} :
    (ofMono I.subschemeι).prop _ M ↔ I ≤ (ofScheme.objEquiv S T M).ker := by
  rw [ofMono_prop_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ (I.existsUnique_lift_iff_le_ker _).1
      ⟨k, hk, fun _ h ↦ (cancel_mono I.subschemeι).1 (h.trans hk.symm)⟩,
    fun h ↦ ((I.existsUnique_lift_iff_le_ker _).2 h).exists⟩

/-- The closed substack of `I` is contained in the closed substack of `J` exactly when `J` is
contained in `I`. -/
@[simp high]
theorem ofMono_subschemeι_le_iff {I J : S.IdealSheafData} :
    ofMono I.subschemeι ≤ ofMono J.subschemeι ↔ J ≤ I := by
  refine ofMono_le_ofMono_iff.trans ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦
    ⟨_, Scheme.IdealSheafData.inclusion_subschemeι h⟩⟩
  simpa [hk] using Scheme.Hom.le_ker_comp k J.subschemeι

/-- Different ideal sheaves have different closed substacks. -/
@[simp]
theorem ofMono_subschemeι_inj {I J : S.IdealSheafData} :
    ofMono I.subschemeι = ofMono J.subschemeι ↔ I = J := by
  rw [le_antisymm_iff, ofMono_subschemeι_le_iff, ofMono_subschemeι_le_iff, and_comm,
    ← le_antisymm_iff]

/-- The inverse image of the closed substack of an ideal sheaf under a morphism of schemes `f` is
the closed substack of the inverse image ideal sheaf. -/
@[simp]
theorem comap_ofMono_subschemeι (I : S.IdealSheafData) (f : T ⟶ S) :
    (ofMono I.subschemeι).comap (Y := ofScheme T) (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) =
      ofMono (I.comap f).subschemeι :=
  comap_ofMono_of_isPullback (I.isPullback_comap_subschemeι f).flip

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
@[simp high]
theorem ofMono_arrow_le_iff {P P' : Subobject S} : ofMono P.arrow ≤ ofMono P'.arrow ↔ P ≤ P' :=
  ofMono_le_ofMono_iff.trans
    ⟨fun ⟨k, hk⟩ ↦ Subobject.le_of_comm k hk, fun h ↦ ⟨P.ofLE P' h, P.ofLE_arrow h⟩⟩

/-- Different subobjects of a scheme have different substacks. -/
@[simp]
theorem ofMono_arrow_inj {P P' : Subobject S} : ofMono P.arrow = ofMono P'.arrow ↔ P = P' := by
  rw [le_antisymm_iff, ofMono_arrow_le_iff, ofMono_arrow_le_iff, ← le_antisymm_iff]

/-- The inverse image of the substack given by a subobject of a scheme is given by the pullback of
the subobject. -/
@[simp]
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

/-- For a morphism `y` from the stack of a scheme `T` to `X`, the pullback along `r : T' ⟶ T` of the
object `y (𝟙 T)` belongs to `Z` if and only if `r` belongs to the inverse image of `Z`. -/
private lemma prop_map_app_id_iff {X : StackInGroupoids.{u}} (Z : Substack X) {T T' : Scheme.{u}}
    (y : (ofScheme T).Hom X) (r : T' ⟶ T) :
    Z.prop _ ((X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
        ((y.app (.mk (op T))).toFunctor.obj ((ofScheme.objEquiv T T).symm (𝟙 T)))) ↔
      (Z.comap y).prop _ ((ofScheme.objEquiv T T').symm r) := by
  rw [comap_prop_iff, (Z.prop _).prop_iff_of_iso (y.naturalityObjIso r.op.toLoc _).symm]
  refine iff_of_eq (congrArg (fun M ↦ Z.prop _ ((y.app _).toFunctor.obj M)) ?_)
  rw [Equiv.eq_symm_apply, ofScheme.objEquiv_map_toFunctor_obj, Equiv.apply_symm_apply,
    Category.comp_id]

/-- **Closed substacks as closed conditions on families.** A substack `Z` of `X` is closed if and
only if, for every object `x` of `X` over an affine scheme `T`, there is a closed subscheme of `T`
through which a morphism `T' ⟶ T` factors exactly when the pullback of `x` to `T'` belongs to
`Z`. -/
theorem isClosed_iff_forall_exists_le_ker {X : StackInGroupoids.{u}} {Z : Substack X} :
    Z.IsClosed ↔ ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (x : X.toSchPseudofunctor.obj (.mk (op T))),
      ∃ K : T.IdealSheafData, ∀ ⦃T' : Scheme.{u}⦄ (r : T' ⟶ T),
        Z.prop _ ((X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) ↔ K ≤ r.ker := by
  refine ⟨fun hZ T _ x ↦ ?_, fun H ↦ ?_⟩
  · obtain ⟨K, hK⟩ := isClosed_iff_exists_subschemeι.1 (hZ.comap ((yonedaEquiv T X).inverse.obj x))
    refine ⟨K, fun T' r ↦ ?_⟩
    rw [← Equiv.apply_symm_apply (ofScheme.objEquiv T T') r, ← ofMono_subschemeι_prop_iff, hK,
      Equiv.apply_symm_apply, ← prop_map_app_id_iff]
    rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv, yonedaEquiv_inverse]
    -- By `Pseudofunctor.yonedaEvaluation_obj`, which holds by definition, the source of the counit
    -- is the value at `𝟙 T` of the morphism given by `x`, which is the object in the goal.
    exact (Z.prop _).prop_iff_of_iso ((X.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso
      ((Pseudofunctor.yonedaCounitIso.{u + 1} X.toSchPseudofunctor T).app x).symm)
  · -- It suffices that the inverse image of `Z` along every morphism `y` from a scheme is closed.
    rw [isClosed_iff, StackInGroupoids.Hom.isClosedImmersion_iff_representableProperty,
      representableProperty_iff_forall_fst]
    intro T y
    suffices h : (Z.comap y).IsClosed by
      rw [← range_twoFiberProduct_fst] at h
      -- The projection `Stack.twoFiberProduct.fst` is a morphism from the stack
      -- `StackInGroupoids.twoFiberProduct y Z.ι` by definition of the latter.
      exact (StackInGroupoids.Hom.isClosedImmersion_iff_representableProperty _).1
        ((isClosed_range_iff (Y := StackInGroupoids.twoFiberProduct y Z.ι) _ _).1 h)
    rw [isClosed_iff_exists_subschemeι]
    let x := (y.app (.mk (op T))).toFunctor.obj ((ofScheme.objEquiv T T).symm (𝟙 T))
    let P ⦃T' : Scheme.{u}⦄ (g : T' ⟶ T) : Prop :=
      Z.prop _ ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)
    have hP ⦃T' : Scheme.{u}⦄ (g : T' ⟶ T) :
        P g ↔ ∀ U : T.affineOpens, P ((g ⁻¹ᵁ U.val).ι ≫ g) := by
      refine ⟨fun hg U ↦ (Z.prop_map_comp_iff g _ x).mpr (Z.map_obj hg _), fun hg ↦ ?_⟩
      refine Z.isLocal.prop_of_covering (Scheme.ofArrows_opens_mem_fppfTopology
        (fun U : T.affineOpens ↦ g ⁻¹ᵁ U.val) ?_) fun V a ha ↦ ?_
      · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
      · obtain ⟨_, b, _, ⟨U⟩, rfl⟩ := ha
        exact (Z.prop_map_comp_iff _ b _).mpr
          (Z.map_obj ((Z.prop_map_comp_iff g _ x).mp (hg U)) b.op.toLoc)
    obtain ⟨K, hK⟩ := Scheme.IdealSheafData.exists_forall_iff_le_ker_of_iSup_eq_top
      (iSup_affineOpens_eq_top T) hP fun U ↦ by
        have : IsAffine U.val := U.property
        obtain ⟨K, hK⟩ := H ((X.toSchPseudofunctor.map U.val.ι.op.toLoc).toFunctor.obj x)
        exact ⟨K, fun T' r ↦ (Z.prop_map_comp_iff U.val.ι r x).trans (hK r)⟩
    refine ⟨K, Substack.ext fun T' M ↦ ?_⟩
    refine (ofMono_subschemeι_prop_iff.trans
      ((hK _).symm.trans (prop_map_app_id_iff Z y _))).trans ?_
    rw [Equiv.symm_apply_apply]

end Scheme

/-! ### Invariant subschemes of an atlas -/

section Atlas

variable {X : StackInGroupoids.{u}} {U : Scheme.{u}} {a : (ofScheme U).Hom X}
  {R : Scheme.{u}} {s t : R ⟶ U} {w : yoneda.obj R ⟶ (Hom.isomGroupoid a).R}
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
  -- `rw [hs, ht]` does not apply, because `W` is a substack of the stack of a sheaf only after
  -- unfolding `ofScheme`.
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
  orderIsoOfComap a (fun V ↦ ofMono V.val.ι) (fun _ _ ↦ ofMono_ι_le_iff)
    (fun V ↦ (isInvariant_ofMono_ι_iff hs ht _).2 V.property)
    (fun _ _ h ↦ (isOpen_comap_iff a _).1 (isOpen_iff_exists_opens.2 ⟨_, h⟩))
    fun Z hZ ↦ by
      obtain ⟨V, hV⟩ := isOpen_iff_exists_opens.1 ((isOpen_comap_iff a Z).2 hZ)
      exact ⟨⟨V, (isInvariant_ofMono_ι_iff hs ht _).1 (hV ▸ isInvariant_comap a Z)⟩, hV⟩

/-- The inverse image in `U` of the open substack corresponding to an invariant open subscheme `V`
is `V`. -/
@[simp]
theorem comap_openSubschemeOrderIso_symm (V : {V : U.Opens // s ⁻¹ᵁ V = t ⁻¹ᵁ V}) :
    ((openSubschemeOrderIso hs ht).symm V).val.comap a = ofMono V.val.ι := by
  rw [openSubschemeOrderIso, comap_orderIsoOfComap_symm]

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
    (fun _ _ ↦ ofMono_subschemeι_le_iff.trans
      (Subtype.coe_le_coe.trans OrderDual.ofDual_le_ofDual))
    (fun I ↦ (isInvariant_ofMono_subschemeι_iff hs ht _).2 (OrderDual.ofDual I).property)
    (fun _ _ h ↦ (isClosed_comap_iff a _).1 (isClosed_iff_exists_subschemeι.2 ⟨_, h⟩))
    fun Z hZ ↦ by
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
  rw [closedSubschemeOrderIso, comap_orderIsoOfComap_symm]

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
  orderIsoOfComap a (fun P ↦ ofMono P.val.arrow) (fun _ _ ↦ ofMono_arrow_le_iff)
    (fun P ↦ (isInvariant_ofMono_arrow_iff hs ht _).2 P.property.2)
    (fun _ P h ↦ (isLocallyClosed_comap_iff a _).1
      (isLocallyClosed_iff_exists_subobject.2 ⟨_, P.property.1, h⟩))
    fun Z hZ ↦ by
      obtain ⟨P, hP, h⟩ :=
        isLocallyClosed_iff_exists_subobject.1 ((isLocallyClosed_comap_iff a Z).2 hZ)
      exact ⟨⟨P, hP, (isInvariant_ofMono_arrow_iff hs ht _).1 (h ▸ isInvariant_comap a Z)⟩, h⟩

/-- The inverse image in `U` of the locally closed substack corresponding to an invariant immersed
subscheme `P` is `P`. -/
@[simp]
theorem comap_locallyClosedSubschemeOrderIso_symm (P : {P : Subobject U // IsImmersion P.arrow ∧
    (Subobject.pullback s).obj P = (Subobject.pullback t).obj P}) :
    ((locallyClosedSubschemeOrderIso hs ht).symm P).val.comap a = ofMono P.val.arrow := by
  rw [locallyClosedSubschemeOrderIso, comap_orderIsoOfComap_symm]

/-- The immersed subscheme of `U` of a locally closed substack `Z` is the inverse image of `Z`. -/
@[simp]
theorem ofMono_locallyClosedSubschemeOrderIso (Z : {Z : Substack X // Z.IsLocallyClosed}) :
    ofMono (locallyClosedSubschemeOrderIso hs ht Z).val.arrow = Z.val.comap a := by
  rw [← comap_locallyClosedSubschemeOrderIso_symm hs ht, OrderIso.symm_apply_apply]

end Atlas

end TauCeti.AlgebraicGeometry.Substack
