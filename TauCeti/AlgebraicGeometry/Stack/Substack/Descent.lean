/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Substack
public import TauCeti.AlgebraicGeometry.Stack.Immersion.Descent

/-!
# Descent of substacks

Given a presentation `p : U ⟶ X`, a substack of `U` comes from `X` precisely when its inverse
images along the two projections from `U ×_X U` agree. The descended substack consists of
objects all of whose local lifts belong to the given substack. This works whenever objects of
`X` lift fppf-locally to `U`, without any representability assumptions.

* `Substack.descentOrderIso` identifies substacks with invariant substacks of the presentation.
* `Substack.isOpen_comap_iff`, `Substack.isClosed_comap_iff` and
  `Substack.isLocallyClosed_comap_iff` restrict this correspondence to each kind of immersion.
* `Substack.orderIsoOfComap` turns a parametrization of the invariant substacks of the presentation
  into a parametrization of the substacks.
* `Substack.exists_comp_ι_iso_iff_exists_comp_comap_ι_iso`
  tests factorization on the presentation.

## References

These are stack-level analogues of Stacks Project, Properties of Algebraic Stacks,
Lemmas 100.9.7, 100.9.8 and 100.9.11 for any fppf-locally essentially surjective morphism.
For the comparison with invariant subspaces and subschemes of an atlas see
`TauCeti.AlgebraicGeometry.Stack.Substack.Subsheaf` and
`TauCeti.AlgebraicGeometry.Stack.Substack.Subscheme`. The identification of the inverse with the
quotient `[Z/R_Z]` is outside the scope of this file.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry (Scheme)
open StackInGroupoids

universe u

variable {X U Y : StackInGroupoids.{u}} (p : U.Hom X)

/-- Invariance under the relation of a presentation means equality of the inverse images
along its two projections. -/
def IsInvariant (W : Substack U) : Prop :=
  comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.fst.{u + 1, u} p p) W =
    comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.snd.{u + 1, u} p p) W

/-- The relation criterion for invariance. -/
theorem isInvariant_iff_comap_eq (W : Substack U) :
    W.IsInvariant p ↔
      comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.fst.{u + 1, u} p p) W =
        comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.snd.{u + 1, u} p p) W :=
  Iff.rfl

/-- Invariance is equivalent to membership being independent of the chosen lift. -/
theorem isInvariant_iff (W : Substack U) :
    W.IsInvariant p ↔ ∀ ⦃T : Scheme.{u}⦄ (y z : U.toSchPseudofunctor.obj (.mk (op T))),
      ((p.app _).toFunctor.obj y ≅ (p.app _).toFunctor.obj z) → (W.prop _ y ↔ W.prop _ z) := by
  rw [isInvariant_iff_comap_eq]
  -- The projections on each fibre evaluate to the two components of a pullback object.
  constructor
  · intro h T y z e
    have he := congrArg (fun V ↦ V.prop _ ⟨y, z, e⟩) h
    exact (comap_prop_iff (Y := twoFiberProduct p p) _ W _).symm.trans
      ((Iff.of_eq he).trans (comap_prop_iff (Y := twoFiberProduct p p) _ W _))
  · intro h
    refine Substack.ext fun T w ↦ ?_
    exact (comap_prop_iff (Y := twoFiberProduct p p) _ W w).trans
      ((h w.fst w.snd w.iso).trans (comap_prop_iff (Y := twoFiberProduct p p)
        (Stack.twoFiberProduct.snd.{u + 1, u} p p) W w).symm)

/-- Every inverse image is invariant. -/
@[simp]
theorem isInvariant_comap (Z : Substack X) : (Z.comap p).IsInvariant p :=
  (isInvariant_iff p _).2 fun _ _ _ e ↦ by
    rw [comap_prop_iff, comap_prop_iff]
    exact (Z.prop _).prop_iff_of_iso e

/-- The largest substack is invariant under every morphism. -/
@[simp]
theorem isInvariant_top : (⊤ : Substack U).IsInvariant p := by
  simpa only [comap_top] using isInvariant_comap p ⊤

/-- Every substack is invariant under the identity. -/
@[simp]
theorem isInvariant_id (W : Substack U) :
    W.IsInvariant (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) := by
  simpa only [comap_id] using
    isInvariant_comap (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) W

/-- The inverse image of `kernMap` recovers exactly the invariant substacks. -/
@[simp]
theorem comap_kernMap_eq_iff (W : Substack U) :
    (W.kernMap p).comap p = W ↔ W.IsInvariant p := by
  refine ⟨fun h ↦ h ▸ isInvariant_comap p _, fun h ↦
    le_antisymm ((gc_comap_kernMap p).l_u_le W) (le_iff.2 ?_)⟩
  intro T y hy
  rw [comap_prop_iff, kernMap_prop_iff]
  intro S a z e
  exact ((isInvariant_iff p W).1 h (T := S.as.unop) _ z
    (p.naturalityObjIso a y ≪≫ e.symm)).1 (W.map_obj hy a)

variable [p.IsLocallyEssSurj Scheme.fppfTopology]

/-- A substack is recovered by testing its inverse image on all lifts. -/
@[simp]
theorem kernMap_comap (Z : Substack X) : (Z.comap p).kernMap p = Z := by
  refine le_antisymm (le_iff.2 ?_) ((gc_comap_kernMap p).le_u_l Z)
  intro T x hx
  rw [kernMap_prop_iff] at hx
  refine Z.isLocal.prop_of_covering (p.localImageSieve_mem Scheme.fppfTopology x)
    fun V a ha ↦ ?_
  obtain ⟨y, ⟨e⟩⟩ := (p.mem_localImageSieve_iff x a).1 ha
  exact (Z.prop _).prop_of_iso e ((comap_prop_iff p Z y).1 (hx a.op.toLoc y e))

/-- Inclusion of substacks can be tested on a presentation. -/
@[simp]
theorem comap_le_comap_iff {Z Z' : Substack X} : Z.comap p ≤ Z'.comap p ↔ Z ≤ Z' :=
  ((gc_comap_kernMap p) Z (Z'.comap p)).trans (by rw [kernMap_comap])

/-- Pullback along a presentation is injective on substacks. -/
theorem comap_injective : Function.Injective (comap p) :=
  Function.LeftInverse.injective (g := kernMap p) (kernMap_comap p)

/-- Equality of substacks can be tested on a presentation. -/
@[simp]
theorem comap_inj {Z Z' : Substack X} : Z.comap p = Z'.comap p ↔ Z = Z' :=
  (comap_injective p).eq_iff

/-- Substacks of a stack correspond, in order, to invariant substacks of any presentation. -/
def descentOrderIso : Substack X ≃o {W : Substack U // W.IsInvariant p} where
  toFun Z := ⟨Z.comap p, isInvariant_comap p Z⟩
  invFun W := W.val.kernMap p
  left_inv := kernMap_comap p
  right_inv W := Subtype.ext ((comap_kernMap_eq_iff p W.val).2 W.property)
  map_rel_iff' := comap_le_comap_iff p

@[simp]
theorem coe_descentOrderIso_apply (Z : Substack X) :
    (descentOrderIso p Z).val = Z.comap p := (rfl)

@[simp]
theorem descentOrderIso_symm_apply (W : {W : Substack U // W.IsInvariant p}) :
    (descentOrderIso p).symm W = W.val.kernMap p := (rfl)

section OrderIsoOfComap

variable {A : Substack X → Prop} {K : Type*} [PartialOrder K] (F : K → Substack U)
  (hle : ∀ k k', F k ≤ F k' ↔ k ≤ k') (hF : ∀ k, (F k).IsInvariant p)
  (hA : ∀ Z k, F k = Z.comap p → A Z) (hex : ∀ Z, A Z → ∃ k, F k = Z.comap p)

/-- Let `F` be an order embedding of a partial order `K` in the substacks of a presentation `U` of
`X`, whose values are the inverse images of the substacks `Z` of `X` with a property `A`. Then these
substacks of `X` correspond, in order, to the elements of `K`. -/
noncomputable def orderIsoOfComap : {Z : Substack X // A Z} ≃o K :=
  (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun k ↦ (⟨(F k).kernMap p, hA _ _ ((comap_kernMap_eq_iff p _).2 (hF k)).symm⟩ :
      {Z : Substack X // A Z})) fun k k' ↦ by
        rw [← hle, ← Subtype.coe_le_coe, ← comap_le_comap_iff p,
          (comap_kernMap_eq_iff p _).2 (hF k), (comap_kernMap_eq_iff p _).2 (hF k')])
    fun Z ↦ by
      obtain ⟨k, hk⟩ := hex _ Z.property
      exact ⟨k, Subtype.ext ((congrArg (kernMap p) hk).trans (kernMap_comap p _))⟩).symm

/-- The inverse image of the substack corresponding to `k` is `F k`. -/
@[simp]
theorem comap_orderIsoOfComap_symm (k : K) :
    ((orderIsoOfComap p F hle hF hA hex).symm k).val.comap p = F k :=
  (comap_kernMap_eq_iff p _).2 (hF k)

/-- The element of `K` corresponding to `Z` describes the inverse image of `Z`. -/
theorem apply_orderIsoOfComap (Z : {Z : Substack X // A Z}) :
    F (orderIsoOfComap p F hle hF hA hex Z) = Z.val.comap p := by
  rw [← comap_orderIsoOfComap_symm p F hle hF hA hex, OrderIso.symm_apply_apply]

end OrderIsoOfComap

/-- Openness of a substack can be checked on a presentation. -/
@[simp]
theorem isOpen_comap_iff (Z : Substack X) : (Z.comap p).IsOpen ↔ Z.IsOpen := by
  rw [← range_twoFiberProduct_fst]
  exact (isOpen_range_iff (Y := twoFiberProduct p Z.ι) _ _).trans
    ((twoFiberProduct.isOpenImmersion_fst_iff p Z.ι).trans Z.isOpen_iff.symm)

/-- Closedness of a substack can be checked on a presentation. -/
@[simp]
theorem isClosed_comap_iff (Z : Substack X) : (Z.comap p).IsClosed ↔ Z.IsClosed := by
  rw [← range_twoFiberProduct_fst]
  exact (isClosed_range_iff (Y := twoFiberProduct p Z.ι) _ _).trans
    ((twoFiberProduct.isClosedImmersion_fst_iff p Z.ι).trans Z.isClosed_iff.symm)

/-- Local closedness of a substack can be checked on a presentation. -/
@[simp]
theorem isLocallyClosed_comap_iff (Z : Substack X) :
    (Z.comap p).IsLocallyClosed ↔ Z.IsLocallyClosed := by
  rw [← range_twoFiberProduct_fst]
  exact (isLocallyClosed_range_iff (Y := twoFiberProduct p Z.ι) _ _).trans
    ((twoFiberProduct.isImmersion_fst_iff p Z.ι).trans Z.isLocallyClosed_iff.symm)

/-- A morphism factors through a substack exactly when the base changed morphism factors
through the inverse image substack on a presentation. Both triangles commute up to isomorphism. -/
theorem exists_comp_ι_iso_iff_exists_comp_comap_ι_iso (Z : Substack X) (f : Y.Hom X) :
    (∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
      Nonempty (g ≫ Z.ι ≅ (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor))) ↔
      ∃ g : (twoFiberProduct p f).toSchPseudofunctor ⟶ (Z.comap p).toStack.toSchPseudofunctor,
        Nonempty (g ≫ (Z.comap p).ι ≅ Stack.twoFiberProduct.fst.{u + 1, u} p f) := by
  refine (exists_comp_ι_iso_iff (Y := Y) (f := f) Z).trans (Iff.trans ?_
    (exists_comp_ι_iso_iff (Y := twoFiberProduct p f)
      (f := Stack.twoFiberProduct.fst.{u + 1, u} p f) (Z.comap p)).symm)
  constructor
  · intro h T w
    rw [comap_prop_iff]
    exact (Z.prop _).prop_of_iso w.iso.symm (h w.snd)
  · intro h T y
    rw [← kernMap_comap p Z, kernMap_prop_iff]
    intro S a z e
    -- The first projection of this pullback object is the chosen lift z.
    exact h (T := S.as.unop)
      ⟨z, (Y.toSchPseudofunctor.map a).toFunctor.obj y, e ≪≫ (f.naturalityObjIso a y).symm⟩

end TauCeti.AlgebraicGeometry.Substack
