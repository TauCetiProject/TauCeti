/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Ext
public import TauCeti.AlgebraicGeometry.VectorBundle.Thickening.ExactLift
import TauCeti.Algebra.Homology.Ext.Map.ExactRightAdjoint
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.CategoryTheory.Adjunction.IsoUnit

/-!
# Deformations of vector bundles along a square-zero thickening

Let `i : X ⟶ S` be a closed immersion whose ideal sheaf `J` satisfies `J ^ 2 = 0`, and `E` a vector
bundle on `X`. A lift of `E` to `S` is a vector bundle `F` on `S` with an isomorphism `i^* F ≅ E`.
We show that lifts are governed by the cohomology of `𝓗om(E, E ⊗ i^* J)`:

* the automorphisms of a lift that restrict to the identity of `E` form the group
  `H⁰(X, 𝓗om(E, E ⊗ i^* J))`;
* once a lift is chosen, the isomorphism classes of lifts correspond to the elements of
  `H¹(X, 𝓗om(E, E ⊗ i^* J))`.

No separatedness or affineness hypothesis is needed. When `i^* J` is trivial, for instance for the
first-order thickening of `X` by the dual numbers, the coefficient sheaf is the endomorphism bundle
of `E`.

A lift `F` is an extension of `i_* E` by `F ⊗ J ≅ i_* E ⊗ J`, so it has a class in
`Ext¹(i_* E, i_* E ⊗ J)`. The difference of the classes of two lifts is the class of an extension
annihilated by `J`, hence comes from `Ext¹(E, E ⊗ i^* J)` on `X`. Conversely, adding such a class to
the class of a lift gives an exact lift, which is again a vector bundle.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.BundleLift`: the category of lifts of `E` to `S`.
* `AlgebraicGeometry.Scheme.Modules.BundleLift.difference`: the difference of two lifts, in
  `Ext¹(E, E ⊗ i^* J)`.
* `AlgebraicGeometry.Scheme.Modules.BundleLift.isoClassesEquivExt` and
  `AlgebraicGeometry.Scheme.Modules.BundleLift.isoClassesEquivCohomology`: isomorphism classes of
  lifts, in terms of `Ext¹` and of first cohomology.
* `AlgebraicGeometry.Scheme.Modules.BundleLift.autEquiv` and
  `AlgebraicGeometry.Scheme.Modules.BundleLift.autEquivCohomology`: automorphisms of a lift, in
  terms of morphisms `E ⟶ E ⊗ i^* J` and of global sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.BundleLift.difference_add_difference`,
  `AlgebraicGeometry.Scheme.Modules.BundleLift.difference_eq_zero_iff` and
  `AlgebraicGeometry.Scheme.Modules.BundleLift.exists_difference_eq`: isomorphism classes of lifts
  are a torsor under `Ext¹(E, E ⊗ i^* J)`, if there is a lift.

## References

* R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Theorem 7.1.
* [Stacks Project, Section 08KY](https://stacks.math.columbia.edu/tag/08KY), deformations of
  modules along first-order thickenings.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian AlgebraicGeometry Scheme.Modules
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (i : X ⟶ S) [IsClosedImmersion i]

/-- The twist `E ⊗ i^* J` of a sheaf of modules `E` on `X` by the restriction to `X` of the ideal
sheaf `J` of `i : X ⟶ S`, that is, by the conormal sheaf `J / J ^ 2`. -/
abbrev conormalTwist (E : X.Modules) : X.Modules := E ⊗ (pullback i).obj i.ker.sheaf

/-- The projection formula `i_* (E ⊗ i^* J) ≅ i_* E ⊗ J` for the ideal sheaf `J` of `i`. Its inverse
is the projection morphism `Scheme.Hom.tensorPushforwardHom`, up to the symmetry of the tensor
product; see `pushforwardConormalTwistIso_inv`. -/
def pushforwardConormalTwistIso (E : X.Modules) [E.IsQuasicoherent] :
    (pushforward i).obj (conormalTwist i E) ≅ (pushforward i).obj E ⊗ i.ker.sheaf :=
  (pushforward i).mapIso (β_ _ _) ≪≫ (asIso (i.tensorPushforwardHom i.ker.sheaf E)).symm ≪≫ β_ _ _

/-- The inverse of `pushforwardConormalTwistIso` is the projection morphism, up to the symmetry of
the tensor product. -/
@[simp]
theorem pushforwardConormalTwistIso_inv (E : X.Modules) [E.IsQuasicoherent] :
    (pushforwardConormalTwistIso i E).inv =
      (β_ ((pushforward i).obj E) i.ker.sheaf).hom ≫ i.tensorPushforwardHom i.ker.sheaf E ≫
        (pushforward i).map (β_ E ((pullback i).obj i.ker.sheaf)).inv := by
  simp [pushforwardConormalTwistIso, SymmetricCategory.braiding_swap_eq_inv_braiding]

omit [IsClosedImmersion i] in
/-- The ideal sheaf of `i` kills `i_* E ⊗ J`. -/
private theorem tensorSheafιNatTrans_app_pushforward_tensor_eq_zero (E : X.Modules) :
    i.ker.tensorSheafιNatTrans.app ((pushforward i).obj E ⊗ i.ker.sheaf) = 0 :=
  (i.ker.tensorSheafιNatTrans_app _).trans
    (IdealSheafData.tensorSheafι_tensor_eq_zero_left (tensorSheafι_pushforward_eq_zero i E) _)

/-- Pushforward `Ext¹(E, E ⊗ i^* J) ⟶ Ext¹(i_* E, i_* E ⊗ J)`. -/
private def pushExt (E : X.Modules) [E.IsQuasicoherent] :
    Ext.{u} E (conormalTwist i E) 1 →+
      Ext.{u} ((pushforward i).obj E) ((pushforward i).obj E ⊗ i.ker.sheaf) 1 :=
  (TauCeti.extAddEquivOfIso (Iso.refl _) (pushforwardConormalTwistIso i E) 1).toAddMonoidHom.comp
    ((pushforward i).mapExtAddHom E (conormalTwist i E) 1)

private theorem pushExt_injective (E : X.Modules) [E.IsQuasicoherent] :
    Function.Injective (pushExt i E) :=
  (TauCeti.extAddEquivOfIso _ _ 1).injective.comp
    ((pullbackPushforwardAdjunction i).mapExt_one_injective_of_isIso_unit_app E _)

private theorem exists_pushExt_eq_iff (E : X.Modules) [E.IsQuasicoherent]
    (x : Ext.{u} ((pushforward i).obj E) ((pushforward i).obj E ⊗ i.ker.sheaf) 1) :
    (∃ β, pushExt i E β = x) ↔ i.ker.tensorSheafιNatTrans.extMul
      (tensorSheafιNatTrans_app_pushforward_tensor_eq_zero i E)
      (tensorSheafιNatTrans_app_pushforward_eq_zero i E) x = 0 := by
  let e := TauCeti.extAddEquivOfIso (Iso.refl ((pushforward i).obj E))
    (pushforwardConormalTwistIso i E) 1
  have : (conormalTwist i E).IsQuasicoherent := inferInstance
  trans ∃ β, (pushforward i).mapExtAddHom E (conormalTwist i E) 1 β = e.symm x
  · exact exists_congr fun β ↦ e.eq_symm_apply.symm
  refine (exists_mapExactFunctor_pushforward_eq_iff (e.symm x)).trans ?_
  -- `extMul` is natural in the second variable, and the comparison is an isomorphism
  have h := i.ker.tensorSheafιNatTrans.extMul_naturality
    (tensorSheafιNatTrans_app_pushforward_eq_zero i _)
    (tensorSheafιNatTrans_app_pushforward_eq_zero i E)
    (tensorSheafιNatTrans_app_pushforward_tensor_eq_zero i E)
    (tensorSheafιNatTrans_app_pushforward_eq_zero i E) (x := e.symm x) (x' := x)
    (a := (pushforwardConormalTwistIso i E).hom) (c := 𝟙 _)
    (by
      rw [Ext.mk₀_id_comp]
      exact .trans (by rw [TauCeti.extAddEquivOfIso_apply]; exact (Ext.mk₀_id_comp _).symm)
        (e.apply_symm_apply x))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [h]
  exact ⟨fun h ↦ by rw [h, zero_comp], fun h ↦ by
    rwa [← cancel_mono (pushforwardConormalTwistIso i E).hom, zero_comp]⟩

variable {i} (hi : i.ker ^ 2 = ⊥)

variable (i) in
/-- The property of an object `i^* F ⟶ E` over `E` of being a lift of `E`: `F` is finite locally
free and the morphism is an isomorphism. -/
def isBundleLift (E : X.Modules) : ObjectProperty (CostructuredArrow (pullback i) E) := fun A ↦
  isFiniteLocallyFree S A.left ∧ IsIso A.hom

omit [IsClosedImmersion i] in
/-- An object `i^* F ⟶ E` over `E` is a lift of `E` if and only if `F` is finite locally free and
the morphism is an isomorphism. -/
@[simp]
theorem isBundleLift_iff {E : X.Modules} {A : CostructuredArrow (pullback i) E} :
    isBundleLift i E A ↔ isFiniteLocallyFree S A.left ∧ IsIso A.hom :=
  Iff.rfl

variable (i) in
/-- **Lifts of a vector bundle.** The objects are the finite locally free sheaves `F` on `S` with an
isomorphism `i^* F ≅ E`, and the morphisms are the morphisms of sheaves of modules on `S` that are
compatible with these isomorphisms. -/
abbrev BundleLift (E : X.Modules) := (isBundleLift i E).FullSubcategory

namespace BundleLift

variable {E : X.Modules}

omit [IsClosedImmersion i] in
/-- The lift of `E` given by a finite locally free sheaf `F` on `S` and an isomorphism
`φ : i^* F ⟶ E`. -/
abbrev mk' {F : S.Modules} (hF : Scheme.Modules.isFiniteLocallyFree S F)
    (φ : (pullback i).obj F ⟶ E) [hφ : IsIso φ] : BundleLift i E :=
  ⟨.mk φ, isBundleLift_iff.2 ⟨hF, hφ⟩⟩

omit [IsClosedImmersion i] in
/-- The sheaf on `S` underlying a lift is finite locally free. -/
theorem isFiniteLocallyFree_left (A : BundleLift i E) :
    Scheme.Modules.isFiniteLocallyFree S A.obj.left :=
  (isBundleLift_iff.1 A.property).1

omit [IsClosedImmersion i] in
/-- The structure morphism `i^* F ⟶ E` of a lift `F` of `E` is an isomorphism. -/
instance isIso_hom (A : BundleLift i E) : IsIso A.obj.hom :=
  (isBundleLift_iff.1 A.property).2

/-- The morphism `F ⟶ i_* E` adjoint to the isomorphism `i^* F ≅ E` of a lift `F` of `E`. -/
def toPushforward (A : BundleLift i E) : A.obj.left ⟶ (pushforward i).obj E :=
  (pullbackPushforwardAdjunction i).homEquiv _ _ A.obj.hom

omit [IsClosedImmersion i] in
/-- `toPushforward` is the transpose of the structure morphism `i^* F ⟶ E`. -/
theorem toPushforward_def (A : BundleLift i E) :
    A.toPushforward = (pullbackPushforwardAdjunction i).homEquiv _ _ A.obj.hom :=
  (rfl)

omit [IsClosedImmersion i] in
/-- The transpose of `toPushforward` is the structure morphism `i^* F ⟶ E`. -/
@[simp]
theorem homEquiv_symm_toPushforward (A : BundleLift i E) :
    ((pullbackPushforwardAdjunction i).homEquiv _ _).symm A.toPushforward = A.obj.hom := by
  rw [toPushforward_def, Equiv.symm_apply_apply]

omit [IsClosedImmersion i] in
/-- A morphism of the underlying bundles is compatible with the morphisms to `i_* E` if and only if
it is compatible with the isomorphisms on `X`. -/
theorem comp_toPushforward_iff {A B : BundleLift i E} (f : A.obj.left ⟶ B.obj.left) :
    f ≫ B.toPushforward = A.toPushforward ↔ (pullback i).map f ≫ B.obj.hom = A.obj.hom := by
  rw [toPushforward_def, toPushforward_def, ← Adjunction.homEquiv_naturality_left,
    ((pullbackPushforwardAdjunction i).homEquiv _ _).apply_eq_iff_eq]

omit [IsClosedImmersion i] in
/-- A sheaf of modules `E` that has a lift is finite locally free, being isomorphic to `i^* F` for a
vector bundle `F`. -/
theorem isFiniteLocallyFree (A : BundleLift i E) : isFiniteLocallyFree X E :=
  (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso (asIso A.obj.hom)
    (isFiniteLocallyFree_pullback i A.isFiniteLocallyFree_left)

omit [IsClosedImmersion i] in
/-- A sheaf of modules `E` that has a lift is quasi-coherent. -/
theorem isQuasicoherent (A : BundleLift i E) : E.IsQuasicoherent :=
  E.isQuasicoherent_of_isFiniteLocallyFree A.isFiniteLocallyFree

/-- A lift `F` of `E` is an exact lift of `i_* E`: the sequence `0 ⟶ F ⊗ J ⟶ F ⟶ i_* E ⟶ 0` is
exact. -/
theorem isExactLift (A : BundleLift i E) :
    i.ker.tensorSheafιNatTrans.IsExactLift A.toPushforward := by
  have hA := A.isFiniteLocallyFree_left
  have := A.obj.left.isQuasicoherent_of_isFiniteLocallyFree hA
  have := hA.1
  have := hA.2
  rw [toPushforward_def]
  exact isExactLift_of_isIso _ A.obj.hom

variable (i E) in
/-- The functor from lifts of `E` to the objects over `i_* E`. -/
-- The body is exposed because `toOver_map_left` typechecks only after unfolding `(toOver i E).obj`.
@[expose]
def toOver : BundleLift i E ⥤ Over ((pushforward i).obj E) where
  obj A := .mk A.toPushforward
  map f := Over.homMk f.hom.left ((comp_toPushforward_iff _).2 (CostructuredArrow.w f.hom))

omit [IsClosedImmersion i] in
/-- The object over `i_* E` of a lift `F` is `F ⟶ i_* E`. -/
@[simp]
theorem toOver_obj (A : BundleLift i E) : (toOver i E).obj A = Over.mk A.toPushforward :=
  (rfl)

omit [IsClosedImmersion i] in
/-- `toOver` does not change the underlying morphism of sheaves of modules on `S`. -/
@[simp]
theorem toOver_map_left {A B : BundleLift i E} (f : A ⟶ B) :
    ((toOver i E).map f).left = f.hom.left :=
  (rfl)

/-- The functor from lifts of `E` to the objects over `i_* E` is fully faithful. -/
def fullyFaithfulToOver : (toOver i E).FullyFaithful where
  preimage f := ⟨CostructuredArrow.homMk f.left ((comp_toPushforward_iff _).1 (Over.w f))⟩

omit [IsClosedImmersion i] in
/-- Lifts are isomorphic if and only if the underlying bundles are isomorphic over `i_* E`. -/
theorem nonempty_iso_iff (A B : BundleLift i E) : Nonempty (A ≅ B) ↔
    ∃ e : A.obj.left ≅ B.obj.left, e.hom ≫ B.toPushforward = A.toPushforward :=
  ⟨fun ⟨e⟩ ↦ ⟨(Over.forget _).mapIso ((toOver i E).mapIso e), Over.w ((toOver i E).map e.hom)⟩,
    fun ⟨e, he⟩ ↦ ⟨fullyFaithfulToOver.preimageIso (Over.isoMk e he)⟩⟩

/-- The class in `Ext¹(i_* E, i_* E ⊗ J)` of a lift `F` of `E`, that is, of the extension
`0 ⟶ F ⊗ J ⟶ F ⟶ i_* E ⟶ 0` with `F ⊗ J` identified with `i_* E ⊗ J`. -/
def liftClass (A : BundleLift i E) :
    Ext.{u} ((pushforward i).obj E) ((pushforward i).obj E ⊗ i.ker.sheaf) 1 :=
  A.isExactLift.extClass (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi)

/-- `liftClass` is the class of the exact lift `F ⟶ i_* E`. -/
theorem liftClass_def (A : BundleLift i E) :
    A.liftClass hi =
      A.isExactLift.extClass (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi) :=
  (rfl)

/-- Lifts are isomorphic if and only if their classes agree. -/
theorem liftClass_eq_iff (A B : BundleLift i E) :
    A.liftClass hi = B.liftClass hi ↔ Nonempty (A ≅ B) := by
  rw [liftClass_def, liftClass_def, A.isExactLift.extClass_eq_iff, nonempty_iso_iff]

private theorem extMul_liftClass (A : BundleLift i E) :
    i.ker.tensorSheafιNatTrans.extMul
      ((IdealSheafData.isSquareZero_tensorSheafιNatTrans hi).app_obj _)
      (tensorSheafιNatTrans_app_pushforward_eq_zero i E) (A.liftClass hi) = 𝟙 _ := by
  rw [liftClass_def]
  exact A.isExactLift.extMul_extClass _

private theorem exists_pushExt_eq_sub [E.IsQuasicoherent] (A B : BundleLift i E) :
    ∃ β, pushExt i E β = A.liftClass hi - B.liftClass hi := by
  rw [exists_pushExt_eq_iff, map_sub, extMul_liftClass, extMul_liftClass, sub_self]

/-- The difference of two lifts of `E`, in `Ext¹(E, E ⊗ i^* J)`. It is characterized by
`mapExactFunctor_difference`. -/
def difference (A B : BundleLift i E) : Ext.{u} E (conormalTwist i E) 1 :=
  have := A.isQuasicoherent
  (exists_pushExt_eq_sub hi A B).choose

private theorem pushExt_difference [E.IsQuasicoherent] (A B : BundleLift i E) :
    pushExt i E (difference hi A B) = A.liftClass hi - B.liftClass hi :=
  (exists_pushExt_eq_sub hi A B).choose_spec

/-- The pushforward of the difference of two lifts is the difference of their classes. -/
theorem mapExactFunctor_difference [E.IsQuasicoherent] (A B : BundleLift i E) :
    ((difference hi A B).mapExactFunctor (pushforward i)).comp
      (Ext.mk₀ (pushforwardConormalTwistIso i E).hom) (add_zero 1) =
        A.liftClass hi - B.liftClass hi := by
  rw [← pushExt_difference]
  simp [pushExt]

/-- Differences of lifts are additive. -/
@[simp]
theorem difference_add_difference (A B C : BundleLift i E) :
    difference hi A B + difference hi B C = difference hi A C :=
  have := A.isQuasicoherent
  pushExt_injective i E (by simp [pushExt_difference])

/-- The difference of two lifts vanishes if and only if they are isomorphic. -/
@[simp]
theorem difference_eq_zero_iff (A B : BundleLift i E) :
    difference hi A B = 0 ↔ Nonempty (A ≅ B) := by
  have := A.isQuasicoherent
  rw [← (pushExt_injective i E).eq_iff, pushExt_difference, map_zero, sub_eq_zero,
    liftClass_eq_iff]

/-- **Every class is a difference of lifts.** For a lift `A` of `E`, every class in
`Ext¹(E, E ⊗ i^* J)` is the difference of some lift and `A`. -/
theorem exists_difference_eq (A : BundleLift i E)
    (β : Ext.{u} E (conormalTwist i E) 1) : ∃ B : BundleLift i E, difference hi B A = β := by
  have := A.isQuasicoherent
  have hx := (exists_pushExt_eq_iff i E (pushExt i E β)).1 ⟨β, rfl⟩
  obtain ⟨M, u, hu, hc⟩ := (NatTrans.exists_isExactLift_extClass_eq_iff
    (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi)
    (tensorSheafιNatTrans_app_pushforward_eq_zero i E) (pushExt i E β + A.liftClass hi)).2
    (by rw [map_add, hx, extMul_liftClass, zero_add])
  -- the lift `M` is quasi-coherent, being an extension of `i_* E` by `M ⊗ J ≅ i_* E ⊗ J`
  have : M.IsQuasicoherent := (Scheme.Modules.isQuasicoherent S).prop_X₂_of_shortExact hu.shortExact
    ((Scheme.Modules.isQuasicoherent S).prop_of_iso
      (@asIso _ _ _ _ _ (hu.isIso_map (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi))).symm
      (inferInstanceAs ((pushforward i).obj E ⊗ i.ker.sheaf).IsQuasicoherent))
    (inferInstanceAs ((pushforward i).obj E).IsQuasicoherent)
  have h₁ : Mono (i.ker.tensorSheafι M) := (isExactLift_iff.1 hu).1
  let φ := ((pullbackPushforwardAdjunction i).homEquiv M E).symm u
  have h₂ : IsIso φ := hu.isIso_homEquiv_symm
  let B : BundleLift i E := .mk' (isFiniteLocallyFree_of_mono_tensorSheafι hi M
    ((Scheme.Modules.isFiniteLocallyFree X).prop_of_iso (asIso φ).symm A.isFiniteLocallyFree)) φ
  have hB : B.toPushforward = u := B.toPushforward_def.trans (Equiv.apply_symm_apply _ u)
  refine ⟨B, pushExt_injective i E ?_⟩
  have hc' : B.liftClass hi = pushExt i E β + A.liftClass hi := by
    rw [← hc, liftClass_def]
    simp only [hB]
  rw [pushExt_difference, hc', add_sub_cancel_right]

/-- **Lifts of a vector bundle and extensions.** If `E` has a lift `A`, the isomorphism classes of
lifts correspond to the elements of `Ext¹(E, E ⊗ i^* J)`, a lift corresponding to its difference
with `A`. -/
def isoClassesEquivExt (A : BundleLift i E) :
    Quotient (isIsomorphicSetoid (BundleLift i E)) ≃ Ext.{u} E (conormalTwist i E) 1 :=
  have key (B C : BundleLift i E) : difference hi B A = difference hi C A ↔ Nonempty (B ≅ C) := by
    rw [← difference_eq_zero_iff hi, ← difference_add_difference hi B C A, add_eq_right]
  .ofBijective (Quotient.lift (difference hi · A) fun B C h ↦ (key B C).2 h)
    ⟨by rintro ⟨B⟩ ⟨C⟩ h; exact Quotient.sound ((key B C).1 h), fun β ↦ by
      obtain ⟨B, rfl⟩ := exists_difference_eq hi A β
      exact ⟨Quotient.mk _ B, rfl⟩⟩

/-- The class of a lift `B` is its difference with `A`. -/
@[simp]
theorem isoClassesEquivExt_mk (A B : BundleLift i E) :
    isoClassesEquivExt hi A (Quotient.mk _ B) = difference hi B A :=
  (rfl)

/-- Pushforward `Hom(E, E ⊗ i^* J) ≃ Hom(i_* E, i_* E ⊗ J)`. -/
private def pushHom (E : X.Modules) [E.IsQuasicoherent] : (E ⟶ conormalTwist i E) ≃+
    ((pushforward i).obj E ⟶ (pushforward i).obj E ⊗ i.ker.sheaf) :=
  .ofBijective (AddMonoidHom.mk' (fun a ↦ (pushforward i).map a ≫
      (pushforwardConormalTwistIso i E).hom) fun a b ↦ by simp)
    ⟨fun a b h ↦ (pushforward i).map_injective ((cancel_mono _).1 h), fun b ↦ by
      obtain ⟨a, ha⟩ := (pullbackPushforwardAdjunction i).map_surjective_of_isIso_unit_app E _
        (b ≫ (pushforwardConormalTwistIso i E).inv)
      exact ⟨a, by rw [AddMonoidHom.mk'_apply, ha, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]⟩⟩

private theorem pushHom_apply (E : X.Modules) [E.IsQuasicoherent] (a : E ⟶ conormalTwist i E) :
    pushHom E a = (pushforward i).map a ≫ (pushforwardConormalTwistIso i E).hom :=
  rfl

/-- **Automorphisms of a lift.** The automorphisms of a lift `F` of `E` that restrict to the
identity of `E` form a group isomorphic to `Hom(E, E ⊗ i^* J)`. A morphism `a` corresponds to the
automorphism `𝟙 + (F ⟶ i_* E ⟶ i_* (E ⊗ i^* J) ≅ i_* E ⊗ J ≅ F ⊗ J ⟶ F)`, see
`autEquiv_ofAdd_asIso_hom_hom_left`. -/
def autEquiv (A : BundleLift i E) : Multiplicative (E ⟶ conormalTwist i E) ≃* Aut A :=
  have := A.isQuasicoherent
  ((pushHom E).toMultiplicative.trans
    (A.isExactLift.autEquiv (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi))).trans
      (fullyFaithfulToOver.autMulEquivOfFullyFaithful A).symm

include hi in
/-- The morphism `F ⊗ J ⟶ i_* E ⊗ J` for a lift `F` of `E` is an isomorphism. -/
theorem isIso_toPushforward_whiskerRight (A : BundleLift i E) :
    IsIso (A.toPushforward ▷ i.ker.sheaf) :=
  A.isExactLift.isIso_map (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi)

/-- The automorphism of `F` over `i_* E` underlying `autEquiv`. -/
private theorem mapAut_toOver_autEquiv [E.IsQuasicoherent] (A : BundleLift i E)
    (a : E ⟶ conormalTwist i E) :
    fullyFaithfulToOver.autMulEquivOfFullyFaithful A (autEquiv hi A (.ofAdd a)) =
      A.isExactLift.autEquiv (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi)
        (.ofAdd (pushHom E a)) :=
  (fullyFaithfulToOver.autMulEquivOfFullyFaithful A).apply_symm_apply _

/-- The formula for the automorphism of a lift defined by `a : E ⟶ E ⊗ i^* J`. -/
theorem autEquiv_ofAdd_asIso_hom_hom_left [E.IsQuasicoherent] (A : BundleLift i E)
    [IsIso (A.toPushforward ▷ i.ker.sheaf)]
    (a : E ⟶ conormalTwist i E) :
    (autEquiv hi A (.ofAdd a)).asIso.hom.hom.left = 𝟙 A.obj.left +
      A.toPushforward ≫ (pushforward i).map a ≫ (pushforwardConormalTwistIso i E).hom ≫
        inv (A.toPushforward ▷ i.ker.sheaf) ≫ i.ker.tensorSheafι A.obj.left := by
  have : IsIso ((tensorRight i.ker.sheaf).map A.toPushforward) :=
    isIso_toPushforward_whiskerRight hi A
  have h := A.isExactLift.autEquiv_apply_asIso_hom_left
    (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi) (.ofAdd (pushHom E a))
  rw [← mapAut_toOver_autEquiv, toAdd_ofAdd, pushHom_apply] at h
  simpa using h

/-- **Automorphisms of a lift and global sections.** The automorphisms of a lift of `E` that
restrict to the identity of `E` form a group isomorphic to `H⁰(X, 𝓗om(E, E ⊗ i^* J))`. -/
def autEquivCohomology (A : BundleLift i E) :
    Multiplicative (Cohomology ((ihom E).obj (conormalTwist i E)) 0) ≃* Aut A :=
  (homAddEquivCohomologyZeroIhom E _).symm.toMultiplicative.trans (autEquiv hi A)

/-- `autEquivCohomology` is `autEquiv` after identifying global sections with morphisms. -/
@[simp]
theorem autEquivCohomology_apply (A : BundleLift i E)
    (c : Multiplicative (Cohomology ((ihom E).obj (conormalTwist i E)) 0)) :
    autEquivCohomology hi A c =
      autEquiv hi A (.ofAdd ((homAddEquivCohomologyZeroIhom E _).symm c.toAdd)) :=
  (rfl)

/-- **Lifts of a vector bundle and first cohomology.** If `E` has a lift `A` along
the square-zero thickening `i : X ⟶ S`, the isomorphism classes of lifts correspond to the elements
of `H¹(X, 𝓗om(E, E ⊗ i^* J))`, a lift corresponding to its difference with `A`. -/
def isoClassesEquivCohomology (A : BundleLift i E) :
    Quotient (isIsomorphicSetoid (BundleLift i E)) ≃
      Cohomology ((ihom E).obj (conormalTwist i E)) 1 :=
  have := A.isFiniteLocallyFree.1
  have := A.isFiniteLocallyFree.2
  (isoClassesEquivExt hi A).trans (extOneAddEquivCohomologyIhom E _).toEquiv

/-- The class of a lift `B` is the image of its difference with `A`. -/
@[simp]
theorem isoClassesEquivCohomology_mk [E.IsLocallyFree] [E.IsFiniteType] (A B : BundleLift i E) :
    isoClassesEquivCohomology hi A (Quotient.mk _ B) =
      extOneAddEquivCohomologyIhom E _ (difference hi B A) :=
  (rfl)

end BundleLift

end AlgebraicGeometry.Scheme.Modules
