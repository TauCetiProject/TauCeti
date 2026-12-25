/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-!
# The trivial vector bundle as a point of the stack of vector bundles

The free sheaves `𝒪_X^n` form a point of the stack of vector bundles of rank `n` and their
isomorphisms, the core of `TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctor n`: the
pullback of `𝒪_Y^n` along `f : X ⟶ Y` is `𝒪_X^n`, compatibly with composition. The automorphism
group of this point over `X` is `GL_n(Γ(X, 𝒪_X))`, compatibly with pullback.

## Main declarations

* `TauCeti.AlgebraicGeometry.Descent.freeVectorBundle n X`: the free sheaf of rank `n` on `X`, as an
  object of the stack over `X`;
* `TauCeti.AlgebraicGeometry.Descent.mapFreeVectorBundleIso n f`: its pullback along `f`, with
  `TauCeti.AlgebraicGeometry.Descent.mapFreeVectorBundleIso_comp` for a composite;
* `TauCeti.AlgebraicGeometry.Descent.autFreeVectorBundleMulEquiv n X`: its automorphism group, with
  `TauCeti.AlgebraicGeometry.Descent.map_autFreeVectorBundleMulEquiv` for pullback.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable (n : ℕ) {X Y Z : Scheme.{u}}

-- Exposed so that its underlying module is definitionally Mathlib's free sheaf, on which the
-- morphisms of the statements below are defined.
/-- The free sheaf of rank `n` on `X`, as an object over `X` of the stack of vector bundles of rank
`n` and their isomorphisms. -/
@[expose]
noncomputable def freeVectorBundle (X : Scheme.{u}) :
    (vectorBundlePseudofunctor n).core.obj (.mk (op X)) :=
  (vectorBundlePseudofunctorEquiv n X).core.inverse.obj ⟨FixedRank.free X n⟩

/-- The finite locally free sheaf corresponding to `freeVectorBundle n X` is the free sheaf of
rank `n`. -/
@[simp]
lemma vectorBundlePseudofunctorEquiv_functor_obj_freeVectorBundle (X : Scheme.{u}) :
    (vectorBundlePseudofunctorEquiv n X).functor.obj (freeVectorBundle n X).of =
      FixedRank.free X n :=
  (rfl)

/-- The pullback of the free sheaf of rank `n` is the free sheaf of rank `n`. -/
noncomputable def mapFreeVectorBundleIso (f : X ⟶ Y) :
    ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.obj (freeVectorBundle n Y) ≅
      freeVectorBundle n X :=
  Core.isoMk (ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n)))))

/-- On underlying modules, `mapFreeVectorBundleIso n f` is Mathlib's identification of the pullback
of a free sheaf. -/
@[simp]
lemma mapFreeVectorBundleIso_hom_iso_hom_hom_hom (f : X ⟶ Y) :
    (mapFreeVectorBundleIso n f).hom.iso.hom.hom.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n))).hom :=
  (rfl)

/-- On underlying modules, the inverse of `mapFreeVectorBundleIso n f` is the inverse of Mathlib's
identification of the pullback of a free sheaf. -/
@[simp]
lemma mapFreeVectorBundleIso_inv_iso_hom_hom_hom (f : X ⟶ Y) :
    (mapFreeVectorBundleIso n f).inv.iso.hom.hom.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n))).inv :=
  (rfl)

/-- The identifications of the pullbacks of free sheaves are compatible with composition. -/
theorem mapFreeVectorBundleIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hh : f ≫ g = h) :
    ((vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
        (by rw [← hh]; rfl)).hom.toNatTrans.app (freeVectorBundle n Z) ≫
      ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map
        (mapFreeVectorBundleIso n g).hom ≫ (mapFreeVectorBundleIso n f).hom =
      (mapFreeVectorBundleIso n h).hom := by
  subst hh
  rw [show (vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc (f ≫ g).op.toLoc rfl =
    (vectorBundlePseudofunctor n).core.mapComp g.op.toLoc f.op.toLoc from
      Pseudofunctor.mapComp'_eq_mapComp _ _ _]
  refine Core.hom_ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_))
  -- On underlying modules this is the compatibility of the pullbacks of `𝒪^n`.
  exact pullbackObjFreeIso_comp f g (ULift.{u} (Fin n))

/-- The automorphism group of the free sheaf of rank `n` on `X`, as an object of the stack of vector
bundles, is `GL_n(Γ(X, 𝒪_X))`. -/
noncomputable def autFreeVectorBundleMulEquiv (X : Scheme.{u}) :
    Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤) ≃* Aut (freeVectorBundle n X) :=
  (Matrix.GeneralLinearGroup.reindex _ Equiv.ulift.symm).trans <|
    generalLinearGroupMulEquivAutFree.trans <|
      ((ObjectProperty.fullyFaithfulι _).autMulEquivOfFullyFaithful
        (FixedRank.free X n)).symm.trans <|
      ((vectorBundlePseudofunctorEquiv n X).fullyFaithfulInverse.autMulEquivOfFullyFaithful
        (FixedRank.free X n)).trans (Core.autMulEquiv _).symm

/-- The automorphism of `𝒪_X^n` given by an invertible matrix `A` is the morphism with matrix
`A`. -/
@[simp]
lemma autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    (autFreeVectorBundleMulEquiv n X A).asIso.hom.iso.hom.hom.hom =
      (freeMatrixHom (A.val.submatrix ULift.down ULift.down)).hom := by
  -- The equivalences composed after `generalLinearGroupMulEquivAutFree` keep the morphism.
  refine (congrArg (fun e : freeVectorBundle n X ≅ freeVectorBundle n X ↦ e.hom.iso.hom.hom.hom)
    (Core.autMulEquiv_symm_apply_asIso (freeVectorBundle n X) _)).trans ?_
  exact congrArg (fun φ ↦ φ.hom) (generalLinearGroupMulEquivAutFree_apply_asIso_hom
    (A.reindex _ Equiv.ulift.{u}.symm))

/-- **Pullback of automorphisms of the free sheaf.** Pulling back along `f : X ⟶ Y` the automorphism
of `𝒪_Y^n` given by an invertible matrix pulls back the entries of the matrix. -/
theorem map_autFreeVectorBundleMulEquiv (f : X ⟶ Y)
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤)) :
    ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map
        (autFreeVectorBundleMulEquiv n Y A).asIso.hom ≫ (mapFreeVectorBundleIso n f).hom =
      (mapFreeVectorBundleIso n f).hom ≫
        (autFreeVectorBundleMulEquiv n X (A.map f.appTop.hom)).asIso.hom := by
  refine Core.hom_ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_))
  have h := pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom f
    (A.val.submatrix (ULift.down.{u}) ULift.down)
  rw [← autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom] at h
  exact h.trans (congrArg (_ ≫ ·)
    (autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom n (A.map f.appTop.hom)).symm)

end TauCeti.AlgebraicGeometry.Descent
