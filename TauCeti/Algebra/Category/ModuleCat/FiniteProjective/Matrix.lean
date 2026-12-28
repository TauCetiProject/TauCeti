/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Morita
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs

/-!
# The matrix Morita equivalence of finitely generated projective right modules

For a ring `R` and a finite nonempty index type `ι`, a finitely generated projective right
`R`-module `P` gives the finitely generated projective right `Matrix ι ι R`-module `P^ι` of rows, on
which matrices act by `(v · A) j = ∑ i, v i · A i j`. This is an equivalence of categories. It is
Mathlib's matrix Morita equivalence `ModuleCat.matrixEquivalence` for the left modules over `Rᵐᵒᵖ`
that encode right `R`-modules, transported along the transpose isomorphism
`(Matrix ι ι R)ᵐᵒᵖ ≃+* Matrix ι ι Rᵐᵒᵖ` (`RingEquiv.mopMatrix`).

## Main definitions

* `TauCeti.FiniteProjectiveRight.matrixEquivalence R ι`: the matrix Morita equivalence between
  finitely generated projective right modules over `R` and over `Matrix ι ι R`, `P ↦ P^ι`.
* `TauCeti.FiniteProjectiveRight.matrixEquivalenceObjObjIso` and
  `TauCeti.FiniteProjectiveRight.matrixEquivalenceObjIso`: the image of `P` is isomorphic to any
  module identified with the rows `P^ι` compatibly with the action of matrices.

## Main results

* `TauCeti.FiniteProjectiveRight.matrixEquivalenceObjIso_inv_comp_map_comp_hom_apply`: the
  matrix Morita equivalence applies a morphism to each row.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Example 2.1.2, for the Morita equivalence of finitely generated projective modules over `R` and
  `Mₙ(R)`.
* T. Y. Lam, *Lectures on Modules and Rings*, GTM 189 (1999), §17B, for the matrix Morita
  equivalence.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped Matrix.Module

universe u

namespace FiniteProjectiveRight

open MulOpposite

variable (R : Type u) [Ring R] (ι : Type) [Fintype ι] [DecidableEq ι]

/-- **The matrix Morita equivalence for right modules.** For a nonempty finite type `ι`, the
equivalence between finitely generated projective right `R`-modules and finitely generated
projective right `Matrix ι ι R`-modules sending `P` to the module `P^ι` of rows, on which matrices
act by `(v · A) j = ∑ i, v i · A i j` (`TauCeti.FiniteProjectiveRight.matrixEquivalenceObjIso`). It
is Mathlib's matrix Morita equivalence `ModuleCat.matrixEquivalence` for `Rᵐᵒᵖ`, followed by the
transport along `(Matrix ι ι R)ᵐᵒᵖ ≃+* Matrix ι ι Rᵐᵒᵖ`. -/
noncomputable def matrixEquivalence [Nonempty ι] :
    FiniteProjectiveRight R ≌ FiniteProjectiveRight (Matrix ι ι R) :=
  (ModuleCat.matrixEquivalence Rᵐᵒᵖ
      (Classical.arbitrary ι)).finiteProjectiveModulesEquivalence.trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (RingEquiv.mopMatrix (m := ι) (α := R)).symm).finiteProjectiveModulesEquivalence

/-- The column module `P^ι` over `Matrix ι ι Rᵐᵒᵖ`, restricted to `(Matrix ι ι R)ᵐᵒᵖ`, is linearly
isomorphic to any right `Matrix ι ι R`-module `N` with an additive isomorphism `(ι → P) ≃+ N`
carrying the row action `(v · A) j = ∑ i, v i · A i j` to the action on `N`. -/
private noncomputable def moritaLinearEquiv (P : ModuleCat.{u} Rᵐᵒᵖ)
    (N : ModuleCat.{u} (Matrix ι ι R)ᵐᵒᵖ) (e : (ι → P) ≃+ N)
    (he : ∀ (A : Matrix ι ι R) (v : ι → P), e (fun j ↦ ∑ i, op (A i j) • v i) = op A • e v) :
    (ModuleCat.restrictScalars.{u} (RingEquiv.mopMatrix (m := ι) (α := R)).symm.toRingHom).obj
      (ModuleCat.of (Matrix ι ι Rᵐᵒᵖ) (ι → P)) ≃ₗ[(Matrix ι ι R)ᵐᵒᵖ] N :=
  { e with
    map_smul' := fun c v ↦ by
      rw [ModuleCat.restrictScalars.smul_def]
      refine (congrArg e (funext fun j ↦ ?_)).trans (he c.unop v)
      exact (Matrix.Module.smul_apply _ _ _).trans (by simp) }

/-- The two steps of the matrix Morita equivalence on modules, unfolded: the column module `P^ι`
over `Matrix ι ι Rᵐᵒᵖ`, restricted to `(Matrix ι ι R)ᵐᵒᵖ`. -/
private noncomputable def moritaRestrictIso [Nonempty ι] (P : ModuleCat.{u} Rᵐᵒᵖ) :
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        (RingEquiv.mopMatrix (m := ι) (α := R)).symm).functor.obj
      ((ModuleCat.matrixEquivalence Rᵐᵒᵖ (Classical.arbitrary ι)).functor.obj P) ≅
    (ModuleCat.restrictScalars.{u} (RingEquiv.mopMatrix (m := ι) (α := R)).symm.toRingHom).obj
      (ModuleCat.of (Matrix ι ι Rᵐᵒᵖ) (ι → P)) :=
  Iso.refl _

variable {R ι}

/-- The module underlying the image of `P` under the matrix Morita equivalence is isomorphic to any
right `Matrix ι ι R`-module `N` with an additive isomorphism `e : (ι → P) ≃+ N` carrying the row
action `(v · A) j = ∑ i, v i · A i j` to the action on `N`; the isomorphism is `e` on rows. Unlike
`TauCeti.FiniteProjectiveRight.matrixEquivalenceObjIso`, `N` need not be known to be finitely
generated and projective, so this isomorphism can prove that it is. -/
noncomputable def matrixEquivalenceObjObjIso [Nonempty ι] (P : FiniteProjectiveRight R)
    (N : ModuleCat.{u} (Matrix ι ι R)ᵐᵒᵖ) (e : (ι → P.obj) ≃+ N)
    (he : ∀ (A : Matrix ι ι R) (v : ι → P.obj),
      e (fun j ↦ ∑ i, op (A i j) • v i) = op A • e v) :
    ((matrixEquivalence R ι).functor.obj P).obj ≅ N :=
  eqToIso (Equivalence.finiteProjectiveModulesEquivalence_functor_obj_obj _ _) ≪≫
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv _).functor.mapIso
      (eqToIso (Equivalence.finiteProjectiveModulesEquivalence_functor_obj_obj _ _)) ≪≫
    moritaRestrictIso R ι P.obj ≪≫ (moritaLinearEquiv R ι P.obj N e he).toModuleIso

/-- The image of `P` under the matrix Morita equivalence is isomorphic to any finitely generated
projective right `Matrix ι ι R`-module `N` with an additive isomorphism `e : (ι → P) ≃+ N` carrying
the row action `(v · A) j = ∑ i, v i · A i j` to the action on `N`; the isomorphism is `e` on
rows. -/
noncomputable def matrixEquivalenceObjIso [Nonempty ι] (P : FiniteProjectiveRight R)
    (N : FiniteProjectiveRight (Matrix ι ι R)) (e : (ι → P.obj) ≃+ N.obj)
    (he : ∀ (A : Matrix ι ι R) (v : ι → P.obj),
      e (fun j ↦ ∑ i, op (A i j) • v i) = op A • e v) :
    (matrixEquivalence R ι).functor.obj P ≅ N :=
  ObjectProperty.isoMk _ (matrixEquivalenceObjObjIso P N.obj e he)

/-- **The matrix Morita equivalence on morphisms.** Read through the isomorphisms
`TauCeti.FiniteProjectiveRight.matrixEquivalenceObjIso`, the image of a morphism `f : P ⟶ P'` under
the matrix Morita equivalence applies `f` to each row. -/
theorem matrixEquivalenceObjIso_inv_comp_map_comp_hom_apply [Nonempty ι]
    {P P' : FiniteProjectiveRight R} {N N' : FiniteProjectiveRight (Matrix ι ι R)}
    (e : (ι → P.obj) ≃+ N.obj) (he : ∀ (A : Matrix ι ι R) (v : ι → P.obj),
      e (fun j ↦ ∑ i, op (A i j) • v i) = op A • e v)
    (e' : (ι → P'.obj) ≃+ N'.obj) (he' : ∀ (A : Matrix ι ι R) (v : ι → P'.obj),
      e' (fun j ↦ ∑ i, op (A i j) • v i) = op A • e' v) (f : P ⟶ P') (y : N.obj) :
    ((matrixEquivalenceObjIso P N e he).inv ≫ (matrixEquivalence R ι).functor.map f ≫
        (matrixEquivalenceObjIso P' N' e' he').hom).hom.hom y =
      e' fun j ↦ f.hom.hom (e.symm y j) := by
  have h : ((matrixEquivalenceObjIso P N e he).inv ≫ (matrixEquivalence R ι).functor.map f ≫
        (matrixEquivalenceObjIso P' N' e' he').hom).hom =
      (moritaLinearEquiv R ι P.obj N.obj e he).toModuleIso.inv ≫ (moritaRestrictIso R ι P.obj).inv ≫
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv _).functor.map
          ((ModuleCat.matrixEquivalence Rᵐᵒᵖ (Classical.arbitrary ι)).functor.map f.hom) ≫
        (moritaRestrictIso R ι P'.obj).hom ≫
          (moritaLinearEquiv R ι P'.obj N'.obj e' he').toModuleIso.hom := by
    simp [matrixEquivalenceObjIso, matrixEquivalenceObjObjIso, matrixEquivalence, eqToHom_map]
    -- `simp` cancels the `eqToHom`s. The composites `≪≫` that remain cannot be split by
    -- `Iso.trans_inv`: their middle objects agree only up to `ModuleCat.of` of the carrier.
    rfl
  rw [h]
  -- Each map in the composite is now a concrete linear map: `e.symm`, `f` on each row (Mathlib's
  -- `LinearMap.mapMatrixModule`, with scalars restricted) and `e'`.
  rfl

end FiniteProjectiveRight

end TauCeti
