/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.CategoryTheory.Linear.Biproduct
public import TauCeti.CategoryTheory.Preadditive.Mat
public import TauCeti.CategoryTheory.Preadditive.SingleObj

/-!
# Linear structure on the matrix category

Mathlib equips the additive envelope `Mat_ C` of a preadditive category `C`, whose objects are
finite families of objects of `C` and whose morphisms are matrices of morphisms of `C`, with its
preadditive structure only. This file shows that an `R`-linear structure on `C` also passes to
`Mat_ C`, with scalars acting entrywise on matrices.

The embedding `Mat_.embedding C` is then `R`-linear, and so are the functors
`F.mapMat_ : Mat_ C ⥤ Mat_ D` and `F.mapMatOfUniverse : Mat_ C ⥤ Mat_ D` and, when `D` has finite
biproducts, the extensions `Mat_.lift F : Mat_ C ⥤ D` and `F.liftToBiproducts : Mat_ C ⥤ D` of an
`R`-linear functor `F : C ⥤ D`.

Together with the linear structure on `Karoubi C` (`TauCeti/CategoryTheory/Linear/Karoubi.lean`),
this makes the additive and idempotent envelope `Karoubi (Mat_ C)` of an `R`-linear category
`R`-linear.

For an algebra `A` over a commutative semiring `S`, the endomorphism algebra of an object `X` of
`Mat_ (SingleObj A)` is the matrix algebra `Matrix X.ι X.ι A`
(`CategoryTheory.Mat_.singleObjEndAlgEquiv`).

## Main results

* `CategoryTheory.Mat_.smul_apply`: scalars act entrywise on matrices, and matrix units are
  linear in their entry (`CategoryTheory.Mat_.single_smul`).
* The instance `CategoryTheory.Linear R (Mat_ C)`.
* The instance `Module.Finite R (M ⟶ N)` in `Mat_ C` when the Hom modules of `C` are finite.
* The instances `(Mat_.embedding C).Linear R`, `F.mapMat_.Linear R`,
  `F.mapMatOfUniverse.Linear R`, `(Mat_.lift F).Linear R` and `F.liftToBiproducts.Linear R` for an
  `R`-linear functor `F`.
* `CategoryTheory.Mat_.singleObjEndAlgEquiv : End X ≃ₐ[S] Matrix X.ι X.ι A` for an object `X` of
  `Mat_ (SingleObj A)`.
-/

public section

namespace CategoryTheory

open Limits

universe w v₁ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {R : Type w} [Semiring R] [Linear R C]

namespace Mat_

/-- The `R`-module of matrices of morphisms between two objects of `Mat_ C`, with scalars acting
entrywise. -/
instance instModuleHom (M N : Mat_ C) : Module R (M ⟶ N) :=
  inferInstanceAs <| Module R (∀ i j, M.X i ⟶ N.X j)

/-- Matrices of morphisms `M ⟶ N` in `Mat_ C` form a finitely generated `R`-module when their
entry Hom modules do: by definition they are finite families of morphisms of `C`. -/
instance (M N : Mat_ C) [∀ i j, Module.Finite R (M.X i ⟶ N.X j)] : Module.Finite R (M ⟶ N) :=
  inferInstanceAs <| Module.Finite R (∀ i j, M.X i ⟶ N.X j)

/-- Scalars act entrywise on matrices of morphisms. -/
@[simp]
theorem smul_apply {M N : Mat_ C} (r : R) (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (r • f) i j = r • f i j :=
  (rfl)

/-- Matrix units are `R`-linear in their entry. -/
@[simp]
theorem single_smul {M N : Mat_ C} [DecidableEq M.ι] [DecidableEq N.ι] (i : M.ι) (j : N.ι) (r : R)
    (f : M.X i ⟶ N.X j) : single i j (r • f) = r • single i j f :=
  (eq_single_iff.2 ⟨by simp, fun i' hi j' => by simp [single_apply_of_row_ne hi],
    fun i' j' hj => by simp [single_apply_of_col_ne _ hj]⟩).symm

/-- The matrix category of an `R`-linear category is `R`-linear. -/
instance : Linear R (Mat_ C) where
  smul_comp _ _ _ r f g := by
    ext
    simp [Finset.smul_sum]
  comp_smul _ _ _ f r g := by
    ext
    simp [Finset.smul_sum]

/-- The embedding of `C` into `Mat_ C` as one-by-one matrices is `R`-linear. -/
instance : (embedding C).Linear R where

variable {D : Type u₂} [Category.{v₁} D] [Preadditive D] [Linear R D]

/-- The functor induced on matrix categories by an `R`-linear functor is `R`-linear. -/
instance (F : C ⥤ D) [F.Additive] [F.Linear R] : F.mapMat_.Linear R where
  map_smul f r := by
    ext i j
    -- `F.mapMat_` applies `F.map` entrywise (`Functor.mapMat__map`), and scalars act entrywise
    -- (`Mat_.smul_apply`). Neither lemma rewrites here, since the types of `i` and `j` mention
    -- `F.mapMat_.obj`, so the goal is closed up to these two definitional unfoldings.
    exact (F.map_smul r (f i j) :)

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear R E]

/-- The extension `Mat_.lift F : Mat_ C ⥤ E` of an `R`-linear functor `F : C ⥤ E` is
`R`-linear. -/
instance lift_linear [HasFiniteBiproducts E] (F : C ⥤ E) [F.Additive] [F.Linear R] :
    (lift F).Linear R where
  map_smul f r := by
    simp only [lift_map, smul_apply, F.map_smul]
    exact biproduct.matrix_smul r _

end Mat_

end CategoryTheory

namespace CategoryTheory.Functor

open Limits

variable {C : Type*} [Category* C] [Preadditive C] {E : Type*} [Category* E] [Preadditive E]
  [HasFiniteBiproducts E] {R : Type*} [Semiring R] [CategoryTheory.Linear R C]
  [CategoryTheory.Linear R E]

/-- The extension `F.liftToBiproducts : Mat_ C ⥤ E` of an `R`-linear functor `F : C ⥤ E`, which
allows independent universes for `C` and `E`, is `R`-linear. -/
instance liftToBiproducts_linear (F : C ⥤ E) [F.Additive] [F.Linear R] :
    F.liftToBiproducts.Linear R where
  map_smul {X Y} f r := by
    apply (cancel_epi (F.liftToBiproductsObjIso X).inv).1
    apply (cancel_mono (F.liftToBiproductsObjIso Y).hom).1
    simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp, liftToBiproducts_map,
      Mat_.smul_apply, F.map_smul]
    exact biproduct.matrix_smul r _

variable {D : Type*} [Category* D] [Preadditive D] [CategoryTheory.Linear R D]

/-- The functor `F.mapMatOfUniverse : Mat_ C ⥤ Mat_ D` induced by an `R`-linear functor `F`, which
allows independent morphism universes for `C` and `D`, is `R`-linear. -/
instance mapMatOfUniverse_linear (F : C ⥤ D) [F.Additive] [F.Linear R] :
    F.mapMatOfUniverse.Linear R where
  map_smul f r := by
    ext i j
    -- `F.mapMatOfUniverse` applies `F.map` entrywise (`Functor.mapMatOfUniverse_map`), and scalars
    -- act entrywise (`Mat_.smul_apply`). Neither lemma rewrites here, since the types of `i` and
    -- `j` mention `F.mapMatOfUniverse.obj`, so the goal is closed up to these two definitional
    -- unfoldings.
    exact (F.map_smul r (f i j) :)

end CategoryTheory.Functor

namespace CategoryTheory.Mat_

variable {A : Type*} [Ring A] (S : Type*) [CommSemiring S] [Algebra S A]

/-- **The endomorphism algebra of an object `X` of `Mat_ (SingleObj A)` is the matrix algebra
`Matrix X.ι X.ι A`**, through `Mat_.singleObjHomEquiv`. -/
noncomputable def singleObjEndAlgEquiv (X : Mat_ (SingleObj A)) : End X ≃ₐ[S] Matrix X.ι X.ι A where
  __ := End.addEquiv.trans singleObjHomEquiv
  map_mul' _ _ := by simp
  -- Scalars act entrywise on `Mat_ (SingleObj A)`, and on its entries as on `A`.
  map_smul' _ _ := by ext; simp

/-- `Mat_.singleObjEndAlgEquiv` sends an endomorphism to the matrix of its underlying morphism. -/
@[simp]
theorem singleObjEndAlgEquiv_apply (X : Mat_ (SingleObj A)) (f : End X) :
    singleObjEndAlgEquiv S X f = singleObjHomEquiv f.asHom :=
  (rfl)

/-- The inverse of `Mat_.singleObjEndAlgEquiv` sends a matrix to the endomorphism with that
matrix. -/
@[simp]
theorem singleObjEndAlgEquiv_symm_apply (X : Mat_ (SingleObj A)) (x : Matrix X.ι X.ι A) :
    (singleObjEndAlgEquiv S X).symm x = End.of (singleObjHomEquiv.symm x) :=
  (rfl)

end CategoryTheory.Mat_
