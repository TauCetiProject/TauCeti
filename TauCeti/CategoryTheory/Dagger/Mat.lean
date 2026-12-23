/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Linear.Mat

/-!
# The dagger on the matrix category

A dagger on a preadditive category `C` extends to its additive envelope `Mat_ C`, whose objects
are finite families of objects of `C` and whose morphisms are matrices of morphisms of `C`: the
dagger of a matrix `f : M ⟶ N` is its conjugate transpose, with entries
`(dagger f) j i = dagger (f i j)`. The dagger of a composite reverses the order of the factors
because the dagger of `C` commutes with finite sums. Additivity and conjugate-linearity of the
dagger of `C` pass to matrices entrywise, and the embedding `Mat_.embedding C` of `C` as
one-by-one matrices preserves daggers. Finite orthogonal sums concatenate the families as in
Mathlib’s `CategoryTheory.Mat_.hasFiniteBiproducts`, with adjoint block projections and inclusions.

This is the dagger structure underlying the C*-category of finite matrices over a C*-category,
whose endomorphism algebras are the finite linking algebras.

## Main declarations

* `CategoryTheory.Mat_.instDaggerCategory`: the conjugate-transpose dagger on `Mat_ C`.
* `CategoryTheory.Mat_.dagger_apply`: the entries of the dagger of a matrix.
* `CategoryTheory.Mat_.dagger_single`: the dagger of a matrix unit.
* The instances `DaggerPreadditive (Mat_ C)`, `DaggerLinear R (Mat_ C)` and
  `(Mat_.embedding C).PreservesDagger`.
-/

public section

open TauCeti

universe w v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] [DaggerPreadditive C]

/-- The conjugate-transpose dagger on the matrix category: the dagger of `f : M ⟶ N` has entries
`(dagger f) j i = dagger (f i j)`. -/
instance instDaggerCategory : DaggerCategory (Mat_ C) where
  dagger f := fun j i => dagger (f i j)
  dagger_id M := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [id_apply_of_ne _ _ _ h, id_apply_of_ne _ _ _ (Ne.symm h)]
  dagger_comp f g := by
    ext i k
    -- The right side is the composite of two conjugate transposes, whose entries unfold by `rfl`.
    simp only [comp_apply, dagger_sum, dagger_comp]
    rfl
  dagger_dagger f := by
    ext i j
    simp

/-- The entries of the dagger of a matrix are the daggers of the transposed entries. -/
@[simp] theorem dagger_apply {M N : Mat_ C} (f : M ⟶ N) (j : N.ι) (i : M.ι) :
    dagger f j i = dagger (f i j) := (rfl)

/-- The dagger of a matrix unit is the matrix unit of the dagger, in the transposed position. -/
@[simp] theorem dagger_single {M N : Mat_ C} [DecidableEq M.ι] [DecidableEq N.ι] (i : M.ι)
    (j : N.ι) (f : M.X i ⟶ N.X j) : dagger (single i j f) = single j i (dagger f) :=
  eq_single_iff.2 ⟨by simp, fun j' hj i' => by rw [dagger_apply, single_apply_of_col_ne _ hj,
    dagger_zero], fun j' i' hi => by rw [dagger_apply, single_apply_of_row_ne hi, dagger_zero]⟩

/-- The dagger of `Mat_ C` is additive. -/
instance : DaggerPreadditive (Mat_ C) where
  dagger_add f g := by
    ext
    simp

/-- The dagger of `Mat_ C` conjugates scalars when the dagger of `C` does. -/
instance {R : Type w} [Semiring R] [Star R] [Linear R C] [DaggerLinear R C] :
    DaggerLinear R (Mat_ C) where
  dagger_smul r f := by
    ext
    simp

/-- The embedding of `C` into `Mat_ C` as one-by-one matrices preserves daggers. -/
instance : (embedding C).PreservesDagger where
  map_dagger _ := (rfl)

open Limits

/-- Finite families of matrices have orthogonal sums, with block inclusions and projections
given by the corresponding rows and columns of the identity matrix. -/
instance : HasFiniteOrthogonalBiproducts (Mat_ C) where
  out n F := by
    classical
    let M : Mat_ C := ⟨Σ j, (F j).ι, fun p => (F p.1).X p.2⟩
    let b : Bicone F :=
      { pt := M
        π := fun j x y => (𝟙 M) x ⟨j, y⟩
        ι := fun j x y => (𝟙 M) ⟨j, x⟩ y
        ι_π := fun j k => by
          ext x y
          -- The block product is the corresponding entry of the square of the identity.
          refine (congrArg (fun f : M ⟶ M => f ⟨j, x⟩ ⟨k, y⟩)
            (Category.id_comp (𝟙 M))).trans ?_
          split_ifs with h
          · subst k
            rw [eqToHom_refl]
            by_cases e : x = y
            · subst y
              rw [id_apply_self, id_apply_self]
            · rw [id_apply_of_ne _ _ _ (by simp [M, e]), id_apply_of_ne _ _ _ e]
          · rw [id_apply_of_ne _ _ _ (by simp [M, h]), zero_apply] }
    refine ⟨⟨⟨b, isBilimitOfTotal b ?_⟩, (Bicone.isOrthogonal_iff _).2 fun j => ?_⟩⟩
    · ext x y
      have h := comp_apply (𝟙 M) (𝟙 M) x y
      rw [Category.id_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma] at h
      simp only [sum_apply, comp_apply]
      simpa only [b] using h.symm
    · ext x y
      rw [dagger_apply]
      simpa only [b, dagger_apply] using
        congrArg (fun f : M ⟶ M => f ⟨j, x⟩ y) (dagger_id M)

end CategoryTheory.Mat_
