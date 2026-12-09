/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Functor
public import TauCeti.CategoryTheory.Linear.Mat

/-!
# The dagger on the matrix category

A dagger on a preadditive category `C` extends to its additive envelope `Mat_ C`, whose objects
are finite families of objects of `C` and whose morphisms are matrices of morphisms of `C`: the
dagger of a matrix `f : M ⟶ N` is its conjugate transpose, with entries
`(dagger f) j i = dagger (f i j)`. The dagger of a composite reverses the order of the factors
because the dagger of `C` commutes with finite sums. Additivity and conjugate-linearity of the
dagger of `C` pass to matrices entrywise, and the embedding `Mat_.embedding C` of `C` as
one-by-one matrices preserves daggers.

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
    (j : N.ι) (f : M.X i ⟶ N.X j) : dagger (single i j f) = single j i (dagger f) := by
  ext j' i'
  rw [dagger_apply]
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj
      simp
    · rw [single_apply_of_ne_right _ hj, single_apply_of_ne_left hj, dagger_zero]
  · rw [single_apply_of_ne_left hi, dagger_zero]
    by_cases hj : j' = j
    · subst hj
      rw [single_apply_of_ne_right _ hi]
    · rw [single_apply_of_ne_left hj]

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

end CategoryTheory.Mat_
