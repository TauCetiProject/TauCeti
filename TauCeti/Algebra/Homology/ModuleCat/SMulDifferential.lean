/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Linear

/-!
# Multiplying the differential of a cochain complex by a ring element

For a `ℤ`-graded cochain complex `C` of modules over a commutative ring `R` and `f ∈ R`,
`CochainComplex.smulDifferential C f` is the complex with the terms of `C` and the differential
`f d`. For signs that may depend on the degree see `CochainComplex.scaleDifferential`.

## Main definitions

* `CochainComplex.smulDifferential C f`: the terms of `C` with the differential `f d`.
* `CochainComplex.smulDifferentialMap`: the functoriality in `C`.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R]

variable (C : CochainComplex (ModuleCat.{v} R) ℤ) (f : R)

/-- The cochain complex with the terms of `C` and the differential `f d`. For signs that may depend
on the degree, in any preadditive category, see `CochainComplex.scaleDifferential`. The body is
exposed so that the terms are, definitionally, those of `C`. -/
@[expose] noncomputable def smulDifferential : CochainComplex (ModuleCat.{v} R) ℤ where
  X := C.X
  d m n := f • C.d m n
  shape m n h := by rw [C.shape m n h, smul_zero]
  d_comp_d' k m n _ _ := by simp

@[simp]
lemma smulDifferential_X (n : ℤ) : (C.smulDifferential f).X n = C.X n :=
  (rfl)

variable {C} in
@[simp]
lemma smulDifferential_d_apply {m n : ℤ} (x : C.X m) :
    (C.smulDifferential f).d m n x = f • C.d m n x :=
  (rfl)

variable {C} {D E : CochainComplex (ModuleCat.{v} R) ℤ}

/-- A cochain map commutes with the differentials multiplied by `f`. -/
noncomputable def smulDifferentialMap (φ : C ⟶ D) :
    C.smulDifferential f ⟶ D.smulDifferential f where
  f n := φ.f n
  comm' m n _ := by
    ext x
    exact (congrArg (f • ·) (ConcreteCategory.congr_hom (φ.comm m n) x)).trans
      (map_smul (φ.f n).hom f _).symm

@[simp]
lemma smulDifferentialMap_f_apply (φ : C ⟶ D) {n : ℤ} (x : C.X n) :
    (smulDifferentialMap f φ).f n x = φ.f n x :=
  (rfl)

@[simp]
lemma smulDifferentialMap_id : smulDifferentialMap f (𝟙 C) = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
lemma smulDifferentialMap_comp (φ : C ⟶ D) (ψ : D ⟶ E) :
    smulDifferentialMap f φ ≫ smulDifferentialMap f ψ = smulDifferentialMap f (φ ≫ ψ) :=
  (rfl)

end CochainComplex
