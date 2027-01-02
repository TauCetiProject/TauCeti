/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Linear

/-!
# Multiplying the differential of a complex by a scalar

For a homological complex `K` in an `R`-linear category and `f ∈ R`,
`HomologicalComplex.smulDifferential K f` is the complex with the terms of `K` and the differential
`f d`. For signs that may depend on the degree see `CochainComplex.scaleDifferential`.

## Main definitions

* `HomologicalComplex.smulDifferential K f`: the terms of `K` with the differential `f d`.
* `HomologicalComplex.smulDifferentialMap`: the functoriality in `K`.
-/

public section

open CategoryTheory

namespace HomologicalComplex

section Linear

variable {R V ι : Type*} [Semiring R] [Category* V] [Preadditive V] [Linear R V]
  {c : ComplexShape ι} (K : HomologicalComplex V c) (f : R)

/-- The complex with the terms of `K` and the differential `f d`. For signs that may depend on the
degree, see `CochainComplex.scaleDifferential`. The body is exposed so that the terms are,
definitionally, those of `K`. -/
@[expose] def smulDifferential : HomologicalComplex V c where
  X := K.X
  d i j := f • K.d i j
  shape i j h := by rw [K.shape i j h, smul_zero]
  d_comp_d' i j k _ _ := by simp

@[simp]
lemma smulDifferential_X (i : ι) : (K.smulDifferential f).X i = K.X i :=
  (rfl)

@[simp]
lemma smulDifferential_d (i j : ι) : (K.smulDifferential f).d i j = f • K.d i j :=
  (rfl)

variable {K} {L M : HomologicalComplex V c}

/-- A chain map commutes with the differentials multiplied by `f`. -/
def smulDifferentialMap (φ : K ⟶ L) : K.smulDifferential f ⟶ L.smulDifferential f where
  f i := φ.f i
  -- The differentials are `f • d` by definition. `rw` cannot unfold them in the composites, whose
  -- terms would then no longer match syntactically.
  comm' i j _ := (Linear.comp_smul _ _ _ _ _ _).trans
    ((congrArg (f • ·) (φ.comm i j)).trans (Linear.smul_comp _ _ _ _ _ _).symm)

@[simp]
lemma smulDifferentialMap_f (φ : K ⟶ L) (i : ι) : (smulDifferentialMap f φ).f i = φ.f i :=
  (rfl)

@[simp]
lemma smulDifferentialMap_id : smulDifferentialMap f (𝟙 K) = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
lemma smulDifferentialMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    smulDifferentialMap f φ ≫ smulDifferentialMap f ψ = smulDifferentialMap f (φ ≫ ψ) :=
  (rfl)

end Linear

section ModuleCat

universe v u

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  {K : HomologicalComplex (ModuleCat.{v} R) c} (f : R)

/-- For complexes of modules, `(f d) x = f • d x`. -/
lemma smulDifferential_d_apply {i j : ι} (x : K.X i) :
    (K.smulDifferential f).d i j x = f • K.d i j x :=
  (rfl)

end ModuleCat

end HomologicalComplex
