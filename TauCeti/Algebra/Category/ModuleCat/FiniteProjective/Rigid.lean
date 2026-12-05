/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal

/-!
# Finite projective modules form a rigid category

Over a commutative ring `R`, every finite projective module `M` forms an exact pairing in
`ModuleCat R` with its algebraic dual `Module.Dual R M` (`ModuleCat.exactPairingDual`), and that
dual is again finite projective. Since the full subcategory of finite projective modules has the
tensor product, unit and morphisms of `ModuleCat R`, this pairing restricts to it: the right dual
of `M` is `TauCeti.FiniteProjectiveModules.dual R M`, with evaluation `f ⊗ m ↦ f m`. Through the
braiding it is also a left dual, so the symmetric monoidal category of finite projective modules
is rigid.

Being symmetric and rigid, the category of finite projective modules carries the canonical
pivotal and spherical structures (`TauCeti.symmetricPivotalCategory`,
`TauCeti.symmetricSphericalCategory`), and so categorical traces and dimensions. These are
computed in `TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Trace`.

## Main declarations

* `TauCeti.FiniteProjectiveModules.exactPairing`: the exact pairing of `M` with its algebraic
  dual, with evaluation and coevaluation those of `ModuleCat.exactPairingDual`
  (`TauCeti.FiniteProjectiveModules.evaluation_hom`,
  `TauCeti.FiniteProjectiveModules.coevaluation_hom`).
* `TauCeti.FiniteProjectiveModules.rigidCategory`: the category of finite projective modules is
  rigid, with right and left dual of `M` its algebraic dual.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteProjectiveModules

universe u

variable (R : Type u) [CommRing R]

/-- A finite projective module and its algebraic dual form an exact pairing in the category of
finite projective modules: the exact pairing `ModuleCat.exactPairingDual` of `ModuleCat R`,
restricted to the full subcategory. -/
noncomputable instance exactPairing (M : (finiteProjectiveModules R).FullSubcategory) :
    ExactPairing M (dual R M) :=
  letI : ExactPairing ((finiteProjectiveModules R).ι.obj M)
      ((finiteProjectiveModules R).ι.obj (dual R M)) :=
    ModuleCat.exactPairingDual M.obj
  -- The inclusion is a faithful strict monoidal functor (its `μ`, `δ`, `ε`, `η` are identities),
  -- so the zigzag equations hold because they hold in `ModuleCat R`. After removing these
  -- identities, both sides of each compatibility are the same (co)evaluation of `ModuleCat R`,
  -- read through `tensorObj_obj` and `dual_obj`.
  ExactPairing.ofFaithful (finiteProjectiveModules R).ι
    (ObjectProperty.homMk (ε_ M.obj (ModuleCat.of R (Module.Dual R M.obj))))
    (ObjectProperty.homMk (η_ M.obj (ModuleCat.of R (Module.Dual R M.obj))))
    (by simp only [ObjectProperty.ι_map, ObjectProperty.ι_δ,
      ObjectProperty.ι_ε, Category.id_comp, Category.comp_id]; rfl)
    (by simp only [ObjectProperty.ι_map, ObjectProperty.ι_η,
      ObjectProperty.ι_μ, Category.id_comp, Category.comp_id]; rfl)

/-- The right dual of a finite projective module is its algebraic dual. -/
noncomputable instance hasRightDual (M : (finiteProjectiveModules R).FullSubcategory) :
    HasRightDual M where
  rightDual := dual R M

/-- The category of finite projective modules over a commutative ring is rigid: the algebraic
dual is a right dual, and through the symmetry also a left dual. -/
noncomputable instance rigidCategory :
    RigidCategory (finiteProjectiveModules R).FullSubcategory where
  leftDual _ := BraidedCategory.hasLeftDualOfHasRightDual

variable {R}

/-- The chosen right dual of a finite projective module is its algebraic dual. -/
@[simp]
theorem rightDual_eq (M : (finiteProjectiveModules R).FullSubcategory) : Mᘁ = dual R M :=
  (rfl)

/-- The chosen left dual of a finite projective module is its algebraic dual. -/
@[simp]
theorem leftDual_eq (M : (finiteProjectiveModules R).FullSubcategory) :
    (ᘁM : (finiteProjectiveModules R).FullSubcategory) = dual R M :=
  (rfl)

/-- The evaluation of a finite projective module with its right dual is the evaluation
`f ⊗ m ↦ f m` of the algebraic dual in `ModuleCat R`. -/
@[simp]
theorem evaluation_hom (M : (finiteProjectiveModules R).FullSubcategory) :
    (ε_ M Mᘁ).hom = ε_ M.obj (ModuleCat.of R (Module.Dual R M.obj)) :=
  (rfl)

/-- The coevaluation of a finite projective module with its right dual is the coevaluation of the
algebraic dual in `ModuleCat R`. -/
@[simp]
theorem coevaluation_hom (M : (finiteProjectiveModules R).FullSubcategory) :
    (η_ M Mᘁ).hom = η_ M.obj (ModuleCat.of R (Module.Dual R M.obj)) :=
  (rfl)

end TauCeti.FiniteProjectiveModules
