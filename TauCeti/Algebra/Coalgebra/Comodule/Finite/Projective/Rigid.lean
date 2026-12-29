/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory

/-!
# Rigidity of finite projective comodules

Let `H` be a Hopf algebra over a commutative semiring `R`. The finitely generated `H`-comodules
whose underlying module is projective form a right rigid monoidal category. The right dual of `M` is
the linear dual with the coaction twisted by the antipode, and evaluation and coevaluation are the
linear ones. If `H` is commutative, the category is rigid. When `H` is the coordinate ring of an
affine group `G` over `R`, this gives duals for the representations of `G` on finite projective
modules, for example on lattices over `ℤ_ℓ`.

The full category of finitely generated comodules has no such duals in general: the module
underlying a comodule with a right dual is projective.

## Main declarations

* `TauCeti.FGComoduleCat.projectiveDual`: the dual of a finite projective comodule.
* `TauCeti.FGComoduleCat.instRightRigidCategoryProjective`: finite projective comodules over a
  Hopf algebra form a right rigid category.
* `TauCeti.FGComoduleCat.instRigidCategoryProjective`: over a commutative Hopf algebra, they form a
  rigid category.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Section 2.10 and Section 5.3.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.FGComoduleCat

universe u v

variable (R : Type u) [CommSemiring R]

section HopfAlgebra

variable (H : Type v) [Semiring H] [HopfAlgebra R H]

variable {R H} in
/-- The antipode-twisted linear dual of a finite projective comodule, as a finite projective
comodule. It is reducible, so that instance search finds the exact pairing of `M.obj` with
`dual R H M.obj`. -/
-- `abbrev`: instance search must see that the underlying comodule is `dual R H M.obj`.
noncomputable abbrev projectiveDual (M : (isProjective.{u, v, u} R H).FullSubcategory) :
    (isProjective.{u, v, u} R H).FullSubcategory :=
  ⟨dual R H M.obj, (isProjective_iff _).mpr (inferInstanceAs
    (Module.Projective R (Module.Dual R M.obj)))⟩

/-- The comodule underlying the dual of a finite projective comodule is the antipode-twisted linear
dual. -/
@[simp]
theorem projectiveDual_obj (M : (isProjective.{u, v, u} R H).FullSubcategory) :
    (projectiveDual M).obj = dual R H M.obj :=
  (rfl)

/-- The right dual of a finite projective comodule is its antipode-twisted linear dual. -/
noncomputable instance instHasRightDualProjective
    (M : (isProjective.{u, v, u} R H).FullSubcategory) : HasRightDual M :=
  ⟨projectiveDual M⟩

/-- Finite projective comodules over a Hopf algebra form a right rigid monoidal category. -/
noncomputable instance instRightRigidCategoryProjective :
    RightRigidCategory (isProjective.{u, v, u} R H).FullSubcategory where

variable {R H}

/-- The chosen right dual of a finite projective comodule is `projectiveDual`. -/
@[simp]
theorem rightDual_eq_projectiveDual (M : (isProjective.{u, v, u} R H).FullSubcategory) :
    Mᘁ = projectiveDual M :=
  (rfl)

/-- The evaluation of a finite projective comodule is `φ ⊗ m ↦ φ m`, as a morphism of finite
comodules. -/
theorem evaluation_projectiveDual_hom (M : (isProjective.{u, v, u} R H).FullSubcategory) :
    (ε_ M (projectiveDual M)).hom = dualEvaluation R H M.obj :=
  (ObjectProperty.exactPairingFullSubcategory_evaluation_hom M (projectiveDual M)).trans
    (evaluation_dual R H M.obj)

/-- The coevaluation of a finite projective comodule is `r ↦ r • coevaluationTensor R M`, as a
morphism of finite comodules. -/
theorem coevaluation_projectiveDual_hom (M : (isProjective.{u, v, u} R H).FullSubcategory) :
    (η_ M (projectiveDual M)).hom = dualCoevaluation R H M.obj :=
  (ObjectProperty.exactPairingFullSubcategory_coevaluation_hom M (projectiveDual M)).trans
    (coevaluation_dual R H M.obj)

end HopfAlgebra

/-- Finite projective comodules over a commutative Hopf algebra form a rigid monoidal category. The
chosen right duals are the antipode-twisted linear duals, and the chosen left duals are the same
objects. -/
noncomputable instance instRigidCategoryProjective (H : Type v) [CommSemiring H]
    [HopfAlgebra R H] : RigidCategory (isProjective.{u, v, u} R H).FullSubcategory :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Over a commutative Hopf algebra, the chosen left dual of a finite projective comodule is the
antipode-twisted linear dual, which is also its chosen right dual. -/
@[simp]
theorem leftDual_eq_projectiveDual {H : Type v} [CommSemiring H] [HopfAlgebra R H]
    (M : (isProjective.{u, v, u} R H).FullSubcategory) :
    (ᘁM : (isProjective.{u, v, u} R H).FullSubcategory) = projectiveDual M :=
  (rfl)

end TauCeti.FGComoduleCat
