/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.Algebra.Module.Involution.WittGroup.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Prod

/-!
# Symmetric bilinear forms and the symmetric Witt group of a commutative ring

Let `R` be a commutative ring, with the identity involution. The nonsingular symmetric forms with
coefficients in `TauCeti.ModuleWithInvolution.trivial R R` are the finitely generated projective
modules with a perfect symmetric bilinear form `B : P × P → R`. This file translates between the two
descriptions. Isometries, orthogonal sums, negatives and Lagrangians correspond, so results on
bilinear forms apply to the symmetric Witt group of `R`.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.toBilinForm`: the perfect symmetric
  bilinear form of a nonsingular symmetric form.
* `LinearMap.BilinForm.toNonsingularSymmetricForm`: the nonsingular symmetric form of a perfect
  symmetric bilinear form.

## Main results

The following are in the namespace `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm`.

* `isIsometric_iff_equivalent_toBilinForm`: forms are isometric if and only if their bilinear forms
  are equivalent.
* `isMetabolic_iff_exists_isLagrangian_toBilinForm`: a form is metabolic if and only if its bilinear
  form has a Lagrangian.
* `IsMetabolic.of_orthogonalSum`: over a field, metabolic forms can be cancelled from orthogonal
  sums.
-/

public section

noncomputable section

universe u

namespace TauCeti.ModuleWithInvolution.NonsingularSymmetricForm

variable {R : Type u} [CommRing R] {X Y : (trivial R R).NonsingularSymmetricForm}

/-- The bilinear form `(x, y) ↦ b x y` of a nonsingular symmetric form `b` over a commutative ring
with the identity involution. -/
def toBilinForm (X : (trivial R R).NonsingularSymmetricForm) : LinearMap.BilinForm R X.carrier :=
  (formDualTrivialEquiv X.carrier).toLinearMap ∘ₗ X.form.toLinearMap

/-- The values of the bilinear form of a nonsingular symmetric form. -/
@[simp]
theorem toBilinForm_apply (x y : X.carrier) : X.toBilinForm x y = X.form x y :=
  formDualTrivialEquiv_apply _ _

/-- The bilinear form of a nonsingular symmetric form is symmetric. -/
theorem isSymm_toBilinForm (X : (trivial R R).NonsingularSymmetricForm) : X.toBilinForm.IsSymm :=
  ⟨fun x y ↦ by simpa using apply_eq_apply_swap_of_formTranspose_eq X.formTranspose_form x y⟩

/-- The bilinear form of a nonsingular symmetric form is perfect. -/
instance isPerfPair_toBilinForm : X.toBilinForm.IsPerfPair :=
  .of_bijective _ ((formDualTrivialEquiv X.carrier).bijective.comp X.form.bijective)

end TauCeti.ModuleWithInvolution.NonsingularSymmetricForm

namespace LinearMap.BilinForm

open TauCeti.ModuleWithInvolution NonsingularSymmetricForm

variable {R : Type u} [CommRing R] {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P]
  [Module.Projective R P] (B : LinearMap.BilinForm R P) [B.IsPerfPair] (hB : B.IsSymm)

/-- The nonsingular symmetric form of a perfect symmetric bilinear form on a finitely generated
projective module. -/
-- As for `orthogonalSum`, the body is exposed and implicitly reducible because the type of `form`
-- depends on `carrier`.
@[expose, implicit_reducible] def toNonsingularSymmetricForm :
    (trivial R R).NonsingularSymmetricForm where
  carrier := .of R P
  finite := inferInstanceAs (Module.Finite R P)
  projective := inferInstanceAs (Module.Projective R P)
  form := B.toPerfPair.trans (formDualTrivialEquiv P).symm
  formTranspose_form := by
    ext x y
    simpa using hB.eq y x

/-- The underlying module of the form of `B` is that of `B`. -/
-- Not a `simp` lemma: rewriting the carrier would block `toNonsingularSymmetricForm_form_apply`.
theorem toNonsingularSymmetricForm_carrier : (B.toNonsingularSymmetricForm hB).carrier = .of R P :=
  rfl

/-- The values of the form of `B` are those of `B`. -/
@[simp]
theorem toNonsingularSymmetricForm_form_apply (x y : P) :
    (B.toNonsingularSymmetricForm hB).form x y = B x y := by
  simp [toNonsingularSymmetricForm]

/-- The bilinear form of the form of `B` is `B`. -/
@[simp]
theorem toBilinForm_toNonsingularSymmetricForm :
    (B.toNonsingularSymmetricForm hB).toBilinForm = B :=
  LinearMap.ext₂ fun x y ↦ (toBilinForm_apply x y).trans
    (toNonsingularSymmetricForm_form_apply B hB x y)

end LinearMap.BilinForm

namespace TauCeti.ModuleWithInvolution.NonsingularSymmetricForm

variable {R : Type u} [CommRing R] {X Y : (trivial R R).NonsingularSymmetricForm}

/-- A nonsingular symmetric form is the form of its bilinear form. -/
@[simp]
theorem toNonsingularSymmetricForm_toBilinForm (X : (trivial R R).NonsingularSymmetricForm) :
    X.toBilinForm.toNonsingularSymmetricForm X.isSymm_toBilinForm = X :=
  NonsingularSymmetricForm.ext rfl <| heq_of_eq <| LinearEquiv.ext fun x ↦ FormDual.ext fun y ↦
    (LinearMap.BilinForm.toNonsingularSymmetricForm_form_apply _ _ x y).trans
      (X.toBilinForm_apply x y)

/-- The bilinear form of the zero form is zero. -/
@[simp]
theorem toBilinForm_zero : (0 : (trivial R R).NonsingularSymmetricForm).toBilinForm = 0 :=
  LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The bilinear form of a negative is the negative of the bilinear form. -/
@[simp]
theorem toBilinForm_neg (X : (trivial R R).NonsingularSymmetricForm) :
    (-X).toBilinForm = -X.toBilinForm :=
  LinearMap.ext₂ fun x y ↦ by
    rw [toBilinForm_apply, neg_form_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      toBilinForm_apply]

/-- The bilinear form of an orthogonal sum is the orthogonal sum of the bilinear forms. -/
@[simp]
theorem toBilinForm_orthogonalSum (X Y : (trivial R R).NonsingularSymmetricForm) :
    (X.orthogonalSum Y).toBilinForm = X.toBilinForm.prod Y.toBilinForm :=
  LinearMap.ext₂ fun x y ↦ by
    rw [toBilinForm_apply, orthogonalSum_form_apply, LinearMap.BilinForm.prod_apply,
      toBilinForm_apply, toBilinForm_apply]

/-- Nonsingular symmetric forms are isometric if and only if their bilinear forms are equivalent. -/
theorem isIsometric_iff_equivalent_toBilinForm :
    IsIsometric X Y ↔ X.toBilinForm.Equivalent Y.toBilinForm := by
  rw [isIsometric_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, fun x y ↦ by simpa using hg x y⟩⟩,
    fun ⟨g⟩ ↦ ⟨g.toLinearEquiv, fun x y ↦ by
      rw [← toBilinForm_apply, ← toBilinForm_apply]
      exact g.map_app y x⟩⟩

/-- The Lagrangians of a nonsingular symmetric form are those of its bilinear form. -/
theorem isLagrangian_form_iff {N : Submodule R X.carrier} :
    IsLagrangian X.form.toLinearMap N ↔ X.toBilinForm.IsLagrangian N := by
  have h (x y : X.carrier) : X.form x y = 0 ↔ X.toBilinForm y x = 0 := by
    rw [X.isSymm_toBilinForm.isRefl.eq_iff, toBilinForm_apply]
  rw [LinearMap.BilinForm.isLagrangian_iff]
  refine ⟨fun hN ↦ ⟨hN.isComplemented, ?_⟩, fun hN ↦ ⟨hN.1, fun x ↦ ?_⟩⟩
  · ext x
    rw [hN.mem_iff, LinearMap.BilinForm.mem_orthogonal_iff]
    exact forall₂_congr fun y _ ↦ (h x y).symm
  · rw [← hN.2, LinearMap.BilinForm.mem_orthogonal_iff, hN.2]
    exact forall₂_congr fun y _ ↦ (h x y).symm

/-- A nonsingular symmetric form is metabolic if and only if its bilinear form has a Lagrangian. -/
theorem isMetabolic_iff_exists_isLagrangian_toBilinForm :
    IsMetabolic X ↔ ∃ N, X.toBilinForm.IsLagrangian N :=
  isMetabolic_iff.trans (exists_congr fun _ ↦ isLagrangian_form_iff)

/-- **Cancellation of metabolic forms.** Over a field, a form is metabolic if it becomes metabolic
after adding a metabolic form. -/
theorem IsMetabolic.of_orthogonalSum {K : Type u} [Field K]
    {X A : (trivial K K).NonsingularSymmetricForm} (hA : IsMetabolic A)
    (h : IsMetabolic (X.orthogonalSum A)) : IsMetabolic X := by
  rw [isMetabolic_iff_exists_isLagrangian_toBilinForm] at hA h ⊢
  obtain ⟨N, hN⟩ := hA
  obtain ⟨L, hL⟩ := h
  rw [toBilinForm_orthogonalSum] at hL
  have hflip : A.toBilinForm.flip = A.toBilinForm :=
    LinearMap.BilinForm.isSymm_iff_flip.1 A.isSymm_toBilinForm
  exact ⟨_, hL.map_fst_inf_prod (by rwa [hflip])⟩

end TauCeti.ModuleWithInvolution.NonsingularSymmetricForm
