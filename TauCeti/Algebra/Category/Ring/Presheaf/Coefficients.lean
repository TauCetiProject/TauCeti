/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Coefficients of a presheaf of commutative rings

Let `P` be a presheaf of commutative rings on a category with a terminal object `T`. A ring
homomorphism `c` from a semiring `L` to the global sections `P(T)` makes `L` act on the sections
`P(U)` over every object `U`, through the composite `L → P(T) → P(U)`. No topology is involved, so
this applies to sheaves and to presheaves.

## Main definitions

* `CategoryTheory.Functor.coefficientHom`: the ring homomorphism `L →+* P(U)`.

## Main results

* `CategoryTheory.Functor.map_coefficientHom`: it is compatible with restriction.
* `CategoryTheory.Functor.app_coefficientHom`: an endomorphism of `P` that acts on the coefficients
  through a map `σ` on global sections does so over every object.
-/

public section

open CategoryTheory Limits Opposite

universe u w

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ CommRingCat.{u}}
  {L : Type w} [Semiring L] {T : C} (hT : IsTerminal T) (c : L →+* P.obj (op T))

variable (P) in
/-- The ring homomorphism from `L` to the sections of the presheaf `P` over `U` given by a ring
homomorphism `c` from `L` to the global sections of `P`. -/
def coefficientHom (U : Cᵒᵖ) : L →+* P.obj U :=
  (P.map (hT.from U.unop).op).hom.comp c

theorem coefficientHom_apply (U : Cᵒᵖ) (a : L) :
    P.coefficientHom hT c U a = P.map (hT.from U.unop).op (c a) :=
  (rfl)

/-- Over the terminal object, the coefficients are given by `c`. -/
@[simp]
theorem coefficientHom_self : P.coefficientHom hT c (op T) = c := by
  ext a
  rw [coefficientHom_apply, hT.hom_ext (hT.from _) (𝟙 T), op_id, P.map_id, CommRingCat.id_apply]

/-- The coefficients are compatible with restriction. -/
@[simp]
theorem map_coefficientHom {U V : Cᵒᵖ} (f : U ⟶ V) (a : L) :
    P.map f (P.coefficientHom hT c U a) = P.coefficientHom hT c V a := by
  rw [coefficientHom_apply, coefficientHom_apply, ← CommRingCat.comp_apply, ← P.map_comp,
    show (hT.from U.unop).op ≫ f = (hT.from V.unop).op from Quiver.Hom.unop_inj (hT.hom_ext _ _)]

variable {c} in
/-- If an endomorphism `φ` of `P` acts on the coefficients through `σ` on global sections, then it
does so on the sections over every object. -/
theorem app_coefficientHom {φ : P ⟶ P} {σ : L → L} (hc : ∀ a, φ.app (op T) (c a) = c (σ a))
    (U : Cᵒᵖ) (a : L) :
    φ.app U (P.coefficientHom hT c U a) = P.coefficientHom hT c U (σ a) := by
  rw [coefficientHom_apply, coefficientHom_apply, NatTrans.naturality_apply, hc]

end CategoryTheory.Functor
