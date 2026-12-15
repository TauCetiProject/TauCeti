/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Adjunctions between linear categories

For an adjunction `F ⊣ G` between `R`-linear categories whose right adjoint is `R`-linear, the
bijection `Adjunction.homEquiv` is `R`-linear: it sends `f` to `η ≫ G.map f`, and `G.map`
commutes with scalars. This is the `R`-linear counterpart of Mathlib's additive equivalence
`Adjunction.homAddEquiv`, needing only the right adjoint to be additive and `R`-linear. It
transports a dimension of a morphism space along the adjunction.
-/

public section

namespace CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂ t

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] [Preadditive C]
  [Preadditive D] (R : Type t) [Semiring R] [CategoryTheory.Linear R C]
  [CategoryTheory.Linear R D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Additive] [G.Linear R]

/-- **The adjunction bijection is `R`-linear** when the right adjoint is `R`-linear: the `R`-linear
equivalence `(F X ⟶ Y) ≃ₗ[R] (X ⟶ G Y)` underlying `Adjunction.homEquiv`. -/
noncomputable def homLinearEquiv (X : C) (Y : D) : (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) :=
  { adj.homEquiv X Y with
    map_add' f f' := by
      simp only [Equiv.toFun_as_coe, homEquiv_unit, Functor.map_add, Preadditive.comp_add]
    map_smul' r f := by
      simp only [Equiv.toFun_as_coe, homEquiv_unit, Functor.map_smul, Linear.comp_smul,
        RingHom.id_apply] }

@[simp]
theorem homLinearEquiv_apply {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    adj.homLinearEquiv R X Y f = adj.homEquiv X Y f :=
  (rfl)

@[simp]
theorem homLinearEquiv_symm_apply {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    (adj.homLinearEquiv R X Y).symm f = (adj.homEquiv X Y).symm f :=
  (rfl)

end CategoryTheory.Adjunction
