/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Transposes which are homomorphisms of monoid objects

Let `L ⊣ R` be an adjunction between cartesian monoidal categories whose right adjoint is monoidal,
for instance `Over.map s ⊣ Over.pullback s`, and let `M` and `N` be monoid objects. Then `R N` is a
monoid object, and transposition is an isomorphism of monoids on points
(`CategoryTheory.Adjunction.homMulEquivOfMonObj`). Hence the transpose `M ⟶ R N` of a morphism
`φ : L M ⟶ N` is a homomorphism as soon as `x ↦ L x ≫ φ` is multiplicative on the points of `M`.
Here `L` need not preserve products, so `L M` need not be a monoid object.

## Main declarations

* `CategoryTheory.Adjunction.isMonHom_homEquiv_iff`: the transpose of `φ` is a homomorphism if and
  only if `x ↦ L x ≫ φ` preserves the unit and the multiplication of points. Its additive form is
  `CategoryTheory.Adjunction.isAddMonHom_homEquiv_iff`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj CategoryTheory.AddMonObj Obj

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] {L : C ⥤ D} {R : D ⥤ C} [R.Monoidal] (adj : L ⊣ R)

/-- **The transpose of a morphism which is multiplicative on points is a homomorphism**, and
conversely: for `φ : L M ⟶ N`, the transpose `M ⟶ R N` is a homomorphism of monoid objects if and
only if `x ↦ L x ≫ φ` preserves the unit and the multiplication of the points `x : T ⟶ M`. -/
@[to_additive
  /-- **The transpose of a morphism which is additive on points is a homomorphism**, and
  conversely: for `φ : L M ⟶ N`, the transpose `M ⟶ R N` is a homomorphism of additive monoid
  objects if and only if `x ↦ L x ≫ φ` preserves the zero and the addition of the points
  `x : T ⟶ M`. -/]
theorem isMonHom_homEquiv_iff {M : C} [MonObj M] {N : D} [MonObj N] (φ : L.obj M ⟶ N) :
    IsMonHom (adj.homEquiv M N φ) ↔ ∀ T : C, L.map (1 : T ⟶ M) ≫ φ = 1 ∧
      ∀ x y : T ⟶ M, L.map (x * y) ≫ φ = (L.map x ≫ φ) * (L.map y ≫ φ) := by
  simp only [isMonHom_iff_forall_one_comp_mul_comp, ← homEquiv_naturality_left, ← homEquiv_mul,
    ← homEquiv_one adj, (adj.homEquiv _ _).injective.eq_iff]

end CategoryTheory.Adjunction
