/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Power maps of group objects

For a group object `G` of a cartesian monoidal category and an integer `n`, the element `𝟙 G ^ n`
of the group of `G`-valued points of `G` is the `n`-th power map `G ⟶ G`. This file collects formal
properties of power maps that factor through another object.

## Main statements

* `CategoryTheory.GrpObj.comp_eq_id_zpow_of_comp_eq_id_zpow`: if `b ≫ a` is the `n`-th power map
  and `a` is a monomorphism of groups, then `a ≫ b` is the `n`-th power map.
* `CategoryTheory.GrpObj.isPullback_id_zpow`: if `A` and `A'` are the fibres over the unit of the
  `m`-th and of the `n * m`-th power maps of `B`, then the map `A' ⟶ A` induced by the `n`-th power
  map is the base change of the `n`-th power map of `B` along `A ⟶ B`.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory
open scoped MonObj AddMonObj

namespace CategoryTheory.GrpObj

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

/-- If `b ≫ a` is the `n`-th power map for a monomorphism `a` of group objects, so is `a ≫ b`. -/
@[to_additive /-- If `b ≫ a` is multiplication by `n` for a monomorphism `a` of additive group
objects, so is `a ≫ b`. -/]
theorem comp_eq_id_zpow_of_comp_eq_id_zpow {A B : C} [GrpObj A] [GrpObj B] {a : A ⟶ B} {b : B ⟶ A}
    [IsMonHom a] [Mono a] {n : ℤ} (h : b ≫ a = 𝟙 B ^ n) : a ≫ b = 𝟙 A ^ n := by
  simp [← cancel_mono a, h, GrpObj.comp_zpow, GrpObj.zpow_comp]

/-- Inserting the `n`-th power map before a homomorphism `b` raises a composite `a ≫ b` to the
`n`-th power. -/
@[to_additive /-- Inserting multiplication by `n` before a homomorphism `b` multiplies a composite
`a ≫ b` by `n`. -/]
theorem comp_id_zpow_comp {X B Y : C} [GrpObj B] [GrpObj Y] (a : X ⟶ B) (n : ℤ) (b : B ⟶ Y)
    [IsMonHom b] : a ≫ (𝟙 B ^ n) ≫ b = (a ≫ b) ^ n := by
  simp [GrpObj.comp_zpow, GrpObj.zpow_comp]

/-- Let `j : A ⟶ B` and `i : A' ⟶ B` be the fibres over the unit of the `m`-th and of the
`n * m`-th power maps of a group object `B`, and let `α : A' ⟶ A` be induced by the `n`-th power
map. Then `α` is the base change of the `n`-th power map of `B` along `j`. -/
@[to_additive /-- Let `j : A ⟶ B` and `i : A' ⟶ B` be the fibres over zero of multiplication by `m`
and by `n * m` on an additive group object `B`, and let `α : A' ⟶ A` be induced by multiplication
by `n`. Then `α` is the base change of multiplication by `n` on `B` along `j`. -/]
theorem isPullback_id_zpow {A A' B : C} [GrpObj B] {j : A ⟶ B} {i : A' ⟶ B} {α : A' ⟶ A} {m n : ℤ}
    (hα : α ≫ j = i ^ n) (hA : IsPullback j (toUnit A) (𝟙 B ^ m) η[B])
    (hA' : IsPullback i (toUnit A') (𝟙 B ^ (n * m)) η[B]) : IsPullback i α (𝟙 B ^ n) j :=
  .of_bot (by simpa [GrpObj.comp_zpow, zpow_mul] using hA') (by simp [hα, GrpObj.comp_zpow]) hA

end CategoryTheory.GrpObj
