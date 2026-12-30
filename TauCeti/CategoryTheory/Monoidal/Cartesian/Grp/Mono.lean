/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Monomorphisms of group objects

In a cartesian monoidal category, a homomorphism of group objects is a monomorphism if and only if
it has trivial kernel on points. This is the statement for groups that a homomorphism is injective
if and only if its kernel is trivial (`injective_iff_map_eq_one`), applied to the groups of
`X`-valued points for every test object `X`. No kernel object needs to exist.

## Main statements

* `CategoryTheory.IsMonHom.mono_iff_forall_eq_one`: `f` is a monomorphism if and only if every
  point `x` with `x ≫ f = 1` is trivial.
-/

public section

open CategoryTheory
open scoped MonObj AddMonObj

namespace CategoryTheory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G H : C}

/-- A homomorphism from a group object to a monoid object is a monomorphism if and only if the only
points it sends to `1` are the trivial ones. -/
@[to_additive /-- A homomorphism from an additive group object to an additive monoid object is a
monomorphism if and only if the only points it sends to `0` are the trivial ones. -/]
theorem IsMonHom.mono_iff_forall_eq_one [GrpObj G] [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    Mono f ↔ ∀ ⦃X : C⦄ (x : X ⟶ G), x ≫ f = 1 → x = 1 :=
  ⟨fun _ X ↦ (injective_iff_map_eq_one (IsMonHom.monoidHom f X)).1 fun _ _ ↦ (cancel_mono f).1,
    fun h ↦ ⟨fun {X} _ _ hxy ↦
      (injective_iff_map_eq_one (IsMonHom.monoidHom f X)).2 (h (X := X)) hxy⟩⟩

end CategoryTheory
