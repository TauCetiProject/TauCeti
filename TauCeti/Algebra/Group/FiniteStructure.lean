/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Ext
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi

/-!
# Finitely many group structures on a finite type

Multiplication determines a group structure, so a finite carrier admits only finitely many
group structures. The instance is independent of bounded families of isomorphism classes.
-/

public section

/-- There are finitely many group structures on a finite type: multiplication determines
all fields of the group structure. -/
noncomputable instance Group.instFinite (α : Type*) [Finite α] : Finite (Group α) := by
  classical
  let := Fintype.ofFinite α
  exact Finite.of_injective (fun g : Group α ↦ @Mul.mul α g.toMul)
    (fun _ _ h ↦ Group.ext h)

