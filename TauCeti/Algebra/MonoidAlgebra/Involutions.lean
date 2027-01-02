/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Involutions and the left regular module of a monoid algebra

Two distinct elements of order two in a monoid rule out uniseriality of the left regular
module of its monoid algebra over any nontrivial semiring. This applies in particular to
dihedral groups with two distinct reflections, even in characteristic two.
-/

public section

namespace MonoidAlgebra

/-- If a monoid has two distinct nonidentity involutions, the submodules of the left regular
module of its monoid algebra over a nontrivial semiring are not totally ordered. -/
theorem not_total_submodule_of_involutions {R G : Type*} [Semiring R] [Nontrivial R] [Monoid G]
    {s t : G} (hs : s * s = 1) (ht : t * t = 1) (hs1 : s ≠ 1) (ht1 : t ≠ 1) (hst : s ≠ t) :
    ¬ Std.Total (α := Submodule (MonoidAlgebra R G) (MonoidAlgebra R G)) (· ≤ ·) := by
  -- The submodules fixed by right multiplication by the two involutions are incomparable.
  let f := of R G
  let U (g : G) := (LinearMap.mulRight (MonoidAlgebra R G) (f g)).eqLocus LinearMap.id
  have mem (g : G) (a : MonoidAlgebra R G) : a ∈ U g ↔ a * f g = a := by
    simp only [U, LinearMap.mem_eqLocus, LinearMap.mulRight_apply, LinearMap.id_apply]
  have not_le {x y : G} (hx : x * x = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y) :
      ¬ U x ≤ U y := by
    intro h
    have hu : f x + 1 ∈ U x := by
      rw [mem, add_mul, ← map_mul, hx, map_one, one_mul, add_comm]
    have hv := (mem y _).mp (h hu)
    have hne : x * y ≠ 1 := fun h' ↦ hxy (left_inv_eq_right_inv hx h')
    -- Right multiplication by y changes the coefficient at the identity from one to zero.
    have he := congrArg (fun a : MonoidAlgebra R G ↦ a.coeff 1) hv
    simp [f, of_apply, add_mul, hne, hy1, hx1] at he
  intro h
  exact (total_of (· ≤ ·) (U s) (U t)).elim
    (not_le hs hs1 ht1 hst) (not_le ht ht1 hs1 hst.symm)

end MonoidAlgebra
