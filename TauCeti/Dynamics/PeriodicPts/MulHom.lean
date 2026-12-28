/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Periodic points of multiplicative maps

The points of period `n` under a multiplicative map `f : M → M` are closed under multiplication
(`Function.isPeriodicPt_mul`), and so are all the periodic points of `f`
(`Function.mul_mem_periodicPts`): if `x` has period `m` and `y` has period `n`, then `x * y` has
period `m * n`. If `f` preserves `1`, then `1` is periodic (`Function.one_mem_periodicPts`). Every
point is periodic under the identity homomorphism (`Function.mem_periodicPts_monoidHom_id`).
-/

public section

namespace Function

variable {M F : Type*} [FunLike F M M] {f : F}

/-- If `x` and `y` have period `n` under a multiplicative map, then so does `x * y`. -/
@[to_additive /-- If `x` and `y` have period `n` under an additive map, then so does `x + y`. -/]
theorem isPeriodicPt_mul [Mul M] [MulHomClass F M M] {n : ℕ} {x y : M} (hx : IsPeriodicPt f n x)
    (hy : IsPeriodicPt f n y) : IsPeriodicPt f n (x * y) := by
  rw [IsPeriodicPt, IsFixedPt, iterate_map_mul, hx.eq, hy.eq]

/-- The product of two periodic points of a multiplicative map is periodic. -/
@[to_additive /-- The sum of two periodic points of an additive map is periodic. -/]
theorem mul_mem_periodicPts [Mul M] [MulHomClass F M M] {x y : M} (hx : x ∈ periodicPts f)
    (hy : y ∈ periodicPts f) : x * y ∈ periodicPts f := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  exact mk_mem_periodicPts (Nat.mul_pos hm hn) (isPeriodicPt_mul (hx.mul_const n) (hy.const_mul m))

/-- The unit is a periodic point of a map that preserves it. -/
@[to_additive /-- Zero is a periodic point of a map that preserves it. -/]
theorem one_mem_periodicPts [One M] [OneHomClass F M M] : (1 : M) ∈ periodicPts f :=
  mk_mem_periodicPts one_pos (map_one f)

/-- Every element of a monoid is a periodic point of the identity homomorphism. -/
@[to_additive
/-- Every element of an additive monoid is a periodic point of the identity homomorphism. -/]
theorem mem_periodicPts_monoidHom_id [MulOneClass M] (x : M) :
    x ∈ periodicPts (MonoidHom.id M) :=
  mk_mem_periodicPts one_pos (IsFixedPt.isPeriodicPt (MonoidHom.id_apply M x) 1)

end Function
