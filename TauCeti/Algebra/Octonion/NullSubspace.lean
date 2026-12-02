/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Basic

/-!
# Null subspaces of the split octonions

`TauCeti.Octonion.IsNullSubspace` describes submodules of the trace-zero octonions whose
ordered pairwise products vanish. The quadratic identity `TauCeti.Octonion.mul_self` implies
that every element of such a submodule has norm zero
(`TauCeti.Octonion.IsNullSubspace.norm_eq_zero`).
-/

public section

namespace TauCeti.Octonion

variable {R : Type*} [CommRing R]

/-- A submodule `W` is null if it lies in the imaginary octonions and `x * y = 0` for every
ordered pair of elements of `W`. See [Gan–Savin, §2.4](https://arxiv.org/abs/2102.00372)
for the field case. -/
structure IsNullSubspace (W : Submodule R (Octonion R)) : Prop where
  /-- A null subspace lies in `imaginary R`. -/
  le_imaginary : W ≤ imaginary R
  /-- The product `x * y` vanishes for any two elements of a null subspace. -/
  mul_eq_zero : ∀ ⦃x y : Octonion R⦄, x ∈ W → y ∈ W → x * y = 0

/-- A submodule is null exactly when it is imaginary and all ordered pairwise products vanish. -/
@[simp]
theorem isNullSubspace_iff {W : Submodule R (Octonion R)} :
    IsNullSubspace W ↔ W ≤ imaginary R ∧ ∀ ⦃x y : Octonion R⦄, x ∈ W → y ∈ W → x * y = 0 := by
  constructor
  · intro hW
    exact ⟨hW.le_imaginary, hW.mul_eq_zero⟩
  · rintro ⟨hle, hmul⟩
    exact ⟨hle, hmul⟩

/-- If an octonion has zero trace and square, its norm vanishes. -/
theorem norm_eq_zero_of_trace_eq_zero_of_mul_self_eq_zero {x : Octonion R}
    (htrace : trace x = 0) (hmul : x * x = 0) : norm x = 0 := by
  have heq : (0 : Octonion R) = -(norm x • (1 : Octonion R)) := by
    simpa only [hmul, htrace, zero_smul, zero_sub] using mul_self x
  simpa only [zero_a, neg_a, smul_a, one_a, smul_eq_mul, mul_one, zero_eq_neg] using
    congrArg Octonion.a heq

/-- Every element `x` of a null subspace has `norm x = 0`. -/
theorem IsNullSubspace.norm_eq_zero {W : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    {x : Octonion R} (hx : x ∈ W) : norm x = 0 := by
  have htrace : trace x = 0 := mem_imaginary.mp (hW.le_imaginary hx)
  exact norm_eq_zero_of_trace_eq_zero_of_mul_self_eq_zero htrace (hW.mul_eq_zero hx hx)

end TauCeti.Octonion
