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

-- Not a simp lemma: simplification should preserve IsNullSubspace as a predicate.
/-- A submodule is null exactly when it is imaginary and all ordered pairwise products vanish. -/
theorem isNullSubspace_iff {W : Submodule R (Octonion R)} :
    IsNullSubspace W ↔ W ≤ imaginary R ∧ ∀ ⦃x y : Octonion R⦄, x ∈ W → y ∈ W → x * y = 0 := by
  constructor
  · intro hW
    exact ⟨hW.le_imaginary, hW.mul_eq_zero⟩
  · rintro ⟨hle, hmul⟩
    exact ⟨hle, hmul⟩

/-- The zero submodule is a null subspace of the split octonions. -/
@[simp]
theorem isNullSubspace_bot : IsNullSubspace (⊥ : Submodule R (Octonion R)) where
  le_imaginary := bot_le
  mul_eq_zero := by
    intro x y hx _
    rw [(Submodule.mem_bot R).mp hx, zero_mul]

/-- A submodule of a null subspace is null. -/
theorem IsNullSubspace.mono {W W' : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    (hle : W' ≤ W) : IsNullSubspace W' where
  le_imaginary := hle.trans hW.le_imaginary
  mul_eq_zero := by
    intro x y hx hy
    exact hW.mul_eq_zero (hle hx) (hle hy)

/-- Every element `x` of a null subspace has `norm x = 0`. -/
theorem IsNullSubspace.norm_eq_zero {W : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    {x : Octonion R} (hx : x ∈ W) : norm x = 0 := by
  have htrace : trace x = 0 := mem_imaginary.mp (hW.le_imaginary hx)
  exact (mul_self_eq_zero_iff_norm_eq_zero_of_trace_eq_zero htrace).mp (hW.mul_eq_zero hx hx)

end TauCeti.Octonion
