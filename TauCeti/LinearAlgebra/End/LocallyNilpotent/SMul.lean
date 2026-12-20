/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Defs

/-!
# Vectors killed by a power of an element

For a monoid `A` acting distributively on an additive monoid `M` and `z ∈ A`, this file records
closure properties of the set of vectors killed by some power of `z`, the set on which `z` acts
locally nilpotently. It is closed under addition (`exists_pow_smul_add_eq_zero`), and under every
element commuting with `z` (`exists_pow_smul_smul_eq_zero_of_commute`), in particular under the
scalars of an algebra structure on `A` (`exists_pow_smul_algebraMap_smul_eq_zero`). These are the
elementwise versions, for the action of a single element, of the endomorphism statements in
`TauCeti/LinearAlgebra/End/LocallyNilpotent.lean`.

## Main results

* `TauCeti.exists_pow_smul_add_eq_zero`: closure under addition.
* `TauCeti.exists_pow_smul_smul_eq_zero_of_commute`: closure under elements commuting with `z`.
* `TauCeti.exists_pow_smul_algebraMap_smul_eq_zero`: closure under algebra scalars.
-/

public section

namespace TauCeti

variable {A M : Type*} [Monoid A] [AddMonoid M] [DistribMulAction A M]

/-- The vectors killed by a power of `z` are closed under addition. -/
theorem exists_pow_smul_add_eq_zero {z : A} {x y : M} (hx : ∃ n : ℕ, z ^ n • x = 0)
    (hy : ∃ n : ℕ, z ^ n • y = 0) : ∃ n : ℕ, z ^ n • (x + y) = 0 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hx' : z ^ (m + n) • x = 0 := by rw [add_comm, pow_add, mul_smul, hm, smul_zero]
  have hy' : z ^ (m + n) • y = 0 := by rw [pow_add, mul_smul, hn, smul_zero]
  exact ⟨m + n, by rw [smul_add, hx', hy', add_zero]⟩

/-- An element commuting with `z` maps a vector killed by a power of `z` to a vector killed by the
same power of `z`. -/
theorem exists_pow_smul_smul_eq_zero_of_commute {z w : A} (h : Commute z w) {x : M}
    (hx : ∃ n : ℕ, z ^ n • x = 0) : ∃ n : ℕ, z ^ n • w • x = 0 := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [← mul_smul, (h.pow_left n).eq, mul_smul, hn, smul_zero]⟩

/-- The vectors killed by a power of `z` are closed under the scalars `algebraMap R A c`. -/
theorem exists_pow_smul_algebraMap_smul_eq_zero {A M : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] {R : Type*} [CommSemiring R] [Algebra R A]
    {z : A} (c : R) {x : M} (hx : ∃ n : ℕ, z ^ n • x = 0) :
    ∃ n : ℕ, z ^ n • algebraMap R A c • x = 0 :=
  exists_pow_smul_smul_eq_zero_of_commute (Algebra.commutes c z).symm hx

end TauCeti
