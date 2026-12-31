/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Coprime scalars acting on modules

If `a` and `b` are coprime, a linear map from a module killed by `a` to a module killed by `b` is
zero (`IsCoprime.subsingleton_linearMap`). This is why the primary components of a torsion module
for different primes do not interact: an endomorphism of the module is a family of endomorphisms of
the components.

A submodule that contains two multiples of an element by coprime scalars contains the element
(`IsCoprime.mem_of_smul_mem`). Over a ring this says that an element of the quotient killed by two
coprime scalars is zero. For integer multiples in an additive group, not necessarily commutative,
see `IsCoprime.mem_of_zsmul_mem`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10.
* `IsCoprime.subsingleton_linearMap` is adapted from `linearMap_eq_zero_of_isCoprime` in the file
  `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` (C. Defant) of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

/-- If `a` and `b` are coprime, the only linear map from a module killed by `a` to a module killed
by `b` is zero. -/
theorem IsCoprime.subsingleton_linearMap {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {a b : R} (h : IsCoprime a b)
    (hM : Module.IsTorsionBy R M a) (hN : Module.IsTorsionBy R N b) :
    Subsingleton (M →ₗ[R] N) := by
  obtain ⟨u, v, huv⟩ := h
  refine subsingleton_of_forall_eq 0 fun φ ↦ LinearMap.ext fun x ↦ ?_
  calc φ x = (u * a + v * b) • φ x := by rw [huv, one_smul]
    _ = u • φ (a • x) + v • b • φ x := by rw [add_smul, mul_smul, mul_smul, map_smul]
    _ = 0 := by rw [hM, hN, map_zero, smul_zero, smul_zero, add_zero]

/-- A submodule that contains two multiples of an element by coprime scalars contains the
element. -/
protected theorem IsCoprime.mem_of_smul_mem {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {N : Submodule R M} {a b : R} (h : IsCoprime a b) {x : M} (ha : a • x ∈ N)
    (hb : b • x ∈ N) : x ∈ N := by
  obtain ⟨u, v, huv⟩ := h
  rw [← one_smul R x, ← huv, add_smul, mul_smul, mul_smul]
  exact add_mem (N.smul_mem u ha) (N.smul_mem v hb)
