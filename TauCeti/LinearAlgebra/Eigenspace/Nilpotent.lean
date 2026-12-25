/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.Algebra.Hom

/-!
# Nilpotence of elements with infinitely many distinct weights

If an algebra endomorphism scales an element by `r`, it scales the `n`-th
power by `r ^ n`. Only finitely many of these scalars can be eigenvalues
of the underlying linear map. When the powers of `r` are distinct, some
power of the element must therefore vanish.

Applied to conjugation by a positive split element, this gives nilpotence
on each weight space with weight different from one.
-/

public section

open Module Set

/-- In an algebra finite and torsion-free over a domain, an element scaled by
an endomorphism is nilpotent if the scalar has distinct natural powers. -/
theorem AlgHom.isNilpotent_of_apply_eq_smul {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Module.Finite R A] [Module.IsTorsionFree R A]
    (f : A →ₐ[R] A) {x : A} {r : R} (hx : f x = r • x)
    (hr : Function.Injective fun n : ℕ ↦ r ^ n) : IsNilpotent x := by
  by_contra hn
  apply infinite_range_of_injective hr
  apply (Module.End.finite_hasEigenvalue f.toLinearMap).subset
  rintro _ ⟨n, rfl⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x ^ n)
  apply Module.End.hasEigenvector_iff.mpr
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hn ⟨n, h⟩⟩
  rw [AlgHom.toLinearMap_apply, map_pow, hx, smul_pow]
