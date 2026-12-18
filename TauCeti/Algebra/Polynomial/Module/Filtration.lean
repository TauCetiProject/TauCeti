/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.Bounded
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# Bounded polynomial modules

The coefficient equivalence for `PolynomialModule` transports the bounded
Finsupp filtration to native polynomial modules over any commutative ring.
-/

public noncomputable section

namespace PolynomialModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Native polynomial-module elements whose coefficients vanish above `N`. -/
def boundedSubmodule (R : Type*) [CommRing R] (N : ℕ) (V : Type*)
    [AddCommGroup V] [Module R V] : Submodule R (PolynomialModule R V) :=
  (Finsupp.boundedSubmodule R N V).comap (PolynomialModule.coeffLinearEquiv R R).toLinearMap

/-- A bounded polynomial module is canonically its bounded coefficient sequence. -/
def boundedCoeffLinearEquiv (N : ℕ) :
    boundedSubmodule R N V ≃ₗ[R] Finsupp.boundedSubmodule R N V :=
  (PolynomialModule.coeffLinearEquiv R R).ofSubmodule' (Finsupp.boundedSubmodule R N V)

/-- Canonical coefficient evaluation on a bounded native polynomial module. -/
def boundedLinearEquiv (N : ℕ) :
    boundedSubmodule R N V ≃ₗ[R] (Fin (N + 1) → V) :=
  boundedCoeffLinearEquiv N ≪≫ₗ Finsupp.boundedLinearEquiv N

/-- Membership in the bounded stage means that every coefficient above `N` vanishes. -/
theorem mem_boundedSubmodule_iff (N : ℕ) (p : PolynomialModule R V) :
    p ∈ boundedSubmodule R N V ↔ ∀ n, N < n → p.coeff n = 0 := by
  exact Finsupp.mem_boundedSubmodule_iff (R := R) (V := V) N p.coeff

@[simp]
theorem boundedLinearEquiv_apply (N : ℕ) (p : boundedSubmodule R N V)
    (i : Fin (N + 1)) : boundedLinearEquiv N p i = p.val.coeff i := by
  -- Pass through the explicit coefficient-submodule equivalence before evaluating.
  change Finsupp.boundedLinearEquiv N (boundedCoeffLinearEquiv N p) i = _
  rw [Finsupp.boundedLinearEquiv_apply]
  rfl

@[simp]
theorem boundedLinearEquiv_symm_coeff_of_le (N n : ℕ) (h : n ≤ N)
    (a : Fin (N + 1) → V) :
    ((boundedLinearEquiv (R := R) (V := V) N).symm a).val.coeff n =
      a ⟨n, Nat.lt_succ_of_le h⟩ := by
  have hread := congrFun ((boundedLinearEquiv (R := R) (V := V) N).apply_symm_apply a)
    ⟨n, Nat.lt_succ_of_le h⟩
  simpa only [boundedLinearEquiv_apply] using hread

@[simp]
theorem boundedLinearEquiv_symm_coeff_of_lt (N n : ℕ) (h : N < n)
    (a : Fin (N + 1) → V) :
    ((boundedLinearEquiv (R := R) (V := V) N).symm a).val.coeff n = 0 := by
  exact (mem_boundedSubmodule_iff N _).1
    ((boundedLinearEquiv (R := R) (V := V) N).symm a).property n h

/-- The constant stage is canonically equivalent to its single coefficient. -/
def boundedConstantLinearEquiv : boundedSubmodule R 0 V ≃ₗ[R] V :=
  boundedLinearEquiv (R := R) (V := V) 0 ≪≫ₗ
    LinearEquiv.piUnique R (fun _ : Fin 1 ↦ V)

@[simp]
theorem boundedConstantLinearEquiv_apply (p : boundedSubmodule R 0 V) :
    boundedConstantLinearEquiv p = p.val.coeff 0 := by
  simp [boundedConstantLinearEquiv]

noncomputable instance boundedSubmoduleFinite (N : ℕ) [Module.Finite R V] :
    Module.Finite R (boundedSubmodule R N V) :=
  Module.Finite.of_surjective (boundedLinearEquiv N).symm.toLinearMap
    (boundedLinearEquiv N).symm.surjective

/-- The bounded stage has rank `finrank V * (N + 1)`. -/
theorem finrank_boundedSubmodule {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K V] (N : ℕ) :
    Module.finrank K (boundedSubmodule K N V) = Module.finrank K V * (N + 1) := by
  rw [LinearEquiv.finrank_eq (boundedLinearEquiv N), Module.finrank_pi_fintype]
  simp [Nat.mul_comm]

/-- The bounded stage is `⊥` when the coefficient module is subsingleton. -/
theorem boundedSubmodule_eq_bot_of_subsingleton [Subsingleton V] (N : ℕ) :
    boundedSubmodule R N V = ⊥ := by
  ext p
  constructor
  · intro _
    rw [Submodule.mem_bot]
    apply PolynomialModule.coeff_injective
    ext n
    exact Subsingleton.elim _ _
  · rintro rfl
    exact Submodule.zero_mem _

end PolynomialModule
