/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cyclic vectors for additive endomorphisms

A vector is cyclic of rank `n` if its first `n` iterates under an additive endomorphism
form a basis. In a finite free module this is equivalent to the determinant of those
iterates, taken in any basis indexed by `Fin n`, being a unit.
-/

public noncomputable section

open Module

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable {D : AddMonoid.End M} {n : ℕ} {v : M}

variable (R) in
/-- A *cyclic vector* of rank `n` for an additive endomorphism `D` of an `R`-module `M`: a vector
`v` such that `v, D v, …, D^(n-1) v` form a basis of `M`. -/
def IsCyclicVector (D : AddMonoid.End M) (n : ℕ) (v : M) : Prop :=
  LinearIndependent R (fun i : Fin n ↦ (D ^ (i : ℕ)) v) ∧
    Submodule.span R (Set.range fun i : Fin n ↦ (D ^ (i : ℕ)) v) = ⊤

/-- Unfolds `IsCyclicVector`: the first `n` iterates are linearly independent and span `M`. -/
theorem isCyclicVector_iff : IsCyclicVector R D n v ↔
    LinearIndependent R (fun i : Fin n ↦ (D ^ (i : ℕ)) v) ∧
      Submodule.span R (Set.range fun i : Fin n ↦ (D ^ (i : ℕ)) v) = ⊤ :=
  Iff.rfl

/-- `IsCyclicVector` in terms of the function iterates `(⇑D)^[i]` rather than the powers `D ^ i` in
`AddMonoid.End M`. -/
theorem isCyclicVector_iff_iterate : IsCyclicVector R D n v ↔
    LinearIndependent R (fun i : Fin n ↦ (⇑D)^[i] v) ∧
      Submodule.span R (Set.range fun i : Fin n ↦ (⇑D)^[i] v) = ⊤ := by
  simp only [isCyclicVector_iff, FunLike.coe_pow_eq_iterate]

/-- A vector whose first `n` iterates form a basis is cyclic of rank `n`. -/
theorem IsCyclicVector.of_basis (b : Basis (Fin n) R M) (hb : ∀ i, b i = (D ^ (i : ℕ)) v) :
    IsCyclicVector R D n v := by
  have : ⇑b = fun i : Fin n ↦ (D ^ (i : ℕ)) v := funext hb
  exact ⟨this ▸ b.linearIndependent, this ▸ b.span_eq⟩

/-- A vector is cyclic of rank `n` if and only if the determinant of its first `n` iterates in a
basis indexed by `Fin n` is a unit. -/
theorem isCyclicVector_iff_isUnit_det (b : Basis (Fin n) R M) :
    IsCyclicVector R D n v ↔ IsUnit (b.det fun i ↦ (D ^ (i : ℕ)) v) :=
  b.is_basis_iff_det

/-- The basis `v, D v, …, D^(n-1) v` given by a cyclic vector `v`. -/
def IsCyclicVector.basis (h : IsCyclicVector R D n v) : Basis (Fin n) R M :=
  Basis.mk h.1 h.2.ge

@[simp]
theorem IsCyclicVector.coe_basis (h : IsCyclicVector R D n v) :
    ⇑h.basis = fun i : Fin n ↦ (D ^ (i : ℕ)) v :=
  Basis.coe_mk _ _

/-- The `i`-th cyclic basis vector is the `i`-th iterate of the endomorphism on `v`. -/
theorem IsCyclicVector.basis_apply (h : IsCyclicVector R D n v) (i : Fin n) :
    h.basis i = (D^[i.val]) v := by
  simpa only [FunLike.coe_pow_eq_iterate] using congrFun h.coe_basis i

/-- Summing the iterates of a cyclic vector with the cyclic coordinates of `x` recovers `x`. -/
theorem IsCyclicVector.sum_repr_iterate (h : IsCyclicVector R D n v) (x : M) :
    ∑ i : Fin n, h.basis.repr x i • (D^[i.val]) v = x := by
  simpa only [h.basis_apply] using h.basis.sum_repr x

/-- The basis given by a cyclic vector consists of the function iterates `(⇑D)^[i] v`. -/
theorem IsCyclicVector.coe_basis_eq_iterate (h : IsCyclicVector R D n v) :
    ⇑h.basis = fun i : Fin n ↦ (⇑D)^[i] v := by
  simp only [h.coe_basis, FunLike.coe_pow_eq_iterate]

section Field

variable {K : Type*} [Field K] [Module K M] [FiniteDimensional K M]

/-- In a finite-dimensional vector space, a vector whose first `finrank K M` iterates are linearly
independent is cyclic of rank `finrank K M`. -/
theorem IsCyclicVector.of_linearIndependent_iterate
    (h : LinearIndependent K fun i : Fin (finrank K M) ↦ (⇑D)^[i] v) :
    IsCyclicVector K D (finrank K M) v :=
  isCyclicVector_iff_iterate.mpr ⟨h, h.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)⟩

end Field

end TauCeti
