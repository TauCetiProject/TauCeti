/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint
public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.ModTwo

/-!
# The operator `v ⊗ v` of a class of short vectors modulo twice a lattice

A vector `v` of a rational space with a symmetric bilinear form `B` gives the endomorphism
`x ↦ B(v, x) v`, the symmetric square `v ⊗ v` read as a self-adjoint operator. It does not change
when `v` is replaced by `-v`. In an integral lattice `L`, two vectors of norm `n` with the same
residue modulo `2L` differ by sign as soon as `n` is less than twice every nonzero norm of `L`
(`TauCeti.IntegralLattice.quotSMulTop_two_mk_eq_iff`). So for such `n` the operator of a vector of
norm `n` depends only on the class of the vector in `L / 2L`.

This file defines the operator `TauCeti.IntegralLattice.normClassOperator` of a class of `L / 2L`
represented by a vector of norm `n`; it is zero on the other classes. The operator has rank at
most one, is self-adjoint and has square `n` times itself. Its trace is `n` when the class has a
representative of norm `n`, and zero otherwise; so for `n ≠ 0` the operator is zero exactly on
the classes without a representative of norm `n`. Below twice the minimum, the trace of the
product of an endomorphism `A` with the operator of the class of a vector `v` of norm `n` is
`B(v, A v)`.

For the Leech lattice and `n = 4` these are the operators `λ_r ⊗ λ_r` of Conway's construction
of the Griess algebra, indexed by the classes of the minimal vectors in `Λ / 2Λ`.

## Main declarations

* `TauCeti.IntegralLattice.normClassOperator`: the operator `x ↦ B(v, x) v` of the class of a
  vector `v` of norm `n` modulo `2L`.
* `TauCeti.IntegralLattice.normClassOperator_mk`: below twice the minimum, the operator of the
  class of `v` is `x ↦ B(v, x) v` for every vector `v` of norm `n`.
* `TauCeti.IntegralLattice.isSelfAdjoint_normClassOperator`,
  `TauCeti.IntegralLattice.normClassOperator_mul_self`: the operator is self-adjoint and its
  square is `n` times itself.
* `TauCeti.IntegralLattice.trace_normClassOperator`: the operator of a class with a
  representative of norm `n` has trace `n`.
* `TauCeti.IntegralLattice.normClassOperator_eq_zero_iff`: for `n ≠ 0` the operator of a class
  is zero exactly when the class has no representative of norm `n`.
* `TauCeti.IntegralLattice.trace_mul_normClassOperator_mk`: the trace of the product of an
  endomorphism `A` with the operator of the class of `v` is `B(v, A v)`.
* `TauCeti.IntegralLattice.normClassOperator_mul_mul_normClassOperator`: the product `P A P` of
  an endomorphism `A` with the operator `P` of a class on both sides is `tr(A P) P`.
* `TauCeti.IntegralLattice.trace_normClassOperator_mk_mul_normClassOperator_mk`: the trace of the
  product of the operators of the classes of `u` and `w` is `B(u, w) ^ 2`.

## References

* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

open Classical in
/-- The **operator `v ⊗ v` of a class modulo `2L`** represented by a vector `v` of norm `n`: the
endomorphism `x ↦ B(v, x) v` of the ambient rational space, for the form `B` of the lattice. The
vector `v` is a chosen representative of norm `n`; below twice the minimum of the lattice the
operator does not depend on the choice (`TauCeti.IntegralLattice.normClassOperator_mk`). The
operator of a class that has no representative of norm `n` is zero. So the operator has rank at
most one, and for `n ≠ 0` it is not zero exactly when the class has a representative of norm `n`
(`TauCeti.IntegralLattice.normClassOperator_eq_zero_iff`). -/
noncomputable def normClassOperator (n : ℚ) (c : QuotSMulTop (2 : ℤ) L) : Module.End ℚ V :=
  if h : c ∈ L.normClassesModTwo n then
    (L.form ((L.mem_normClassesModTwo.mp h).choose : V)).smulRight
      ((L.mem_normClassesModTwo.mp h).choose : V)
  else 0

variable {L} {n : ℚ} {c : QuotSMulTop (2 : ℤ) L}

/-- The operator of a class without a representative of norm `n` is zero. -/
theorem normClassOperator_of_notMem (h : c ∉ L.normClassesModTwo n) :
    L.normClassOperator n c = 0 :=
  dite_eq_right h

/-- The operator of a class represented by a vector of norm `n` is `x ↦ B(v, x) v` for some
representative `v` of norm `n` of the class. -/
theorem exists_normClassOperator_eq (h : c ∈ L.normClassesModTwo n) :
    ∃ v ∈ L.vectorsOfNorm n, Submodule.Quotient.mk v = c ∧
      L.normClassOperator n c = (L.form (v : V)).smulRight (v : V) :=
  have hv := (L.mem_normClassesModTwo.mp h).choose_spec
  ⟨_, hv.1, hv.2, dite_eq_left h⟩

/-- When `n` is less than twice every nonzero norm of the lattice, the operator of the class of a
vector `v` of norm `n` is `x ↦ B(v, x) v`: the vectors of norm `n` in the class are `v` and `-v`,
which give the same operator. -/
theorem normClassOperator_mk (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) {v : L}
    (hv : v ∈ L.vectorsOfNorm n) :
    L.normClassOperator n (Submodule.Quotient.mk v) = (L.form (v : V)).smulRight (v : V) := by
  obtain ⟨w, hw, hwv, hP⟩ := exists_normClassOperator_eq (L.mk_mem_normClassesModTwo hv)
  have hlt (z : L) (hz : z ≠ 0) : L.norm w + L.norm v < 4 * L.norm z := by
    rw [mem_vectorsOfNorm.mp hw, mem_vectorsOfNorm.mp hv]
    linarith [hmin z hz]
  rw [hP]
  obtain rfl | rfl := (L.quotSMulTop_two_mk_eq_iff hlt).mp hwv <;> ext x <;> simp

variable (L n c) in
/-- The operator of a class modulo `2L` is self-adjoint for the form of the lattice. -/
theorem isSelfAdjoint_normClassOperator : L.form.IsSelfAdjoint (L.normClassOperator n c) := by
  by_cases h : c ∈ L.normClassesModTwo n
  · obtain ⟨v, -, -, hP⟩ := exists_normClassOperator_eq h
    rw [hP]
    exact L.isSymm.isAdjointPair_smulRight (v : V) v
  · rw [normClassOperator_of_notMem h]
    exact LinearMap.isAdjointPair_zero

variable (L n c) in
/-- The square of the operator of a class represented by a vector of norm `n` is `n` times the
operator. -/
theorem normClassOperator_mul_self :
    L.normClassOperator n c * L.normClassOperator n c = n • L.normClassOperator n c := by
  by_cases h : c ∈ L.normClassesModTwo n
  · obtain ⟨v, hv, -, hP⟩ := exists_normClassOperator_eq h
    rw [hP]
    ext x
    simp [← mem_vectorsOfNorm.mp hv, norm_apply, smul_smul, mul_comm]
  · simp [normClassOperator_of_notMem h]

/-- The operator of a class represented by a vector of norm `n` has trace `n`. -/
theorem trace_normClassOperator (h : c ∈ L.normClassesModTwo n) :
    LinearMap.trace ℚ V (L.normClassOperator n c) = n := by
  have := L.finiteDimensional
  obtain ⟨v, hv, -, hP⟩ := exists_normClassOperator_eq h
  rw [hP, LinearMap.trace_smulRight, ← mem_vectorsOfNorm.mp hv, norm_apply]

/-- For `n ≠ 0` the operator of a class modulo `2L` is zero exactly when the class has no
representative of norm `n`. -/
theorem normClassOperator_eq_zero_iff (hn : n ≠ 0) :
    L.normClassOperator n c = 0 ↔ c ∉ L.normClassesModTwo n := by
  refine ⟨fun h hc ↦ hn ?_, normClassOperator_of_notMem⟩
  rw [← trace_normClassOperator hc, h, map_zero]

/-- When `n` is less than twice every nonzero norm of the lattice, the trace of the product of an
endomorphism `A` with the operator of the class of a vector `v` of norm `n` is `B(v, A v)`. -/
theorem trace_mul_normClassOperator_mk (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) {v : L}
    (hv : v ∈ L.vectorsOfNorm n) (A : Module.End ℚ V) :
    LinearMap.trace ℚ V (A * L.normClassOperator n (Submodule.Quotient.mk v)) =
      L.form (v : V) (A v) := by
  have := L.finiteDimensional
  have h : A * (L.form (v : V)).smulRight (v : V) = (L.form (v : V)).smulRight (A v) := by
    ext x
    simp
  rw [normClassOperator_mk hmin hv, h, LinearMap.trace_smulRight]

variable (L n c) in
/-- The product `P A P` of an endomorphism `A` with the operator `P` of a class modulo `2L` on
both sides is `tr(A P) P`: the operator `P` has rank at most one. -/
theorem normClassOperator_mul_mul_normClassOperator (A : Module.End ℚ V) :
    L.normClassOperator n c * A * L.normClassOperator n c =
      LinearMap.trace ℚ V (A * L.normClassOperator n c) • L.normClassOperator n c := by
  have := L.finiteDimensional
  by_cases h : c ∈ L.normClassesModTwo n
  · obtain ⟨v, -, -, hP⟩ := exists_normClassOperator_eq h
    have hA : A * (L.form (v : V)).smulRight (v : V) = (L.form (v : V)).smulRight (A v) := by
      ext x
      simp
    rw [hP, hA, LinearMap.trace_smulRight]
    ext x
    simp [smul_smul, mul_comm]
  · simp [normClassOperator_of_notMem h]

/-- When `n` is less than twice every nonzero norm of the lattice, the trace of the product of
the operators of the classes of two vectors `u` and `w` of norm `n` is `B(u, w) ^ 2`. -/
theorem trace_normClassOperator_mk_mul_normClassOperator_mk
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) {u w : L} (hu : u ∈ L.vectorsOfNorm n)
    (hw : w ∈ L.vectorsOfNorm n) :
    LinearMap.trace ℚ V (L.normClassOperator n (Submodule.Quotient.mk u) *
      L.normClassOperator n (Submodule.Quotient.mk w)) = L.form (u : V) w ^ 2 := by
  rw [trace_mul_normClassOperator_mk hmin hw, normClassOperator_mk hmin hu]
  simp [L.isSymm.eq (w : V) u, sq]

end TauCeti.IntegralLattice
