/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.LinearAlgebra.Eigenspace.EquivariantBlock.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.TrivSqZeroExt.Basic

/-!
# Examples of modules occurring in blocks

Three commutative algebras `A` act on themselves by multiplication, over a field `K`. In the first
two cases `H = K`, and the simple module `M` is the line `K`. In the last case `H = A`.

* For the dual numbers `A = K[ε]` and the character `ε ↦ 0`, the module `M` has multiplicity two in
  the block, but the joint eigenspace is the line of `ε`. So the multiplicity in a block can be
  larger than the multiplicity in the joint eigenspace.
* For `A = K × K`, the module `M` occurs in the blocks for the two projections. So occurrence in a
  block is a relation between modules and characters, not a function.
* For `A = K[X]` and the ideal `I` of `X - a`, the quotient `K[X] ⧸ I ^ n` has dimension `n`, and it
  is the block for the character `p ↦ p(a)`. For `n = 2` the operator `X - a` is nonzero on it. So
  the quotients by `I` and `I ^ 2` have the same character, but only the first one is an eigenspace.
-/

public section

open DualNumber Module

namespace TauCeti.Examples.EquivariantBlock

variable (K : Type*) [Field K]

/-! ### The dual numbers -/

/-- The dual numbers `K[ε]` act on themselves by multiplication. The block for the character `ε ↦ 0`
is the full space. -/
theorem maxGenCharSubmodule_lmul_dualNumber :
    (Algebra.lmul K K[ε]).maxGenCharSubmodule (TrivSqZeroExt.fstHom K K K) = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ (AlgHom.mem_maxGenCharSubmodule _).mpr fun a ↦ ⟨2, ?_⟩
  ext <;> simp [pow_two, sub_mul]

/-- The line `K` has multiplicity two in the block for the character `ε ↦ 0`. -/
theorem finrank_linearMap_maxGenCharSubmodule_lmul_dualNumber :
    finrank K (K →ₗ[K] (Algebra.lmul K K[ε]).maxGenCharSubmodule (TrivSqZeroExt.fstHom K K K)) =
      2 := by
  rw [(LinearMap.ringLmapEquivSelf K K _).finrank_eq, maxGenCharSubmodule_lmul_dualNumber,
    finrank_top, (TrivSqZeroExt.linearEquivProd K K K).finrank_eq, finrank_prod, finrank_self]

/-- The joint eigenspace of `K[ε]` for the character `ε ↦ 0` is only the line of `ε`. -/
theorem iInf_eigenspace_lmul_dualNumber :
    ⨅ a, (Algebra.lmul K K[ε] a).eigenspace (TrivSqZeroExt.fstHom K K K a) = K ∙ (ε : K[ε]) := by
  ext v
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨v.snd, ?_⟩, ?_⟩
  · have h1 := congrArg TrivSqZeroExt.snd (h ε)
    ext
    · simpa using h1.symm
    · simp
  · rintro ⟨c, rfl⟩ a
    ext <;> simp [mul_comm]

/-! ### The product of two copies of the field -/

/-- The algebra `K × K` acts on itself by multiplication. The line `K` occurs in the block for the
first projection. -/
theorem occursAt_fst : (Algebra.lmul K (K × K)).OccursAt (AlgHom.fst K K K) K := by
  refine AlgHom.occursAt_iff.mpr ⟨LinearMap.inl K K K, fun h ↦ ?_, ?_⟩
  · simpa using LinearMap.congr_fun h 1
  · rintro _ ⟨x, rfl⟩
    exact (AlgHom.mem_maxGenCharSubmodule _).mpr fun a ↦ ⟨1, by ext <;> simp⟩

/-- The line `K` also occurs in the block for the second projection. -/
theorem occursAt_snd : (Algebra.lmul K (K × K)).OccursAt (AlgHom.snd K K K) K := by
  refine AlgHom.occursAt_iff.mpr ⟨LinearMap.inr K K K, fun h ↦ ?_, ?_⟩
  · simpa using LinearMap.congr_fun h 1
  · rintro _ ⟨x, rfl⟩
    exact (AlgHom.mem_maxGenCharSubmodule _).mpr fun a ↦ ⟨1, by ext <;> simp⟩

/-- The two projections are different characters, so a simple module can occur in the blocks for two
different characters. -/
theorem fst_ne_snd : AlgHom.fst K K K ≠ AlgHom.snd K K K := fun h ↦ by
  simpa using AlgHom.congr_fun h (1, 0)

/-! ### Quotients of the polynomial ring by powers of a linear polynomial -/

section Polynomial

open Polynomial

variable {K}

/-- Let `K[X]` act on itself by multiplication, and let `I` be the ideal of `X - a`. The block of
`K[X] ⧸ I ^ n` for the character `p ↦ p(a)` is the full quotient. -/
theorem maxGenCharSubmodule_quotientSMulTop_lsmul_polynomial (a : K) (n : ℕ) :
    ((Algebra.lsmul (A := K[X]) K K[X] K[X]).quotientSMulTop
      (Ideal.span {X - C a} ^ n)).maxGenCharSubmodule (aeval (R := K) a) = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ (AlgHom.mem_maxGenCharSubmodule _).mpr fun p ↦ ⟨n, ?_⟩
  induction v using Submodule.Quotient.induction_on with | _ v
  set σ := (Algebra.lsmul (A := K[X]) K K[X] K[X]).quotientSMulTop (Ideal.span {X - C a} ^ n)
    with hσdef
  -- The operator of `p`, minus the eigenvalue, is the operator of `p - p(a)`.
  have hσ : σ p - aeval (R := K) a p • 1 = σ (p - C (p.eval a)) := by
    have h := σ.commutes (p.eval a)
    rw [algebraMap_eq] at h
    rw [map_sub, h, Algebra.algebraMap_eq_smul_one, coe_aeval_eq_eval]
  rw [hσ, ← map_pow, hσdef, AlgHom.quotientSMulTop_apply_mk, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton.mpr X_sub_C_dvd_sub_C_eval) n) Submodule.mem_top

/-- The quotient of `K[X]` by the `n`-th power of the ideal of `X - a` has dimension `n`. -/
theorem finrank_quotient_span_X_sub_C_pow_smul_top (a : K) (n : ℕ) :
    finrank K (K[X] ⧸ Ideal.span {X - C a} ^ n • (⊤ : Submodule K[X] K[X])) = n := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    finrank_quotient_span_eq_natDegree, natDegree_pow, natDegree_X_sub_C, mul_one]

/-- For `n = 2` the operator `X - a` is nonzero on the quotient. So the quotient is a generalized
eigenspace, but not an eigenspace. -/
theorem exists_X_sub_C_smul_ne_zero (a : K) :
    ∃ v : K[X] ⧸ Ideal.span {X - C a} ^ 2 • (⊤ : Submodule K[X] K[X]), (X - C a) • v ≠ 0 := by
  refine ⟨Submodule.Quotient.mk 1, fun h ↦ ?_⟩
  simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one,
    Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  simpa using natDegree_le_of_dvd h (X_sub_C_ne_zero a)

end Polynomial

end TauCeti.Examples.EquivariantBlock
