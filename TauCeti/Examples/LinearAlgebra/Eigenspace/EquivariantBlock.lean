/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.LinearAlgebra.Eigenspace.EquivariantBlock
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.TrivSqZeroExt.Basic

/-!
# Examples of modules occurring in blocks

Two commutative algebras `A` act on themselves by multiplication, over a field `K`. In both cases
`H = K`, and the simple module `M` is the line `K`.

* For the dual numbers `A = K[ε]` and the character `ε ↦ 0`, the module `M` has multiplicity two in
  the block, but the joint eigenspace is the line of `ε`. So the multiplicity in a block can be
  larger than the multiplicity in the joint eigenspace.
* For `A = K × K`, the module `M` occurs in the blocks for the two projections. So occurrence in a
  block is a relation between modules and characters, not a function.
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

end TauCeti.Examples.EquivariantBlock
