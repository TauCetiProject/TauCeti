/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Base change of an ideal bound on quotient kernels

If a linear map sends the kernel of a surjection into the multiples of an ideal, the same
bound holds for the kernel after base change.

Adapted from `New.Period.baseChange_mem_nsmulRange_and_eq_zero_of_eq_zero` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of the community Riemann Hypothesis repository
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Submodule TensorProduct
open scoped TensorProduct

namespace LinearMap

variable {R A M N U : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup U] [Module R U]

/-- An estimate sending the kernel of a surjective quotient map into `I N` passes to base
change. Tensor-product right exactness allows the kernel vectors to be written using vectors
from the original kernel. -/
theorem baseChange_mem_ideal_smul_top_of_eq_zero (q : M →ₗ[R] N) (π : M →ₗ[R] U)
    (hπ : Function.Surjective π) (I : Ideal R)
    (hker : ∀ z, π z = 0 → q z ∈ I • (⊤ : Submodule R N))
    {x : A ⊗[R] M} (hx : π.baseChange A x = 0) :
    q.baseChange A x ∈ I • (⊤ : Submodule R (A ⊗[R] N)) := by
  have hxker : x ∈ Set.range ((ker π).subtype.lTensor A) :=
    (lTensor_exact A π.exact_subtype_ker_map hπ x).1 hx
  obtain ⟨y, rfl⟩ := hxker
  clear hx
  induction y using TensorProduct.inductionOn with
  | tmul a z =>
    rw [lTensor_tmul, baseChange_tmul]
    exact smul_top_le_comap_smul_top I (TensorProduct.mk R A N a) (hker z z.property)
  | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz

end LinearMap
