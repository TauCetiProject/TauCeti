/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded

/-!
# Primitive vectors of type-1 modules

Let `U_k = k ⊗_A U_A` be the specialized integral form of a quantized enveloping algebra. In a
graded `U_k`-module, a vector of weight `μ` is *primitive* if every divided power `Eᵢ^(r)`, `r > 0`,
kills it. At a root of unity this is stronger than being killed by every `Eᵢ`. This file defines
the space of primitive vectors of weight `μ` and shows that `U_k`-linear maps between type-1 modules
preserve it. A vector of a type-1 module killed by every `Eᵢ^(r)`, `r > 0`, is a sum of primitive
vectors.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.primitiveVectors`: the primitive vectors of weight `μ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.map_mem_primitiveVectors`: a
  `U_k`-linear map between type-1 modules maps primitive vectors to primitive vectors.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.mem_of_forall_dividedE_smul_eq_zero`: a
  subspace that contains the primitive vectors contains every vector killed by all `Eᵢ^(r)` with
  `r > 0`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  [DecidableEq X] {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X}

variable (D G) in
/-- The primitive vectors of weight `μ` of a graded `U_k`-module: the vectors of degree `μ` killed
by every `Eᵢ^(r)`, `r > 0`. -/
def primitiveVectors (μ : X) : Submodule k M where
  carrier := {m | m ∈ G.piece μ ∧ ∀ i r, specializedDividedE D k i (r + 1) • m = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => smul_zero _⟩
  add_mem' hm hm' := ⟨add_mem hm.1 hm'.1, fun i r => by rw [smul_add, hm.2, hm'.2, add_zero]⟩
  smul_mem' a m hm := ⟨Submodule.smul_mem _ a hm.1, fun i r => by
    rw [smul_algebra_smul_comm, hm.2, smul_zero]⟩

/-- Membership in the primitive vectors of weight `μ`. -/
@[simp]
theorem mem_primitiveVectors {μ : X} {m : M} : m ∈ primitiveVectors D G μ ↔
    m ∈ G.piece μ ∧ ∀ i r, specializedDividedE D k i (r + 1) • m = 0 :=
  Iff.rfl

/-- A subspace of a type-1 module that contains every primitive vector contains every vector `x`
killed by every `Eᵢ^(r)`, `r > 0`. The vector `x` need not be a weight vector. -/
theorem SatisfiesWeightLaws.mem_of_forall_dividedE_smul_eq_zero
    (h : SatisfiesWeightLaws D M G.piece) {S : Submodule k M}
    (hS : ∀ μ, primitiveVectors D G μ ≤ S) {x : M}
    (hx : ∀ i r, specializedDividedE D k i (r + 1) • x = 0) : x ∈ S := by
  classical
  rw [← DirectSum.sum_support_decompose G.piece x]
  refine Submodule.sum_mem _ fun ν _ => hS ν (mem_primitiveVectors.2
    ⟨SetLike.coe_mem _, fun i r => ?_⟩)
  have hE : LinearMap.IsHomogeneous (Algebra.lsmul k k M (specializedDividedE D k i (r + 1)))
      G.piece G.piece ((r + 1) • D.root i) :=
    LinearMap.isHomogeneous_def.2 fun _ _ hy => h.dividedE_smul_mem hy i (r + 1)
  simpa [hx] using hE.map_decompose ν x

/-- A `U_k`-linear map between type-1 modules maps primitive vectors of weight `μ` to primitive
vectors of weight `μ`. -/
theorem SatisfiesWeightLaws.map_mem_primitiveVectors {N : Type*} [AddCommGroup N] [Module k N]
    [Module (IntegralFormBaseChange D k) N] [IsScalarTower k (IntegralFormBaseChange D k) N]
    {H : InternalGrading k N X} (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece) (g : M →ₗ[IntegralFormBaseChange D k] N) {μ : X} {m : M}
    (hm : m ∈ primitiveVectors D G μ) : g m ∈ primitiveVectors D H μ :=
  mem_primitiveVectors.mpr ⟨hG.map_mem_piece hH g (mem_primitiveVectors.mp hm).1, fun i r => by
    rw [← map_smul, (mem_primitiveVectors.mp hm).2, map_zero]⟩

end TauCeti.QuantizedEnvelopingAlgebra
