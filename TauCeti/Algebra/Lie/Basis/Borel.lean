/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Basis.Root
public import TauCeti.Algebra.Lie.Weights.Borel

/-!
# Borels from a Lie algebra basis

This file connects a `LieAlgebra.Basis` to the positive nilradical and Borel subalgebra determined
by its root-system base. The positive nilradical is generated as a Lie algebra by the raising
operators `eᵢ`, so the corresponding Borel is the Cartan subalgebra together with their Lie span.

The construction follows the simple-root presentation in Meinolf Geck, *On the construction of
semisimple Lie algebras and Chevalley groups*, and the positive-root generation argument of
Humphreys, *Introduction to Lie Algebras and Representation Theory*, §10.

The generation statement is the case of a `LieAlgebra.Basis` of
`RootPairing.Base.positiveNilradical_eq_lieSpan_of_mem_rootSpace`: nonzero vectors in the simple
root spaces generate the positive nilradical.

## Main results

* `LieAlgebra.Basis.positiveNilradical_eq_lieSpan_e` identifies the positive nilradical with the
  Lie span of the raising operators.
* `LieAlgebra.Basis.borelSubalgebra_eq_sup_lieSpan_e` gives the corresponding Borel.
-/

public section

open LieAlgebra LieModule Module

namespace LieAlgebra.Basis

universe u v

section Carrier

variable {K : Type u} {L : Type v} [CommRing K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} {ι : Type*} [Finite ι]

end Carrier

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L}

section

variable {ι : Type*} [Fintype ι]

/-- The positive nilradical associated to a Lie algebra basis is the Lie span of its raising
operators. -/
theorem positiveNilradical_eq_lieSpan_e (b : LieAlgebra.Basis ι H) :
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    TauCeti.positiveNilradical H b.base = LieSubalgebra.lieSpan K L (Set.range b.e) := by
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  have hrange : Set.range b.e = Set.range (b.e ∘ b.baseSupportEquiv.symm) := by
    rw [Set.range_comp, b.baseSupportEquiv.symm.surjective.range_eq, Set.image_univ]
  rw [hrange]
  refine b.base.positiveNilradical_eq_lieSpan_of_mem_rootSpace (fun i ↦ ?_)
    fun i ↦ (b.sl2 _).e_ne_zero
  obtain ⟨i, rfl⟩ := b.baseSupportEquiv.surjective i
  have hi : (((b.baseSupportEquiv i : H.root) : Weight K H L) : H → K) = b.baseSupp i :=
    congrArg (fun χ : Module.Dual K H ↦ (χ : H → K)) (b.coe_baseSupportEquiv_apply i)
  rw [hi]
  simpa using TauCeti.lieBasis_e_mem_rootSpace b i

/-- The Borel associated to a Lie algebra basis is its Cartan subalgebra together with the Lie
span of its raising operators. -/
theorem borelSubalgebra_eq_sup_lieSpan_e (b : LieAlgebra.Basis ι H) :
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    TauCeti.borelSubalgebra H b.base = H ⊔ LieSubalgebra.lieSpan K L (Set.range b.e) := by
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  rw [TauCeti.borelSubalgebra_eq_sup, b.positiveNilradical_eq_lieSpan_e]

end

end LieAlgebra.Basis
