/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import TauCeti.Algebra.BrauerGroup.BaseChange
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.RingTheory.TensorProduct.AlgEquiv
import TauCeti.RingTheory.TensorProduct.FiniteExtension

/-!
# Brauer classes over an algebraic extension come from finite subextensions

Let `L / K` be an algebraic extension of fields. Every class in the Brauer group of `L` is the base
change of a class over an intermediate field that is finite over `K`. This reduces the vanishing of
the Brauer group of `L` to statements about finite extensions of `K`.

## Main result

* `BrauerGroup.exists_finiteDimensional_mem_range_baseChange`: for `L / K` algebraic, each
  class in `BrauerGroup L` is in the range of `BrauerGroup.baseChange E L` for some intermediate
  field `E` of `L / K` that is finite over `K`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Chapter 2, for central
  simple algebras and their base change.
-/

public section

open scoped TensorProduct

universe u

namespace BrauerGroup

open TauCeti TauCeti.BrauerGroup

/-- **Brauer classes over an algebraic extension come from finite subextensions.** If `L / K` is
algebraic, then every class in the Brauer group of `L` is the base change of a class over an
intermediate field `E` of `L / K` that is finite over `K`. -/
theorem exists_finiteDimensional_mem_range_baseChange (K : Type*) {L : Type u} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (x : BrauerGroup.{u, u} L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ x ∈ (baseChange E L).range := by
  induction x using BrauerGroup.inductionOn with
  | h A =>
    obtain ⟨E, B, hE, _, hB⟩ := TauCeti.Algebra.exists_finiteDimensional_subalgebra_baseChange K L A
    let e : L ⊗[E] B ≃ₐ[L] A := hB.algEquiv
    have : Algebra.IsCentral L (L ⊗[E] B) := .of_algEquiv' L e.symm
    have : IsSimpleRing (L ⊗[E] B) := .of_ringEquiv e.symm.toRingEquiv inferInstance
    have : Algebra.IsCentral E B := .of_baseChange (L := L)
    have : IsSimpleRing B := .of_baseChange (K := E) (L := L)
    exact ⟨E, hE, mk (CSA.of E B), (baseChange_mk ..).trans (mk_eq_mk_of_algEquiv e)⟩

end BrauerGroup
