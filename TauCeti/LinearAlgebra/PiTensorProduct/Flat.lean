/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Finite tensor products of flat modules are flat

The tensor product `⨂[R] i, M i` of a finite family of flat `R`-modules is flat. For a family
indexed by `Fin n` this follows by induction on `n` from the flatness of binary tensor products,
splitting off the last factor with `PiTensorProduct.finSnocEquiv`; a general finite index type is
reindexed to `Fin n`. In particular every tensor power `⨂[R]^n M` of a flat module is flat, which
is what keeps the Hochschild chains `M ⊗[k] A^{⊗n}` exact in the coefficients when the algebra `A`
is flat over `k`.

## Main results

* `Module.Flat.piTensorProduct`: a finite tensor product of flat modules is flat.
-/

public section

open scoped TensorProduct

namespace Module.Flat

variable {R : Type*} [CommSemiring R]

/-- A tensor product of flat modules indexed by `Fin n` is flat. -/
private theorem piTensorProduct_fin :
    ∀ (n : ℕ) (M : Fin n → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
      [∀ i, Flat R (M i)], Flat R (⨂[R] i, M i)
  | 0, _, _, _, _ => of_linearEquiv (PiTensorProduct.isEmptyEquiv (Fin 0))
  | n + 1, M, _, _, _ =>
    have := piTensorProduct_fin n fun i ↦ M i.castSucc
    of_linearEquiv (PiTensorProduct.finSnocEquiv R M).symm

/-- The tensor product of a finite family of flat modules is flat. -/
instance piTensorProduct {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [∀ i, Flat R (M i)] : Flat R (⨂[R] i, M i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := piTensorProduct_fin (R := R) n fun j ↦ M (e.symm j)
  exact of_linearEquiv (PiTensorProduct.reindex R M e)

end Module.Flat

/-- The zeroth tensor power is flat since it is the scalar ring. -/
instance TensorPower.flat_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Module.Flat R (⨂[R] _ : Fin 0, M) :=
  Module.Flat.of_linearEquiv (PiTensorProduct.isEmptyEquiv (Fin 0))
