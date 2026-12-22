/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Finite tensor products of projective modules are projective

The tensor product `⨂[R] i, M i` of a finite family of projective `R`-modules is projective. For a
family indexed by `Fin n` this follows by induction on `n` from the projectivity of binary tensor
products (`Module.Projective.tensorProduct`), splitting off the last factor with
`PiTensorProduct.finSnocEquiv`; a general finite index type is reindexed to `Fin n`. In particular
every tensor power `⨂[R]^n M` of a projective module is projective, which is what lets Hochschild
cochains, the linear maps out of `A^{⊗n}`, lift along surjections of coefficients when the algebra
`A` is projective over `k`.

## Main results

* `Module.Projective.piTensorProduct`: a finite tensor product of projective modules is projective.
-/

public section

open scoped TensorProduct

namespace Module.Projective

variable {R : Type*} [CommSemiring R]

/-- A tensor product of projective modules indexed by `Fin n` is projective. -/
private theorem piTensorProduct_fin :
    ∀ (n : ℕ) (M : Fin n → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
      [∀ i, Projective R (M i)], Projective R (⨂[R] i, M i)
  | 0, _, _, _, _ => of_equiv' (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1, M, _, _, _ =>
    have := piTensorProduct_fin n fun i ↦ M i.castSucc
    of_equiv' (PiTensorProduct.finSnocEquiv R M)

/-- The tensor product of a finite family of projective modules is projective. -/
instance piTensorProduct {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [∀ i, Projective R (M i)] : Projective R (⨂[R] i, M i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := piTensorProduct_fin (R := R) n fun j ↦ M (e.symm j)
  exact of_equiv' (PiTensorProduct.reindex R M e).symm

end Module.Projective
