/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Bases over a base-changed algebra

Let `S` be a commutative `R`-algebra, let `φ : A → B` exhibit the `S`-algebra `B` as the base change
`S ⊗[R] A` of an `R`-algebra `A`, which need not be commutative, and let `f : M → N` exhibit the
`B`-module `N` as the base change `S ⊗[R] M` of an `A`-module `M`, compatibly with `φ`. Then `f`
carries a basis of `M` over `A` to a basis of `N` over `B`. For `A = R` and `B = S` this is
Mathlib's `IsBaseChange.basis`.

## Main definitions

* `IsBaseChange.basisOfAlgHom`: the basis `f ∘ b` of `N` over `B`, for a basis `b` of `M` over `A`.
-/

public section

namespace IsBaseChange

variable {R S A B M N ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] [AddCommMonoid M]
  [Module A M] [Module R M] [IsScalarTower R A M] [AddCommMonoid N] [Module B N] [Module S N]
  [IsScalarTower S B N] [Module R N] [IsScalarTower R S N] {φ : A →ₐ[R] B} {f : M →ₗ[R] N}

private theorem bijective_linearCombination (hφ : IsBaseChange S φ.toLinearMap)
    (hf : IsBaseChange S f) (h : ∀ a m, f (a • m) = φ a • f m) (b : Module.Basis ι A M) :
    Function.Bijective (Finsupp.linearCombination B fun i ↦ f (b i)) := by
  -- Over `S`, both `ι →₀ B` and `N` are base changes of `ι →₀ A ≃ M`.
  refine ((hφ.finsuppPow ι).bijective_iff_of_comp_eq
    (g := f ∘ₗ (b.repr.symm.restrictScalars R).toLinearMap)
    ((Finsupp.linearCombination B fun i ↦ f (b i)).restrictScalars S) fun x ↦ ?_).2
    (hf.comp_equiv (b.repr.symm.restrictScalars R) f)
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum, h]

/-- **Base change of a basis over an algebra**: if `φ : A → B` exhibits `B` as `S ⊗[R] A` and
`f : M → N` exhibits `N` as `S ⊗[R] M`, compatibly with `φ`, then the images under `f` of a basis of
`M` over `A` form a basis of `N` over `B`. -/
noncomputable def basisOfAlgHom (hφ : IsBaseChange S φ.toLinearMap) (hf : IsBaseChange S f)
    (h : ∀ a m, f (a • m) = φ a • f m) (b : Module.Basis ι A M) : Module.Basis ι B N :=
  .ofRepr (LinearEquiv.ofBijective _ (bijective_linearCombination hφ hf h b)).symm

@[simp]
theorem basisOfAlgHom_apply (hφ : IsBaseChange S φ.toLinearMap) (hf : IsBaseChange S f)
    (h : ∀ a m, f (a • m) = φ a • f m) (b : Module.Basis ι A M) (i : ι) :
    hφ.basisOfAlgHom hf h b i = f (b i) := by
  simp [basisOfAlgHom]

end IsBaseChange
