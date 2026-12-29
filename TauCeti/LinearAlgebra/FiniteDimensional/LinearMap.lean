/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.RingTheory.Finiteness.Pi

/-!
# Finite generation of a module of linear maps

For a free module `M` with basis indexed by `ι`, the linear maps `M →ₗ[R] N` identify with
`ι → N`. When `M` is nonzero, projection onto any coordinate gives `N` as a quotient. When
`N` is nonzero, finite generation of the product forces `ι` to be finite by
`Module.not_finite_pi_of_infinite`.

## Main results

* `Module.finite_linearMap_of_finrank_ne_zero_imp_finite`: a finite source and target finiteness
  conditional on nonzero source finrank make the space of linear maps finite-dimensional.
* `Module.finite_linearMap_iff`: for nonzero `M` and `N` over a commutative semiring with `M`
  free, `M →ₗ[R] N` is finitely generated if and only if `M` and `N` are.
-/

public section

namespace Module

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] in
/-- A finite source and target finiteness on nonzero source finrank make the space of linear
maps finite-dimensional. The target may be arbitrary when the source is zero. -/
theorem finite_linearMap_of_finrank_ne_zero_imp_finite [Module.Finite K M]
    (hN : Module.finrank K M ≠ 0 → Module.Finite K N) : Module.Finite K (M →ₗ[K] N) := by
  by_cases hM : Module.finrank K M = 0
  · have : Subsingleton M := Module.finrank_zero_iff.mp hM
    infer_instance
  · have := hN hM
    infer_instance

/-- **Linear maps from a nonzero free module to a nonzero module form a finitely generated
module exactly when both modules are finitely generated.** If either module is zero then so
is the Hom module, regardless of the other module. -/
theorem finite_linearMap_iff {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Free R M] [AddCommMonoid N] [Module R N] [Nontrivial M] [Nontrivial N] :
    Module.Finite R (M →ₗ[R] N) ↔ Module.Finite R M ∧ Module.Finite R N := by
  let b := Free.chooseBasis R M
  rw [← Module.Finite.equiv_iff (b.constr R (M' := N))]
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨i⟩ := b.index_nonempty
  refine ⟨?_, Module.Finite.of_pi (fun _ ↦ N) i⟩
  cases finite_or_infinite (Free.ChooseBasisIndex R M)
  · exact .of_basis b
  · exact (not_finite_pi_of_infinite h).elim

end Module
