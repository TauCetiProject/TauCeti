/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton

/-!
# Finite generation of a module of linear maps

For a free module `M` with basis indexed by `ι`, the linear maps `M →ₗ[R] N` identify with
`ι → N`. If `ι` is infinite, this module surjects onto the sequences `ℕ → N`. For nonzero `N`
these cannot be finitely generated: lifting the shift to a finite free module would impose a
Cayley–Hamilton recurrence (`Matrix.exists_pow_card_add_sum_eq_sum`) on every sequence,
including one supported only at the degree of the recurrence.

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
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨i⟩ := b.index_nonempty
  refine ⟨?_, Module.Finite.of_pi (fun _ ↦ N) i⟩
  cases finite_or_infinite (Free.ChooseBasisIndex R M)
  · exact .of_basis b
  -- Restrict to countably many coordinates and lift the left shift through a finite free cover.
  let e := Infinite.natEmbedding (Free.ChooseBasisIndex R M)
  have : Module.Finite R (ℕ → N) := .of_surjective _
    (LinearMap.funLeft_surjective_of_injective R N e e.injective)
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R (ℕ → N)
  obtain ⟨f, hf⟩ := projective_lifting_property p (LinearMap.funLeft R N Nat.succ ∘ₗ p) hp
  have hpow (j : ℕ) (v : Fin n → R) : p ((f ^ j) v) 0 = p v j := by
    induction j generalizing v with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_apply_eq_comp, ih]
      exact congrFun (LinearMap.congr_fun hf v) j
  -- A sequence supported at `n` kills all lower terms of the recurrence, but not the leading one.
  have hCH := Matrix.exists_pow_card_add_sum_eq_sum (LinearMap.toMatrixAlgEquiv' f)
  rw [Fintype.card_fin] at hCH
  obtain ⟨_, _, hrec⟩ := hCH
  obtain ⟨y, hy⟩ := exists_ne (0 : N)
  obtain ⟨x, hx⟩ := hp (Pi.single n y)
  let ev : End R (Fin n → R) →ₗ[R] N := LinearMap.proj 0 ∘ₗ p ∘ₗ LinearMap.applyₗ x
  have hev (j : ℕ) : ev (f ^ j) = p x j := hpow j x
  have hz (j : Fin n) : ev (f ^ (j : ℕ)) = 0 := by
    rw [hev, hx, Pi.single_eq_of_ne j.isLt.ne]
  have h := congrArg (fun A ↦ ev (Matrix.toLinAlgEquiv' A)) hrec
  simp only [map_add, map_sum, map_smul, map_pow, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
    hz, smul_zero, Finset.sum_const_zero, add_zero] at h
  rw [hev, hx, Pi.single_eq_same] at h
  exact (hy h).elim

end Module
