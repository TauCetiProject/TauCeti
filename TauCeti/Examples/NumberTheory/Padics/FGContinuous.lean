/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.FGContinuous
public import TauCeti.Topology.Algebra.Module.FGContinuous.Tensor
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Examples of FG-continuous functions over `ℤ_p`

The inclusion `ℤ_p → ℚ_p` is FG-continuous over `ℤ_p`, but it is not locally constant. So
FG-continuity allows more functions to `ℚ_p` than the discrete topology of `ℚ_p` does. The tactic
`fun_prop` proves that a polynomial expression in an FG-continuous function is FG-continuous.

The ring `ℤ_p` satisfies the hypotheses under which the FG-continuous functions to an algebra `A`
are the elements of `A ⊗[ℤ_p] C(S, ℤ_p)`, and under which the linear maps between modules of
FG-continuous functions are the elements of `Hom_Λ(M, N) ⊗[ℤ_p] C(S, ℤ_p)`. If `Λ` is finite over
`ℤ_p`, the FG-continuous representations of a locally compact group on a finitely generated
`Λ`-module are the `p`-adically continuous ones, and extension of scalars makes them FG-continuous
over every `Λ`-algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

example : FGContinuous ℤ_[p] fun x : ℤ_[p] ↦ (x : ℚ_[p]) :=
  fgContinuous_padicInt_iff_continuous.2 continuous_subtypeVal

example : ¬ IsLocallyConstant fun x : ℤ_[p] ↦ (x : ℚ_[p]) := fun h ↦
  PadicInt.not_isOpen_singleton_zero (p := p) <| by
    simpa [Set.ofPred_eq_eq_singleton] using h.isOpen_fiber 0

example {S A : Type*} [TopologicalSpace S] [Ring A] [Algebra ℤ_[p] A] {f : S → A}
    (hf : FGContinuous ℤ_[p] f) (n : ℕ) (a : ℕ → A) :
    FGContinuous ℤ_[p] fun s ↦ ∑ i ∈ Finset.range n, a i * f s ^ i := by
  fun_prop

noncomputable example (S A : Type*) [TopologicalSpace S] [Ring A] [Algebra ℤ_[p] A] :
    A ⊗[ℤ_[p]] C(S, ℤ_[p]) ≃ₐ[ℤ_[p]] fgContinuousSubalgebra ℤ_[p] S A :=
  tensorAlgEquivFGContinuous ℤ_[p] S A

noncomputable example (S Λ : Type*) [TopologicalSpace S] [Ring Λ] [Algebra ℤ_[p] Λ] :
    (Λ →ₗ[Λ] Λ) ⊗[ℤ_[p]] C(S, ℤ_[p]) ≃ₗ[ℤ_[p]]
      (fgContinuousSubmodule ℤ_[p] S Λ →ₗ[fgContinuousSubalgebra ℤ_[p] S Λ]
        fgContinuousSubmodule ℤ_[p] S Λ) :=
  tensorHomEquivFGContinuous ℤ_[p] S Λ Λ Λ

section Representation

variable {Λ W M : Type*} [CommRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [Group W]
  [TopologicalSpace W] [LocallyCompactSpace W] [AddCommGroup M] [Module ℤ_[p] M] [Module Λ M]
  [IsScalarTower ℤ_[p] Λ M] [Module.Finite Λ M] [TopologicalSpace M] [IsModuleTopology ℤ_[p] M]
  {ρ : Representation Λ W M}

example : ρ.IsFGContinuous ℤ_[p] ↔ ∀ m, Continuous fun g ↦ ρ g m :=
  have : Module.Finite ℤ_[p] M := .trans Λ M
  Representation.isFGContinuous_iff_forall_continuous

example (hρ : ∀ m, Continuous fun g ↦ ρ g m) (A : Type*) [Ring A] [Algebra Λ A] [Algebra ℤ_[p] A]
    [IsScalarTower ℤ_[p] Λ A] : (ρ.baseChange A).IsFGContinuous ℤ_[p] :=
  have : Module.Finite ℤ_[p] M := .trans Λ M
  have : ρ.IsFGContinuous ℤ_[p] := Representation.isFGContinuous_iff_forall_continuous.2 hρ
  inferInstance

end Representation

end TauCeti
