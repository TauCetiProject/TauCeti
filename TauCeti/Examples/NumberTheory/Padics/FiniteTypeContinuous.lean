/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.FiniteTypeContinuous
public import TauCeti.Topology.Algebra.Module.FiniteTypeContinuous.Tensor
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Examples of finite-type continuous functions over `ℤ_p`

The inclusion `ℤ_p → ℚ_p` is finite-type continuous over `ℤ_p`, but it is not locally constant. So
finite-type continuity allows more functions to `ℚ_p` than the discrete topology of `ℚ_p` does.
The ring `ℤ_p` satisfies the hypotheses under which the finite-type continuous functions to an
algebra `A` are the elements of `A ⊗[ℤ_p] C(S, ℤ_p)`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

example : FiniteTypeContinuous ℤ_[p] fun x : ℤ_[p] ↦ (x : ℚ_[p]) :=
  finiteTypeContinuous_padicInt_iff_continuous.2 continuous_subtypeVal

example : ¬ IsLocallyConstant fun x : ℤ_[p] ↦ (x : ℚ_[p]) := fun h ↦
  PadicInt.not_isOpen_singleton_zero (p := p) <| by
    simpa [Set.ofPred_eq_eq_singleton] using h.isOpen_fiber 0

noncomputable example (S A : Type*) [TopologicalSpace S] [Ring A] [Algebra ℤ_[p] A] :
    A ⊗[ℤ_[p]] C(S, ℤ_[p]) ≃ₐ[ℤ_[p]] finiteTypeContinuousSubalgebra ℤ_[p] S A :=
  tensorAlgEquivFiniteTypeContinuous ℤ_[p] S A

end TauCeti
