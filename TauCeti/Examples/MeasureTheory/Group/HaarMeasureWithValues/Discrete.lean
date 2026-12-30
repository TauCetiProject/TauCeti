/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Discrete

/-!
# Counting convolution on small discrete groups

The cyclic group of order three gives an integral group ring. Two transpositions
in the symmetric group distinguish convolution from its opposite.
-/

open TopologicalSpace LocallyConstant

namespace TauCeti.HeckeAlgebra

/-- Counting convolution on the cyclic group of order three gives its group ring. -/
noncomputable example (μ : HaarMeasureWithValues ℤ (Multiplicative (ZMod 3)))
    (hμ : μ ⟨⟨{1}, isCompact_singleton⟩, isOpen_discrete _⟩ = 1) :
    HeckeAlgebra μ ≃ₐ[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 3)) :=
  monoidAlgebraEquiv μ hμ

variable [TopologicalSpace (Equiv.Perm (Fin 3))] [DiscreteTopology (Equiv.Perm (Fin 3))]

/-- The product of the two point masses takes value one at `st` and zero at `ts`. -/
example (μ : HaarMeasureWithValues ℤ (Equiv.Perm (Fin 3)))
    (hμ : μ ⟨⟨{1}, isCompact_singleton⟩, isOpen_discrete _⟩ = 1) :
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let δ : Equiv.Perm (Fin 3) → HeckeAlgebra μ := fun g ↦ ofCompactlySupported
      ⟨compactOpenIndicator ⟨⟨{g}, isCompact_singleton⟩, isOpen_discrete _⟩ 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩
    (δ s * δ t).toCompactlySupported.val (s * t) = 1 ∧
      (δ s * δ t).toCompactlySupported.val (t * s) = 0 := by
  intro s t δ
  have hst : s * t ≠ t * s := by
    intro h
    have hx := DFunLike.congr_fun h 0
    simp [s, t, Equiv.swap_apply_def] at hx
  rw [← coeff_monoidAlgebraEquiv μ hμ, ← coeff_monoidAlgebraEquiv μ hμ]
  simp [δ, hst.symm]

end TauCeti.HeckeAlgebra
