/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RealAddValuation

import Mathlib.Analysis.Normed.Ring.WithAbs
import TauCeti.Analysis.Normed.Field.Dense
import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm

/-!
# Intermediate fields of `PadicAlgCl p` and their norms

An intermediate field `L` between `ℚ_[p]` and its algebraic closure `PadicAlgCl p` carries two
norms: the restriction of the spectral norm of `PadicAlgCl p`, and the norm
`algebraicExtensionNormedField ℚ_[p] L` that `L` has as an algebraic extension of `ℚ_[p]`. Both
extend the norm of `ℚ_[p]`, so uniqueness of such extensions makes them equal. Consequently, on a
finite `L` viewed as a nonarchimedean local field, norm bounds are valuation bounds.

The intermediate fields finite over `ℚ_[p]` are countably many.

## Main results

* `IntermediateField.norm_coe_padicAlgCl`: the two norms on an intermediate field agree.
* `IntermediateField.norm_coe_padicAlgCl_le_rpow_iff`: on a finite intermediate field with
  absolute ramification index `e`, `‖x‖ ≤ p ^ (-r / e)` exactly when `r ≤ v(x)`.
* `TauCeti.PadicAlgCl.countable_setOf_finiteDimensional`: `PadicAlgCl p` has countably many
  intermediate fields finite over `ℚ_[p]`.
-/

public section

namespace IntermediateField

open TauCeti

/-- The norm induced by the embedding into the p-adic algebraic closure agrees with the
local-field spectral norm on an intermediate field. -/
theorem norm_coe_padicAlgCl {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : L) :
    letI := algebraicExtensionNormedField ℚ_[p] L
    ‖(x : PadicAlgCl p)‖ = ‖x‖ := by
  let v := (NormedField.toAbsoluteValue (PadicAlgCl p)).under L
  refine algebraicExtensionNormedField_norm_unique ℚ_[p] (f := v) ?_ x
  intro y
  simp only [v, AbsoluteValue.under_apply, NormedField.toAbsoluteValue_apply,
    ← IsScalarTower.algebraMap_apply, PadicAlgCl.norm_extends]
  rw [← coe_nnNorm, ← Padic.normalizedAbsoluteValue_eq_nnnorm p y]
  norm_cast

section Valuation

open ValuativeRel

variable {p : ℕ} [Fact p.Prime]

/-- **Norm bounds are valuation bounds.** On a finite intermediate field `F` of `PadicAlgCl p`,
viewed as a nonarchimedean local field with absolute ramification index `e`, the norm of
`PadicAlgCl p` satisfies `‖x‖ ≤ p ^ (-r / e)` exactly when `r ≤ v_F(x)`. -/
theorem norm_coe_padicAlgCl_le_rpow_iff (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeExtension ℚ_[p] F] (x : F) (r : ℝ) :
    ‖(x : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-r / TauCeti.absoluteRamificationIndex F p) ↔
      (r : WithTop ℝ) ≤ (valuation F).normalizedRealAddVal x := by
  rw [norm_coe_padicAlgCl, ← TauCeti.padicNormedField_norm_def F p x]
  exact TauCeti.padicNormedField_norm_le_rpow_iff p x r

end Valuation

end IntermediateField

namespace TauCeti.PadicAlgCl

/-- `PadicAlgCl p` has countably many intermediate fields finite over `ℚ_[p]`.

Ports `PadicAlgCl.countable_finiteDimensional` from TauCetiProject/TauCeti#43004 by chrisflav. -/
theorem countable_setOf_finiteDimensional (p : ℕ) [Fact p.Prime] :
    {E : IntermediateField ℚ_[p] (PadicAlgCl p) | FiniteDimensional ℚ_[p] E}.Countable :=
  (IntermediateField.countable_setOf_finiteDimensional_and_isSeparable_of_denseRange
    (Ω := PadicAlgCl p) (Padic.denseRange_ratCast p)).mono fun E h ↦ by
    rw [Set.mem_ofPred_eq] at h ⊢
    exact ⟨h, inferInstance⟩

end TauCeti.PadicAlgCl
