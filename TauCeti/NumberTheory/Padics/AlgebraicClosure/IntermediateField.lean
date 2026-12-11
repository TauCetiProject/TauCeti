/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Normed.Ring.WithAbs
import TauCeti.Analysis.Normed.Field.Dense

/-!
# Intermediate fields of `PadicAlgCl p` and their norms

An intermediate field `L` between `ℚ_[p]` and its algebraic closure `PadicAlgCl p` carries two
norms: the restriction of the spectral norm of `PadicAlgCl p`, and the norm
`algebraicExtensionNormedField ℚ_[p] L` that `L` has as an algebraic extension of `ℚ_[p]`. Both
extend the norm of `ℚ_[p]`, so uniqueness of such extensions makes them equal.

The finite intermediate fields are countably many: by Krasner's lemma each is `ℚ_[p]⟮y⟯` for some
`y` algebraic over the dense subfield `ℚ`
(`IntermediateField.exists_isSeparable_eq_adjoin_simple_of_denseRange`), and the elements of
`PadicAlgCl p` algebraic over `ℚ` are countably many.

## Main results

* `IntermediateField.norm_coe_padicAlgCl`: the two norms on an intermediate field agree.
* `PadicAlgCl.countable_setOf_finiteDimensional`: `PadicAlgCl p` has countably many intermediate
  fields finite over `ℚ_[p]`.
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

end IntermediateField

namespace PadicAlgCl

open IntermediateField

/-- `PadicAlgCl p` has countably many intermediate fields finite over `ℚ_[p]`: each is generated
over `ℚ_[p]` by an element algebraic over `ℚ`. -/
theorem countable_setOf_finiteDimensional (p : ℕ) [Fact p.Prime] :
    {E : IntermediateField ℚ_[p] (PadicAlgCl p) | FiniteDimensional ℚ_[p] E}.Countable := by
  refine ((Algebraic.countable ℚ (PadicAlgCl p)).image fun y ↦ ℚ_[p]⟮y⟯).mono fun E hE ↦ ?_
  have : FiniteDimensional ℚ_[p] E := hE
  obtain ⟨y, hy, rfl⟩ := exists_isSeparable_eq_adjoin_simple_of_denseRange
    (Ω := PadicAlgCl p) (Padic.denseRange_ratCast p) E
  exact ⟨y, hy.isIntegral.isAlgebraic, rfl⟩

end PadicAlgCl
