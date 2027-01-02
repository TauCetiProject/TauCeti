/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.BaseChange.Semisimple
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimplicity of a complexification

A real representation `σ` of a monoid is a *complexification* of a complex representation `ρ` when
the scalar extension `ℂ ⊗[ℝ] σ` is equivalent to `ρ`. This file records the resulting transfer of
semisimplicity between `σ` and `ρ`, the real-form/complexification interface of
`SurfaceGroupCharacterVarieties` §6.2.

Over the perfect field `ℝ`, a finite-dimensional semisimple real representation remains semisimple
after scalar extension to `ℂ` (`Representation.isSemisimpleRepresentation_baseChange`), and
semisimplicity descends along every field extension
(`Representation.isSemisimpleRepresentation_of_baseChange`). An equivalence of representations
preserves and reflects semisimplicity (`Representation.Equiv.isSemisimpleRepresentation_iff`).
Combining these facts gives the criterion below.

## Main results

* `Representation.IsComplexification`: `σ` is a complexification of `ρ` when `ℂ ⊗[ℝ] σ ≃ ρ`.
* `Representation.IsComplexification.isSemisimpleRepresentation_iff`: for finite-dimensional `σ`,
  `σ` is semisimple iff its complexification `ρ` is.
* `Representation.IsComplexification.isSemisimpleRepresentation_of_isSemisimple`:
  semisimplicity of `ρ` descends to `σ` without a finite-dimensionality hypothesis.
-/

public section

namespace Representation

variable {G W V : Type*} [Monoid G] [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℂ V]

/-- A real representation `σ` is a **complexification** of a complex representation `ρ` when the
extension of scalars `ℂ ⊗[ℝ] σ` is equivalent to `ρ` as a representation of `G` over `ℂ`. -/
def IsComplexification (σ : Representation ℝ G W) (ρ : Representation ℂ G V) : Prop :=
  Nonempty ((σ.baseChange ℂ).Equiv ρ)

variable {σ : Representation ℝ G W} {ρ : Representation ℂ G V}

/-- **Semisimplicity of a complexification descends to the real form.** If `σ` is a
complexification of `ρ` and `ρ` is semisimple, then `σ` is semisimple; no finite-dimensionality of
`σ` is needed. -/
theorem IsComplexification.isSemisimpleRepresentation_of_isSemisimple
    (h : σ.IsComplexification ρ) (hρ : ρ.IsSemisimpleRepresentation) :
    σ.IsSemisimpleRepresentation := by
  obtain ⟨e⟩ := h
  have hbase : (σ.baseChange ℂ).IsSemisimpleRepresentation :=
    e.isSemisimpleRepresentation_iff.mpr hρ
  exact @isSemisimpleRepresentation_of_baseChange ℝ G W _ _ _ _ ℂ _ _ σ hbase

/-- **Semisimplicity of a finite-dimensional complexification.** If `σ` is a complexification of
`ρ` and `σ` is finite-dimensional, then `σ` is semisimple if and only if `ρ` is semisimple. -/
theorem IsComplexification.isSemisimpleRepresentation_iff [FiniteDimensional ℝ W]
    (h : σ.IsComplexification ρ) :
    σ.IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation := by
  obtain ⟨e⟩ := h
  constructor
  · intro hσ
    have hbase : (σ.baseChange ℂ).IsSemisimpleRepresentation :=
      @isSemisimpleRepresentation_baseChange ℝ G W _ _ _ _ ℂ _ _ _ _ σ hσ
    exact e.isSemisimpleRepresentation_iff.mp hbase
  · intro hρ
    have hbase : (σ.baseChange ℂ).IsSemisimpleRepresentation :=
      e.isSemisimpleRepresentation_iff.mpr hρ
    exact @isSemisimpleRepresentation_of_baseChange ℝ G W _ _ _ _ ℂ _ _ σ hbase

end Representation
