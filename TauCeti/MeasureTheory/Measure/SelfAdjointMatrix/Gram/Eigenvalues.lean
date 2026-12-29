/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Map
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Hermitian.Gram
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Gram

/-!
# The eigenvalue law of a Gram matrix and of its companion

For an `m × n` matrix `X` over `ℝ` or `ℂ` the Gram matrix `X * Xᴴ` and its companion `Xᴴ * X` have
the same nonzero eigenvalues. This file states the consequence for laws: the law of the decreasing
eigenvalue vector of `X * Xᴴ` is that of the companion matrix, truncated to `m` entries or padded
with zeros.

## Main results

* `MeasureTheory.Measure.map_orderedEigenvalues_rowGram_eq_map_dite`: the comparison of the laws.
-/

public section

open Matrix selfAdjoint

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m n : ℕ}

/-- **The companion Gram law.** Let `X` be an `m × n` matrix over `ℝ` or `ℂ` with law `μ`, and let
`Y = Xᴴ`. The decreasing eigenvalue vector of `X * Xᴴ` has the law of the vector with `m` entries
whose entry `k` is the entry `k` of the decreasing eigenvalue vector of the `n × n` matrix `Y * Yᴴ`
for `k < n`, and zero otherwise. The measure `μ` need not be finite. -/
theorem map_orderedEigenvalues_rowGram_eq_map_dite (μ : Measure (Matrix (Fin m) (Fin n) 𝕜)) :
    μ.map (fun X ↦ orderedEigenvalues (rowGram X)) =
      ((μ.map conjTranspose).map fun Y ↦ orderedEigenvalues (rowGram Y)).map
        fun (d : Fin n → ℝ) (k : Fin m) ↦ if hk : (k : ℕ) < n then d ⟨k, hk⟩ else 0 := by
  have hpad : Measurable fun (d : Fin n → ℝ) (k : Fin m) ↦
      if hk : (k : ℕ) < n then d ⟨k, hk⟩ else 0 :=
    .of_eval fun k ↦ by split_ifs <;> fun_prop
  have hgram : Measurable fun Y : Matrix (Fin n) (Fin m) 𝕜 ↦ orderedEigenvalues (rowGram Y) :=
    continuous_orderedEigenvalues.measurable.comp measurable_rowGram
  rw [Measure.map_map hgram (by fun_prop), Measure.map_map hpad (hgram.comp (by fun_prop))]
  refine congrArg (fun f ↦ Measure.map f μ) (funext fun X ↦ funext fun k ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, orderedEigenvalues_rowGram_eq_dite,
    ← rowGram_conjTranspose]

end MeasureTheory.Measure
