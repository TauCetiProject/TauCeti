/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.Local.Examples
import TauCeti.Analysis.Sobolev.Local.W1p

/-!
# The logarithm of the norm in two dimensions

On a two-dimensional real inner product space `V` with a Borel additive Haar measure, the function
`y ↦ log ‖y‖` is in the first-order local Sobolev class `TauCeti.MemW1pLoc p Ω` of an open set `Ω`
containing the origin exactly when `p < 2`
(`TauCeti.memW1pLoc_log_norm_iff_of_finrank_eq_two`). This is the planar statement
`TauCeti.memWkpLoc_one_log_norm_iff`, transported along a linear isometry `ℂ ≃ V`, which preserves
the norm and carries Haar measures to Haar measures.
-/

public section

open MeasureTheory TopologicalSpace Module
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}

/-- **`log ‖y‖` is locally `W^{1,p}` near the origin of a plane exactly for `p < 2`.** On a
two-dimensional real inner product space with a Borel additive Haar measure, `y ↦ log ‖y‖` is in
`MemW1pLoc p Ω` for an open `Ω` containing the origin if and only if `p < 2`. -/
theorem memW1pLoc_log_norm_iff_of_finrank_eq_two (hV : finrank ℝ V = 2) {Ω : Opens V}
    (h0 : (0 : V) ∈ Ω) : MemW1pLoc p Ω (fun y : V ↦ Real.log ‖y‖) μ ↔ p < 2 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  -- A linear isometry `ℂ ≃ V` preserves `log ‖·‖` and transports the planar statement.
  let b : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let e : ℂ ≃ₗᵢ[ℝ] V := Complex.orthonormalBasisOneI.repr.trans b.repr.symm
  rw [← e.toContinuousLinearEquiv.memW1pLoc_comp_iff (μ := volume)]
  have hcomp : (fun y : V ↦ Real.log ‖y‖) ∘ e.toContinuousLinearEquiv =
      fun z : ℂ ↦ Real.log ‖z‖ := by
    funext z
    simp
  rw [hcomp, ← memWkpLoc_one_iff_memW1pLoc]
  exact memWkpLoc_one_log_norm_iff (by simpa using h0)

end TauCeti
