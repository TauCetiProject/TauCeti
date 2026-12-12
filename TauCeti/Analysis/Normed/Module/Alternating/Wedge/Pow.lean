/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic

/-!
# Continuity of wedge powers

Taking a fixed wedge power of a real alternating form is continuous for the operator norm.
This allows passing wedge products to limits of differential forms in coordinate charts.
-/

public section

namespace ContinuousAlternatingMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A fixed wedge power is continuous as a function of the alternating form. -/
@[fun_prop]
theorem continuous_wedgePow (m : ℕ) :
    Continuous (fun a : E [⋀^Fin k]→L[ℝ] ℝ ↦ a.wedgePow m) := by
  induction m with
  | zero =>
    exact (continuous_const (y := (0 : E [⋀^Fin k]→L[ℝ] ℝ).wedgePow 0)).congr fun a ↦
      ContinuousAlternatingMap.ext fun w ↦
        (wedgePow_zero_apply _ w).trans (wedgePow_zero_apply a w).symm
  | succ m ih =>
    simpa only [wedgePow_succ, Function.comp_apply, id_eq, pairedWedgeCLM_apply] using
      (((pairedWedgeCLM (k := k * m) (l := k) (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp
        ih).clm_apply (continuous_id : Continuous (id : (E [⋀^Fin k]→L[ℝ] ℝ) → _)))

end ContinuousAlternatingMap
