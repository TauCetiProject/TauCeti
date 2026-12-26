/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Restriction of weak directional derivatives

Commuting restriction with differentiation lets one compare the traces of derivatives
computed on separate subdomains using the trace of a single global derivative.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A weak directional derivative commutes with restriction to any open subdomain. -/
theorem lineDerivL_restrictL (hU : U ≤ Ω) (v : E) (k : ℕ) (u : Wkp μ Ω p (k + 1)) :
    lineDerivL v k (restrictL hU (k + 1) u) = restrictL hU k (lineDerivL v k u) := by
  apply lineDerivL_eq_of_hasWeakLineDerivOn
  exact (((hasWeakLineDerivOn_lineDerivL v k u).mono hU).congr_ae
    (value_restrictL_ae hU _ u).symm).congr_ae_deriv (value_restrictL_ae hU _ _).symm

end TauCeti.Wkp
