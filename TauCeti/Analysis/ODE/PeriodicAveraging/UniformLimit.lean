/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Mean
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Period means of uniform limits

`TendstoUniformlyOn.tendsto_mean` allows uniform approximation on just one period before
taking the mean. It applies to interval-integrable functions without continuity assumptions.
-/

public section

open Filter MeasureTheory
open scoped Interval Topology

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ} {f : ℝ → E}

/-- Uniform convergence on one period implies convergence of the means when the
approximants are eventually integrable over that period. -/
theorem _root_.TendstoUniformlyOn.tendsto_mean {ι : Type*} {l : Filter ι} {F : ι → ℝ → E}
    (h : TendstoUniformlyOn F f l [[0, P]])
    (hF : ∀ᶠ i in l, IntervalIntegrable (F i) volume 0 P) :
    Tendsto (fun i => mean P (F i)) l (𝓝 (mean P f)) := by
  simp_rw [mean_eq_smul_integral]
  exact tendsto_const_nhds.smul (h.tendsto_intervalIntegral hF)

end TauCeti.PeriodicAveraging
