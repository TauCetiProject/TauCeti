/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Power
import TauCeti.Basic.Real.ConjExponents

/-!
# Coordinates of a lattice power sum

Each coordinate is dominated in absolute value by the lattice power sum. In particular,
the coordinates belong to its principal order ideal.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Lattice E]
  [Module ℝ E] {p : ℝ≥0∞} {x : ι → E} {u : E}

/-- The absolute value of each coordinate is at most the lattice power sum. -/
theorem LatticePower.abs_le (h : LatticePower p x u) (i : ι) : |x i| ≤ u := by
  classical
  have hpos := h.sum_smul_le (b := Pi.single i 1) (by simp [PiLp.toLp_single])
  have hneg := h.sum_smul_le (b := Pi.single i (-1)) (by simp [PiLp.toLp_single])
  simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, one_smul, neg_smul] at hpos hneg
  exact sup_le hpos (by simpa using hneg)

end TauCeti
