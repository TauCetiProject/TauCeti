/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic

/-!
# Commutator characters of the standard Fock datum

The square of the alternating bicharacter is the commutator on phase space.
For the standard Fock datum it realizes every real plane wave, so Fourier uniqueness
can be used to detect vectors by translates of the Gaussian projection.
-/

public section

open Complex
open scoped InnerProductSpace

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The commutator with `-it/2` is the plane wave of frequency `t` in real coordinates. -/
theorem heisenbergDatum_one_mul_I_sq (t : EuclideanSpace ℂ ι) (y : ι → ℂ) :
    heisenbergDatum 1 y ((-I / 2) • t.ofLp) ^ 2 =
      exp (⟪WithLp.toLp 2 y, t⟫_ℝ * I) := by
  rw [heisenbergDatum_apply, signMatrix_one, Matrix.one_mulVec, Matrix.one_mulVec,
    ← Complex.exp_natCast_mul, PiLp.inner_apply]
  congr 1
  simp only [dotProduct, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.inner, re_eq_add_conj]
  simp
  ring

end TauCeti.Fock
