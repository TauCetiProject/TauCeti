/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Duality
import TauCeti.Analysis.Normed.Lp.Dual.Family

/-!
# Dual cotype from primal type

A finite type estimate for a family of primal vectors gives a cotype estimate for
families in the continuous dual, with the same constant. The sequence exponents
and the random-moment exponents can be chosen independently, in conjugate pairs.
The randomization uses real signs, also when the scalar field is complex.

`norm_toLp_dual_le_mul_rademacherMoment` is the finite-length version, so it can
be used with optimal constants without assuming an estimate at every length.
`HasType.hasCotype_dual` gives the uniform second-moment implication, including
type one and cotype infinity. Neither completeness nor reflexivity is required.

The proof uses the sequence-duality bound `PiLp.norm_toLp_le_of_norm_sum_apply_le` and the
Rademacher pairing estimate from `TauCeti.Analysis.Normed.Module.RademacherSum.Duality`.
In particular, it does not require the dual functionals to attain their norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, p. 56, dual cotype inequality.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

variable {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- A type bound at one finite length implies the dual cotype bound at that length.
The sequence exponents `p`, `q` and moment exponents `r`, `s` are separately conjugate.
Real signs are used for both real and complex scalar fields. -/
theorem norm_toLp_dual_le_mul_rademacherMoment {r s C : ℝ}
    (hrs : r.HolderConjugate s) (hC : 0 ≤ C)
    (h : ∀ x : ι → E, rademacherMoment r x ≤ C * ‖WithLp.toLp p x‖)
    (f : ι → StrongDual 𝕜 E) :
    ‖WithLp.toLp q f‖ ≤ C * rademacherMoment s f := by
  refine PiLp.norm_toLp_le_of_norm_sum_apply_le (p := p)
    (mul_nonneg hC (rademacherMoment_nonneg _ _)) f fun x ↦ ?_
  calc
    ‖∑ i, f i (x i)‖ ≤ rademacherMoment s f * rademacherMoment r x :=
      norm_sum_apply_le_rademacherMoment_mul hrs f _
    _ ≤ rademacherMoment s f * (C * ‖WithLp.toLp p x‖) :=
      mul_le_mul_of_nonneg_left (h _) (rademacherMoment_nonneg _ _)
    _ = (C * rademacherMoment s f) * ‖WithLp.toLp p x‖ := by ring

/-- Type of a normed space implies cotype of its continuous dual at the conjugate
sequence exponent, with the same second-moment constant. The endpoint `p = 1`,
`q = ∞` is included, over either real or complex scalars. -/
theorem HasType.hasCotype_dual {C : ℝ≥0} (h : HasType E p C) :
    HasCotype (StrongDual 𝕜 E) q C := by
  apply hasCotype_iff.mpr
  intro n f
  simpa only [rademacherMoment_two] using
    norm_toLp_dual_le_mul_rademacherMoment (𝕜 := 𝕜)
      Real.HolderConjugate.two_two C.coe_nonneg
      (fun x : Fin n → E ↦ by
        simpa only [rademacherMoment_two] using h.rademacherSecondMoment_le x) f

end TauCeti
