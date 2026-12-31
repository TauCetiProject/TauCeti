/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Duality
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Lp.Dual.Family
import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Rademacher type and cotype under duality

A finite type estimate for a family of primal vectors gives a cotype estimate for
families in the continuous dual, with the same constant. The sequence exponents
and the random-moment exponents can be chosen independently, in conjugate pairs.
The randomization uses real signs, also when the scalar field is complex.

In the other direction, a type bound on the dual gives a cotype bound on the original
space via its canonical isometry into the bidual. In particular, type measured with
the `p`-th moment gives cotype measured with the conjugate moment without any loss in
the constant. This is the form needed to transfer cotype to martingale differences.

Both estimates apply at a single finite length. The uniform second-moment statements
`HasType.hasCotype_dual` and `HasType.hasCotype_of_dual` include type one and cotype infinity.
Neither completeness nor reflexivity is required.

The proof uses the sequence-duality bound `PiLp.norm_toLp_le_of_norm_sum_apply_le` and the
Rademacher pairing estimate from `TauCeti.Analysis.Normed.Module.RademacherSum.Duality`.
In particular, it does not require the dual functionals to attain their norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 311–313.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, p. 56, dual cotype inequality.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

variable {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
  {p q : ℝ≥0∞} [p.HolderConjugate q]

section PrimalType

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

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

end PrimalType

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A type estimate for the continuous dual at a single finite length gives cotype at
the same length with the same constant. The sequence exponents `p`, `q` and Rademacher
moments `r`, `s` are separately conjugate. In particular one may take `p = r` and `q = s`. -/
theorem norm_toLp_le_mul_rademacherMoment_of_dual {r s C : ℝ}
    (hrs : r.HolderConjugate s) (hC : 0 ≤ C)
    (h : ∀ f : ι → StrongDual 𝕜 E, rademacherMoment r f ≤ C * ‖WithLp.toLp p f‖)
    (x : ι → E) :
    ‖WithLp.toLp q x‖ ≤ C * rademacherMoment s x := by
  let : NormedAddCommGroup (StrongDual 𝕜 E) := ContinuousLinearMap.normedAddCommGroup
  let J : E →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := NormedSpace.inclusionInDoubleDualLi 𝕜
  calc
    ‖WithLp.toLp q x‖ = ‖WithLp.toLp q fun i ↦ J (x i)‖ :=
      PiLp.norm_eq_of_forall_norm_eq (x := WithLp.toLp q x)
        (y := WithLp.toLp q fun i ↦ J (x i)) fun i ↦ (J.norm_map (x i)).symm
    _ ≤ C * rademacherMoment s (fun i ↦ J (x i)) :=
      norm_toLp_dual_le_mul_rademacherMoment (𝕜 := 𝕜) (E := StrongDual 𝕜 E) (q := q) hrs hC h
        (fun i ↦ J (x i))
    _ ≤ C * rademacherMoment s x := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact (rademacherMoment_map_le hrs.symm.pos J.toLinearMap.toAddMonoidHom (M := 1)
        (fun y ↦ (J.norm_map y).trans_le (one_mul _).symm.le) x).trans_eq (one_mul _)

/-- Type of the real or complex continuous dual implies cotype of the original space
at the conjugate exponent with the same second-moment constant, including `p = 1`, `q = ∞`. -/
theorem HasType.hasCotype_of_dual {C : ℝ≥0} (h : HasType (StrongDual 𝕜 E) p C) :
    HasCotype E q C := by
  let : NormedAddCommGroup (StrongDual 𝕜 E) := ContinuousLinearMap.normedAddCommGroup
  exact (h.hasCotype_dual (𝕜 := 𝕜) (E := StrongDual 𝕜 E) (q := q)).of_linearIsometry (R := 𝕜)
    (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜)

end TauCeti
