/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Semigroups.UniformlyContinuous

/-!
# Continuous one-parameter semigroups in a Banach algebra

Let `𝔸` be a complete normed real algebra and `P : ℝ → 𝔸` a function with `P 0 = 1` and
`P (s + t) = P s * P t` for all `s, t ≥ 0`. If `P` is continuous at `0` within `[0, ∞)`, then there
is exactly one `a : 𝔸`, the generator of `P`, with `P t = exp (t • a)` for every `t ≥ 0`
(`TauCeti.Semigroups.existsUnique_forall_eq_exp_smul`). The generator is the derivative of `P` at
`0` within `[0, ∞)`. Only the values of `P` at nonnegative times matter.

For the algebra of bounded operators on a Banach space this says that a semigroup continuous in
operator norm is the exponential of a bounded operator, and the general case is deduced from it:
left multiplication by the elements `P t` is a semigroup of bounded operators on `𝔸`, and its
generator is left multiplication by an element of `𝔸`.

## Main statements

* `TauCeti.Semigroups.hasDerivWithinAt_zero_of_forall_eq_exp_smul`: the generator is the derivative
  at `0` within `[0, ∞)`.
* `TauCeti.Semigroups.existsUnique_forall_eq_exp_smul`: a one-parameter semigroup continuous at `0`
  is `t ↦ exp (t • a)` for exactly one `a`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Theorem I.3.7, for semigroups of operators.
-/

public section

open NormedSpace Set

namespace TauCeti.Semigroups

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- If `P t = exp (t • a)` for every `t ≥ 0`, then `a` is the derivative of `P` at `0` within
`[0, ∞)`. -/
theorem hasDerivWithinAt_zero_of_forall_eq_exp_smul {P : ℝ → 𝔸} {a : 𝔸}
    (h : ∀ t, 0 ≤ t → P t = exp (t • a)) : HasDerivWithinAt P a (Ici 0) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ exp (t • a)) a 0 := by
    simpa using hasDerivAt_exp_smul_const a (0 : ℝ)
  exact hd.hasDerivWithinAt.congr h (h 0 le_rfl)

/-- A bounded operator on `𝔸` whose exponentials at nonnegative times are left multiplications is
itself left multiplication by its value at `1`. -/
private theorem eq_mul_apply_one_of_forall_exp_smul_eq_mul {A : 𝔸 →L[ℝ] 𝔸} {P : ℝ → 𝔸}
    (h : ∀ t, 0 ≤ t → exp (t • A) = ContinuousLinearMap.mul ℝ 𝔸 (P t)) :
    A = ContinuousLinearMap.mul ℝ 𝔸 (A 1) := by
  have hd (y : 𝔸) : HasDerivAt (fun t : ℝ ↦ exp (t • A) y) (A y) 0 := by
    simpa using A.hasDerivAt_exp_smul_apply (0 : ℝ) y
  ext x
  -- `exp (t • A) x = (exp (t • A) 1) * x` for `t ≥ 0`; compare the right derivatives at `0`.
  have heq (t : ℝ) (ht : t ∈ Ici 0) : exp (t • A) x = exp (t • A) 1 * x := by
    rw [h t ht, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', mul_one]
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hd x).hasDerivWithinAt
    (((hd 1).mul_const x).hasDerivWithinAt.congr heq (heq 0 self_mem_Ici))

/-- **Continuous one-parameter semigroups in a Banach algebra are exponentials.** If `P 0 = 1`,
`P (s + t) = P s * P t` for all `s, t ≥ 0`, and `P` is continuous at `0` within `[0, ∞)`, then there
is exactly one `a` with `P t = exp (t • a)` for every `t ≥ 0`. -/
theorem existsUnique_forall_eq_exp_smul {P : ℝ → 𝔸} (h0 : P 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hcont : ContinuousWithinAt P (Ici 0) 0) :
    ∃! a : 𝔸, ∀ t, 0 ≤ t → P t = exp (t • a) := by
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb ↦
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hasDerivWithinAt_zero_of_forall_eq_exp_smul ha)
      (hasDerivWithinAt_zero_of_forall_eq_exp_smul hb)
  -- Left multiplication by `P t` is a semigroup of operators on `𝔸`, continuous in norm at `0`.
  have hP : ContinuousAt (fun t : NNReal ↦ ContinuousLinearMap.mul ℝ 𝔸 (P t)) 0 :=
    (ContinuousLinearMap.mul ℝ 𝔸).continuous.continuousAt.comp
      (hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨NNReal.continuous_coe.tendsto' 0 0 NNReal.coe_zero, .of_forall fun t ↦ t.coe_nonneg⟩))
  let S : StronglyContinuousSemigroup 𝔸 :=
    { toFun := fun t ↦ ContinuousLinearMap.mul ℝ 𝔸 (P t)
      map_zero' := by ext x; simp [h0]
      map_add' := fun s t ↦ by
        ext x
        simp [hadd s t s.coe_nonneg t.coe_nonneg, mul_assoc]
      continuousAt_zero' := fun x ↦ hP.clm_apply continuousAt_const }
  obtain ⟨A, hA⟩ := S.domain_eq_top_iff_exists_eq_ofBounded.mp
    (S.continuousAt_zero_iff_domain_eq_top.mp hP)
  have hexp (t : ℝ) (ht : 0 ≤ t) : exp (t • A) = ContinuousLinearMap.mul ℝ 𝔸 (P t) :=
    (StronglyContinuousSemigroup.ofBounded_apply A ⟨t, ht⟩).symm.trans
      (DFunLike.congr_fun hA ⟨t, ht⟩).symm
  refine ⟨A 1, fun t ht ↦ ?_⟩
  have h := congr($(hexp t ht) 1)
  rw [eq_mul_apply_one_of_forall_exp_smul_eq_mul hexp, ← map_smul, exp_mulLeft_apply] at h
  simpa using h.symm

end TauCeti.Semigroups
