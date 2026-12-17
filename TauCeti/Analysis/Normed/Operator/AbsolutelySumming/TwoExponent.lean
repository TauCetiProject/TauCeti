/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summing operators with two exponents

The extended `(q,p)`-summing gauge bounds the strong `ℓ^q` norm of the image of a finite
tuple by its weak `ℓᵖ` norm. The output exponent comes first. On the diagonal this is
`ContinuousLinearMap.summingENorm`.

The basic finite-tuple bounds, ideal inequalities, and rank-one value are in
`TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic`. Repetition shows that every
nonzero operator into a normed space has infinite gauge when `q < p`. A space with real-sign
Rademacher cotype `q` at moment two makes every operator into it `(q,1)`-summing, with the
cotype constant times the operator norm. These bounds are inputs to domination and
factorization results.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, §7.2, pp. 74–75.

The gauge construction and ideal estimates extend the diagonal construction in
`ContinuousLinearMap.summingENorm`.
-/

public section

noncomputable section

open TauCeti
open scoped ENNReal NNReal

namespace ContinuousLinearMap

section NormedField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- Repeating a vector rules out a finite `(q,p)`-summing bound for a nonzero operator
when the output exponent is smaller than the input exponent. -/
theorem qpSummingENorm_eq_top_of_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : T ≠ 0) (hqp : q < p) : T.qpSummingENorm q p = ∞ := by
  by_contra hfin
  obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
    by_contra! h
    exact hT (by ext v; exact h v)
  have hvnorm : 0 < ‖T v‖ := norm_pos_iff.mpr hv
  have key : (q⁻¹).toReal ≤ (p⁻¹).toReal := le_of_forall_rpow_le_mul_rpow
      (C := (T.qpSummingENorm q p).toReal * ‖v‖ / ‖T v‖) fun n ↦ by
    have hn : ‖WithLp.toLp q (Function.const (Fin (n + 1)) (T v))‖ ≤
        (T.qpSummingENorm q p).toReal *
          ‖WithLp.toLp p (Function.const (Fin (n + 1)) v)‖ :=
      (norm_toLp_le_toReal_qpSummingENorm_mul hfin (Function.const _ v)).trans
        (mul_le_mul_of_nonneg_left (weakLpNorm_le_norm p _) ENNReal.toReal_nonneg)
    rw [PiLp.norm_toLp_const', PiLp.norm_toLp_const'] at hn
    have hn' : ((n : ℝ) + 1) ^ (q⁻¹).toReal * ‖T v‖ ≤
        (T.qpSummingENorm q p).toReal * (((n : ℝ) + 1) ^ (p⁻¹).toReal * ‖v‖) := by
      simpa [one_div] using hn
    rw [div_mul_eq_mul_div, le_div_iff₀ hvnorm]
    exact hn'.trans_eq (by ring)
  have hp : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  have hq : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  exact hqp.not_ge (ENNReal.inv_le_inv.mp ((ENNReal.toReal_le_toReal hq hp).mp key))

end NormedField

section Cotype

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {C : ℝ≥0}

/-- Rademacher cotype at moment two makes every operator into the space `(q,1)`-summing.
The bound is the cotype constant times the operator norm. -/
theorem qpSummingENorm_le_of_hasCotype (T : E →L[𝕜] F) (hF : HasCotype F q C) :
    T.qpSummingENorm q 1 ≤ C * ‖T‖ₑ := by
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    qpSummingENorm_le_ofReal_iff (mul_nonneg C.coe_nonneg (norm_nonneg _))]
  intro n x
  have hx : rademacherSecondMoment x ≤ weakLpNorm (𝕜 := 𝕜) 1 x := by
    apply rademacherSecondMoment_le_of_sq_le (apply_nonneg _ _)
    apply Finset.expect_le Finset.univ_nonempty
    intro ε _
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := norm_sum_smul_le_weakLpNorm_one (𝕜 := 𝕜) x
      (c := fun i ↦ ((ε i : ℤ) : 𝕜)) (fun i ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h])
    simpa only [Int.cast_smul_eq_zsmul, Units.smul_def] using h
  calc
    _ ≤ C * rademacherSecondMoment (fun i ↦ T (x i)) := hF.norm_toLp_le _
    _ ≤ C * (‖T‖ * rademacherSecondMoment x) := by
      gcongr
      exact rademacherSecondMoment_map_le T T.le_opNorm x
    _ ≤ C * (‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 x) := by gcongr
    _ = _ := by ring

end Cotype

end ContinuousLinearMap
