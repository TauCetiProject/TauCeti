/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
public import TauCeti.Probability.Martingale.TypeCotype.OnCover
import TauCeti.Analysis.Normed.Module.RademacherSum.Dual.Cotype
import TauCeti.Probability.Distributions.Rademacher.Moment

/-!
# Martingale type and cotype from randomized bounds

A lower randomized martingale bound converts a Rademacher type estimate into a
martingale type estimate. An upper randomized bound does the same for cotype.
If the Rademacher estimate uses the same moment as the randomized bound, the new
constant is exactly the product of the two constants. The inner exponent measuring
the sizes of the individual differences may differ from this outer moment.

The initial value is included among the differences. Thus the conclusions are the
existing `TauCeti.MartingaleTypeBound` and `TauCeti.MartingaleCotypeBound`, with no
zero-start restriction. For the second-moment predicates `TauCeti.HasType` and
`TauCeti.HasCotype`, monotonicity of Rademacher moments preserves the same product
constant for outer moments `1 ≤ r ≤ 2` in the type case and `2 ≤ r` in the
cotype case, independently of the positive inner exponent.

A type estimate on the continuous dual at the conjugate moment also suffices for
the cotype conclusion, with the same product constant, over either scalar field.

The randomized input is the bound on finite probability filtrations with arbitrary
atom masses; no identification with a one-sided dyadic constant is used.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.3.12–4.3.13, pp. 311–313.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s r : ℝ} {A T : ℝ≥0}

/-- A lower randomized bound and a Rademacher type estimate at the same outer moment
give martingale type with the product constant. The initial value is included. -/
theorem RandomBound.martingaleTypeBound_of_rademacherMoment_le
    (hA : RandomBound E false (.ofReal r) A) (hs : 0 < s) (hr : 1 ≤ r)
    (hT : ∀ (n : ℕ) (y : Fin n → E),
      rademacherMoment r y ≤ T * ‖WithLp.toLp (.ofReal s) y‖) :
    MartingaleTypeBound E s r (A * T) := by
  apply martingaleTypeBound_iff_fin.mpr
  intro N μ _ F f hf n
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ht := hA.with_initial_value hf (by simpa using hr) ENNReal.ofReal_ne_top
    (n := n) MemLp.of_discrete
  have hR : rademacherELpNorm (fun (i : Fin (n + 1)) ω ↦ jumpDiff f i ω)
      (.ofReal r) μ ≤ T * eLpNorm (jumpNorm f n s) (.ofReal r) μ := by
    rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ (fun _ ↦ .of_discrete)]
    simp_rw [eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hr0]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ .of_discrete (.of_forall _)
    intro ω
    simp only [eNorm_eq_self]
    rw [← ofReal_norm_toLp_jumpDiff f n hs ω]
    simpa only [ENNReal.ofReal_mul T.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hT (n + 1) (fun i ↦ jumpDiff f i ω))
  calc
    _ ≤ A * rademacherELpNorm (fun (i : Fin (n + 1)) ω ↦ jumpDiff f i ω)
        (.ofReal r) μ := ht
    _ ≤ A * (T * eLpNorm (jumpNorm f n s) (.ofReal r) μ) := mul_le_mul' le_rfl hR
    _ = _ := by simp [mul_assoc]

/-- An upper randomized bound and a Rademacher cotype estimate at the same outer moment
give martingale cotype with the product constant. The initial value is included. -/
theorem RandomBound.martingaleCotypeBound_of_norm_toLp_le_mul_rademacherMoment
    (hA : RandomBound E true (.ofReal r) A) (hs : 0 < s) (hr : 1 ≤ r)
    (hT : ∀ (n : ℕ) (y : Fin n → E),
      ‖WithLp.toLp (.ofReal s) y‖ ≤ T * rademacherMoment r y) :
    MartingaleCotypeBound E s r (T * A) := by
  apply martingaleCotypeBound_iff_fin.mpr
  intro N μ _ F f hf n
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ht := hA.with_initial_value hf (by simpa using hr) ENNReal.ofReal_ne_top
    (n := n) MemLp.of_discrete
  have hR : eLpNorm (jumpNorm f n s) (.ofReal r) μ ≤
      T * rademacherELpNorm (fun (i : Fin (n + 1)) ω ↦ jumpDiff f i ω) (.ofReal r) μ := by
    rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ (fun _ ↦ .of_discrete)]
    simp_rw [eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hr0]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ .of_discrete (.of_forall _)
    intro ω
    simp only [eNorm_eq_self]
    rw [← ofReal_norm_toLp_jumpDiff f n hs ω]
    simpa only [ENNReal.ofReal_mul T.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hT (n + 1) (fun i ↦ jumpDiff f i ω))
  calc
    _ ≤ T * rademacherELpNorm (fun (i : Fin (n + 1)) ω ↦ jumpDiff f i ω)
        (.ofReal r) μ := hR
    _ ≤ T * (A * eLpNorm (f n) (.ofReal r) μ) := mul_le_mul' le_rfl ht
    _ = _ := by simp [mul_assoc]

/-- An upper randomized bound at `s` and a type bound on the dual at the conjugate
moment `r` give martingale cotype `q` with outer moment `s` and constant `T * A`.
The dual type exponent `p` is conjugate to `q`. Both randomizations use real signs. -/
theorem RandomBound.martingaleCotypeBound_of_dual_type {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] {p q : ℝ} (hA : RandomBound E true (.ofReal s) A)
    (hpq : p.HolderConjugate q) (hrs : r.HolderConjugate s)
    (hT : ∀ (n : ℕ) (f : Fin n → StrongDual 𝕜 E),
      rademacherMoment r f ≤ T * ‖WithLp.toLp (.ofReal p) f‖) :
    MartingaleCotypeBound E q s (T * A) := by
  have := hpq.ennrealOfReal
  exact hA.martingaleCotypeBound_of_norm_toLp_le_mul_rademacherMoment hpq.symm.pos hrs.symm.lt.le
    fun n ↦ norm_toLp_le_mul_rademacherMoment_of_dual hrs T.coe_nonneg (hT n)

/-- Rademacher type `s > 0` gives martingale type `s` at any outer moment `1 ≤ r ≤ 2`
under the lower randomized bound at `r`, with no moment-comparison loss in the product constant. -/
theorem RandomBound.martingaleTypeBound (hA : RandomBound E false (.ofReal r) A)
    (hs : 0 < s) (hr : 1 ≤ r) (hr2 : r ≤ 2) (hT : HasType E (.ofReal s) T) :
    MartingaleTypeBound E s r (A * T) := by
  apply hA.martingaleTypeBound_of_rademacherMoment_le hs hr
  intro n y
  exact (rademacherMoment_mono_exponent (lt_of_lt_of_le zero_lt_one hr) hr2 y).trans
    (by simpa only [rademacherMoment_two] using hT.rademacherSecondMoment_le y)

/-- Rademacher cotype `s > 0` gives martingale cotype `s` at any outer moment `r ≥ 2`
under the upper randomized bound at `r`, with no moment-comparison loss in the product constant. -/
theorem RandomBound.martingaleCotypeBound (hA : RandomBound E true (.ofReal r) A)
    (hs : 0 < s) (hr : 2 ≤ r) (hT : HasCotype E (.ofReal s) T) :
    MartingaleCotypeBound E s r (T * A) := by
  apply hA.martingaleCotypeBound_of_norm_toLp_le_mul_rademacherMoment hs (one_le_two.trans hr)
  intro n y
  apply (hT.norm_toLp_le y).trans
  exact mul_le_mul_of_nonneg_left
    (by simpa only [rademacherMoment_two] using rademacherMoment_mono_exponent two_pos hr y)
    T.coe_nonneg

end TauCeti.UMD
