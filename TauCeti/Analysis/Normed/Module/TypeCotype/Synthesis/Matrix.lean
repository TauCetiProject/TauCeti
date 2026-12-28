/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Length
public import TauCeti.Analysis.Normed.Module.GaussianSum.LawNorm

/-!
# Gaussian extremality for matrix synthesis

Let `S` be a rectangular scalar matrix and let `Sx` denote its row combinations of a tuple
of vectors. An upper scalar bound `‖Sa‖₂ ≤ A ‖a‖₂` gives
`‖Sx‖₂ ≤ C A G₂(x)` in a space of standard Gaussian cotype two with constant `C`.
A lower scalar bound `B ‖a‖₂ ≤ ‖Sa‖₂` gives
`B G₂(x) ≤ T ‖Sx‖₂` in a space of standard Gaussian type two with constant `T`.
The two estimates use their respective scalar bound separately. A type or cotype bound
at the number of rows suffices; a uniform bound supplies this through
`TauCeti.TypeCotype.typeAt_le_tau` or `TauCeti.TypeCotype.cotypeAt_le_cot`.

These are the finite matrix estimates for scalar synthesis. On a common disjoint partition,
the matrix entries are the scalar function values multiplied by square roots of cell masses.
Thus its vector row norm is the Bochner second moment of the synthesized simple function.
The Gaussian law is normalized by `E |g|² = 1`. Empty index types, zero bounds and incomplete
normed spaces are allowed.

Both estimates apply the scaled covariance comparison
`MeasureTheory.Measure.IsStandardGaussianLaw.mul_lawNorm_le_mul_lawNorm_of_forall_dual`
to the scalar evaluations of the rows and the scaled input tuple.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.20–7.1.21, pp. 69–71.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.TypeCotype
open scoped ENNReal NNReal

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {g : Measure 𝕜}
  {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An upper scalar synthesis bound gives the vector synthesis bound with the standard
Gaussian cotype-two constant. Only the upper scalar bound is needed. -/
theorem ofReal_norm_toLp_sum_smul_le_mul_lawNorm (S : Matrix ι κ 𝕜)
    (hg : IsStandardGaussianLaw g) (x : κ → E)
    {A C : ℝ≥0} (hC : cotypeAt E g 2 2 (Fintype.card ι) ≤ C)
    (hS : ∀ a : EuclideanSpace 𝕜 κ, ‖WithLp.toLp 2 (S *ᵥ WithLp.ofLp a)‖ ≤ A * ‖a‖) :
    ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ ∑ j, S i j • x j)‖ ≤
      C * A * lawNorm g 2 x := by
  have := hg.isProbabilityMeasure
  have hrows := ((hg.memLp_id (by simp : (2 : ℝ≥0∞) ≠ ∞)).cotypeAt_card_le_iff
    ENNReal.coe_ne_top).1 hC (fun i ↦ ∑ j, S i j • x j)
  rw [mul_assoc]
  refine hrows.trans (mul_le_mul_right ?_ _)
  rw [← one_mul (lawNorm g 2 _), ← ENNReal.coe_one]
  refine hg.mul_lawNorm_le_mul_lawNorm_of_forall_dual 2 _ _ fun f ↦ ?_
  simpa only [NNReal.coe_one, one_mul, _root_.map_sum, map_smul, smul_eq_mul,
    WithLp.ofLp_toLp, funext (S.mulVec_apply_eq_sum (fun j ↦ f (x j)))] using
    hS (WithLp.toLp 2 fun j ↦ f (x j))

/-- A lower scalar synthesis bound gives the reverse vector synthesis bound with the standard
Gaussian type-two constant, which may be infinite. No upper scalar bound or injectivity
hypothesis is needed. -/
theorem mul_lawNorm_le_mul_ofReal_norm_toLp_sum_smul (S : Matrix ι κ 𝕜)
    (hg : IsStandardGaussianLaw g) (x : κ → E)
    {B : ℝ≥0} {T : ℝ≥0∞} (hT : typeAt E g 2 2 (Fintype.card ι) ≤ T)
    (hS : ∀ a : EuclideanSpace 𝕜 κ, B * ‖a‖ ≤ ‖WithLp.toLp 2 (S *ᵥ WithLp.ofLp a)‖) :
    B * lawNorm g 2 x ≤
      T * ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ ∑ j, S i j • x j)‖ := by
  refine le_trans ?_ ((typeAt_card_le_iff.1 hT) (fun i ↦ ∑ j, S i j • x j))
  rw [← one_mul (lawNorm g 2 (fun i ↦ ∑ j, S i j • x j)), ← ENNReal.coe_one]
  refine hg.mul_lawNorm_le_mul_lawNorm_of_forall_dual 2 _ _ fun f ↦ ?_
  simpa only [NNReal.coe_one, one_mul, _root_.map_sum, map_smul, smul_eq_mul,
    WithLp.ofLp_toLp, funext (S.mulVec_apply_eq_sum (fun j ↦ f (x j)))] using
    hS (WithLp.toLp 2 fun j ↦ f (x j))

end Matrix
