/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.TypeCotype
public import TauCeti.Probability.RandomSums.Norm.Gaussian
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Gaussian bounds of rank-one and operator balls

For standard Gaussian coefficients, the closed unit ball of operators from `X` to `Y` has
family bound exactly the product of the Gaussian type-two constant of `Y` and the Gaussian
cotype-two constant of `X`. The same bound is achieved as a supremum by the rank-one maps
`l.smulRight y` with both factors in their unit balls. Thus type and cotype give a sharp
quantitative measure of how uniform operator bounds control Gaussian tests.

The output and input random moments may differ. The identities allow infinite constants,
zero spaces and incomplete spaces. Gaussian arrays separate into the two tuples by
`MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_prod_smul`; the finite-test lower bound
uses norming functionals from Hahn–Banach.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.6.3, pp. 236–237.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q : ℝ≥0∞}

/-- The upper estimate in `familyBound_closedBall`: the case `r = 2` of
`familyBound_le_tau_mul_cot`, since the operators of the unit ball have norm at most one. -/
private theorem familyBound_closedBall_le :
    familyBound ν p q (Metric.closedBall (0 : X →L[𝕜] Y) 1) ≤
      TypeCotype.tau Y ν 2 p * TypeCotype.cot X ν 2 q := by
  refine (familyBound_le_tau_mul_cot (r := 2)).trans
    (mul_le_of_le_one_right zero_le (iSup₂_le fun T hT ↦ ?_))
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact mem_closedBall_zero_iff.1 hT

/-- The lower estimate in `familyBound_image2_smulRight_closedBall`: test each pair of tuples
`x` and `y` with the array of inputs `‖yⱼ‖ • xᵢ` and the operators `fᵢ.smulRight (yⱼ / ‖yⱼ‖)`,
where `fᵢ` norms `xᵢ`. The outputs are `‖xᵢ‖ • yⱼ`. -/
private theorem tau_mul_cot_le_familyBound_image2_smulRight (hν : IsStandardGaussianLaw ν) :
    TypeCotype.tau Y ν 2 p * TypeCotype.cot X ν 2 q ≤
      familyBound ν p q (Set.image2 (fun (l : StrongDual 𝕜 X) (y : Y) ↦ l.smulRight y)
        (Metric.closedBall 0 1) (Metric.closedBall 0 1)) := by
  rw [TypeCotype.tau_def, ENNReal.iSup_mul]
  refine iSup_le fun n ↦ ?_
  rw [TypeCotype.cot_def, ENNReal.mul_iSup]
  refine iSup_le fun m ↦ ?_
  rw [TypeCotype.typeAt_def, ENNReal.iSup_mul]
  refine iSup_le fun y ↦ ?_
  rw [TypeCotype.cotypeAt_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rcases eq_or_ne (ENNReal.ofReal ‖WithLp.toLp 2 y‖) 0 with hy | hy
  · have hy0 : y = 0 := by
      simpa using PiLp.norm_eq_zero_iff.mp
        ((ENNReal.ofReal_eq_zero.mp hy).antisymm (norm_nonneg _))
    simp [hy0]
  choose f hf hfx using fun i ↦ exists_dual_vector'' 𝕜 (x i)
  -- Test all pairs of input and output coefficients.
  let T : Fin m × Fin n → X →L[𝕜] Y := fun ij ↦ (f ij.1).smulRight ((‖y ij.2‖ : 𝕜)⁻¹ • y ij.2)
  let u : Fin m × Fin n → X := fun ij ↦ (‖y ij.2‖ : 𝕜) • x ij.1
  have hT (ij : Fin m × Fin n) : T ij ∈ Set.image2 (fun (l : StrongDual 𝕜 X) (y : Y) ↦
      l.smulRight y) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    refine ⟨f ij.1, mem_closedBall_zero_iff.2 (hf _), _, ?_, rfl⟩
    let := NormedSpace.restrictScalars ℝ 𝕜 Y
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_inv] using
      inv_norm_smul_mem_unitClosedBall (y ij.2)
  have hout : (fun ij ↦ T ij (u ij)) = fun ij ↦ (‖x ij.1‖ : 𝕜) • y ij.2 := by
    funext ij
    rcases eq_or_ne (y ij.2) 0 with h | h
    · simp [T, u, h]
    · simp only [T, u, ContinuousLinearMap.smulRight_apply, map_smul, smul_smul, hfx]
      rw [mul_left_comm, mul_inv_cancel₀ (by simpa using h), mul_one]
  -- Summing the Gaussians along rows, respectively columns, separates the two tuples.
  have hin : lawNorm ν q u = ENNReal.ofReal ‖WithLp.toLp 2 y‖ * lawNorm ν q x := by
    rw [hν.lawNorm_prod_smul q x fun j ↦ (‖y j‖ : 𝕜),
      PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp 2 y) fun j ↦ by simp]
  -- The outputs are indexed by the swapped pairs `(j, i)` of `Fin n × Fin m`.
  have hswap : (fun ij : Fin m × Fin n ↦ (‖x ij.1‖ : 𝕜) • y ij.2) =
      (fun ji : Fin n × Fin m ↦ (‖x ji.2‖ : 𝕜) • y ji.1) ∘ Equiv.prodComm (Fin m) (Fin n) := by
    funext ij
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have hout' : lawNorm ν p (fun ij : Fin m × Fin n ↦ (‖x ij.1‖ : 𝕜) • y ij.2) =
      ENNReal.ofReal ‖WithLp.toLp 2 x‖ * lawNorm ν p y := by
    rw [hswap, lawNorm_comp_equiv, hν.lawNorm_prod_smul p y fun i ↦ (‖x i‖ : 𝕜),
      PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp 2 x) fun i ↦ by simp]
  have h := div_le_familyBound_of_fintype hT u (ν := ν) (p := p) (q := q)
  rw [hout, hout', hin] at h
  refine le_of_eq_of_le ?_ h
  rw [mul_comm (ENNReal.ofReal ‖WithLp.toLp 2 x‖),
    ENNReal.mul_div_mul_comm (.inl hy) (.inl ENNReal.ofReal_ne_top)]

/-- **The Gaussian bound of the rank-one ball.** For standard Gaussian coefficients, the
rank-one operators `l.smulRight y` with `‖l‖ ≤ 1` and `‖y‖ ≤ 1` have family bound with output
moment `p` and input moment `q` equal to the type-two constant of `Y` at moment `p` times the
cotype-two constant of `X` at moment `q`. Thus the estimate `familyBound_le_tau_mul_cot` is
attained already on rank-one operators. -/
theorem familyBound_image2_smulRight_closedBall (hν : IsStandardGaussianLaw ν) :
    familyBound ν p q (Set.image2 (fun (l : StrongDual 𝕜 X) (y : Y) ↦ l.smulRight y)
      (Metric.closedBall 0 1) (Metric.closedBall 0 1)) =
      TypeCotype.tau Y ν 2 p * TypeCotype.cot X ν 2 q := by
  refine le_antisymm ((familyBound_mono ?_).trans familyBound_closedBall_le)
    (tau_mul_cot_le_familyBound_image2_smulRight hν)
  rintro _ ⟨l, hl, y, hy, rfl⟩
  rw [mem_closedBall_zero_iff] at hl hy ⊢
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans hy

/-- **The Gaussian bound of the operator ball.** For standard Gaussian coefficients, the closed
unit ball of operators `X →L[𝕜] Y` has family bound with output moment `p` and input moment `q`
equal to the type-two constant of `Y` at moment `p` times the cotype-two constant of `X` at
moment `q`. -/
theorem familyBound_closedBall (hν : IsStandardGaussianLaw ν) :
    familyBound ν p q (Metric.closedBall (0 : X →L[𝕜] Y) 1) =
      TypeCotype.tau Y ν 2 p * TypeCotype.cot X ν 2 q := by
  refine le_antisymm familyBound_closedBall_le
    ((tau_mul_cot_le_familyBound_image2_smulRight hν).trans (familyBound_mono ?_))
  rintro _ ⟨l, hl, y, hy, rfl⟩
  rw [mem_closedBall_zero_iff] at hl hy ⊢
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans hy

end TauCeti.RBounded
