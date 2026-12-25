/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Stein
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Independence.Centered

/-!
# Triangular truncation of double random sums in UMD spaces

For a square array `x : Fin k × Fin k → E`, the triangular truncation constant `Δₚ`
(`TauCeti.TypeCotype.maskConst E .lower ν p`) compares the double random sum
`∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` restricted to the lower triangle `j ≤ i`, including the diagonal,
with the full double sum, where the row coefficients `εᵢ` and the column coefficients `ε'ⱼ` are
independent with law `ν`. This file bounds `Δₚ` by the upper randomized UMD constant
`β⁺ₚ = TauCeti.UMD.betaRandom E true p` for every law `ν` invariant under negation with finite
`p`-th moment and every `1 ≤ p < ∞`, such as real signs, complex phases or standard Gaussians
(`TauCeti.TypeCotype.maskConst_lower_le_betaRandom`). Since `β⁺ₚ ≤ βₚ`
(`TauCeti.UMD.betaRandom_le_beta`), triangular truncation is bounded on every UMD space.

The bound is an instance of Stein's inequality. Because `ν` is invariant under negation, the row
coefficients can be multiplied by independent fair real signs
(`MeasureTheory.Measure.doubleNorm_eq_eLpNorm_rademacherELpNorm`). With the row coefficients
fixed, the `i`-th row `∑ j, ε'ⱼ • (εᵢ • x (i, j))` is a random sum in the column coefficients,
and its truncation to `j ≤ i` is its conditional expectation given `ε'₀, …, ε'ᵢ`, since the law `ν`
is centred (`ProbabilityTheory.iIndep.condExp_sum_eq_finsetSum_of_integral_eq_zero`). Stein's
inequality `TauCeti.UMD.RandomBound.rademacherELpNorm_le_of_isRelativeCondExp` bounds the
sign-randomized truncated rows (`TauCeti.UMD.RandomBound.rademacherELpNorm_sum_Iic_le`), and
integrating over the row coefficients gives the finite test
`TauCeti.UMD.RandomBound.doubleNorm_smul_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5, 7.5.9, p. 137.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, 4.2.23–4.2.24, pp. 298–300.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [CompleteSpace E] {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞} {C : ℝ≥0} {k : ℕ}

/-- **Stein's inequality for coordinate random sums.** Let the coordinates `ω₀, …, ω_{k-1}` be
independent with a centred law and finite `p`-th moment. Truncating the `i`-th random sum
`∑ j, ωⱼ • y (i, j)` to the indices `j ≤ i` costs at most an upper randomized UMD bound when the
`k` sums are randomized by independent fair real signs, for `1 ≤ p < ∞`. -/
theorem RandomBound.rademacherELpNorm_sum_Iic_le (h : RandomBound E true p C) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hν : MemLp id p ν) (h0 : ∫ z, z ∂ν = 0) (y : Fin k × Fin k → E) :
    rademacherELpNorm (fun i (ω : Fin k → 𝕜) ↦ ∑ j ∈ Finset.Iic i, ω j • y (i, j)) p
        (Measure.pi fun _ ↦ ν) ≤
      C * rademacherELpNorm (fun i (ω : Fin k → 𝕜) ↦ ∑ j, ω j • y (i, j)) p
        (Measure.pi fun _ ↦ ν) := by
  set P := Measure.pi fun _ : Fin k ↦ ν
  -- The filtration of the coordinates with index at most `n`.
  let F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin k → 𝕜)) :=
    { seq := fun n ↦ cylinderEvents {l : Fin k | l.val ≤ n}
      mono' := fun _ _ hab ↦ cylinderEvents_mono fun _ hl ↦ le_trans hl hab
      le' := fun _ ↦ cylinderEvents_le_pi }
  have hf (i : Fin k) : MemLp (fun ω : Fin k → 𝕜 ↦ ∑ j, ω j • y (i, j)) p P :=
    memLp_finsetSum _ fun j _ ↦
      (hν.comp_measurePreserving (measurePreserving_eval _ j)).smul (memLp_top_const (y (i, j)))
  have hstein := h.rademacherELpNorm_le_of_isRelativeCondExp hp hp_top hf
    (fun i ↦ ((hf i).integrable hp).isRelativeCondExp_condExp (m := F i.val) (hm := F.le i.val))
  refine le_of_eq_of_le (rademacherELpNorm_congr_ae _ _ _ fun i ↦ ?_) hstein
  -- Conditioning on the coordinates `ωₗ` with `l ≤ i` keeps exactly the terms with `j ≤ i`,
  -- because the coordinates are independent and centred.
  have hF : F i.val = ⨆ l ∈ Finset.Iic i,
      MeasurableSpace.comap (fun ω : Fin k → 𝕜 ↦ ω l) inferInstance := by
    simp only [F, cylinderEvents, Finset.mem_Iic, Fin.le_def, Set.mem_ofPred_eq]
    rfl
  have hindep :
      iIndep (fun l ↦ MeasurableSpace.comap (fun ω : Fin k → 𝕜 ↦ ω l) inferInstance) P :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_pi (μ := fun _ : Fin k ↦ ν) (X := fun _ z ↦ z) fun _ ↦ aemeasurable_id)
  have hmean (j : Fin k) : ∫ ω, ω j • y (i, j) ∂P = 0 := by
    have hj : ∫ ω, ω j ∂P = ∫ z, z ∂ν :=
      integral_comp_eval (μ := fun _ : Fin k ↦ ν) (i := j) (f := fun z : 𝕜 ↦ z)
        aestronglyMeasurable_id
    rw [integral_smul_const, hj, h0, zero_smul]
  have hcond := hindep.condExp_sum_eq_finsetSum_of_integral_eq_zero
    (Z := fun j ω ↦ ω j • y (i, j)) (fun l ↦ (measurable_pi_apply l).comap_le)
    (fun j ↦ (continuous_id.smul continuous_const).stronglyMeasurable.comp_measurable
      (comap_measurable fun ω : Fin k → 𝕜 ↦ ω j))
    (fun j ↦ (integrable_eval (μ := fun _ ↦ ν) (hν.integrable hp)).smul_const (y (i, j)))
    (Finset.Iic i) fun j _ ↦ hmean j
  rw [hF]
  simpa only [Finset.sum_fn] using hcond.symm

/-- **Stein's inequality for triangular truncation.** Let the row and column coefficients be
independent with a law `ν` invariant under negation and with finite `p`-th moment. Restricting the
double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` to its lower triangle `j ≤ i`, including the
diagonal, costs at most an upper randomized UMD bound of `E` at the exponent `1 ≤ p < ∞`. -/
theorem RandomBound.doubleNorm_smul_le [ν.IsNegInvariant] (h : RandomBound E true p C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hν : MemLp id p ν) (x : Fin k × Fin k → E)
    {a : Fin k × Fin k → 𝕜} (ha : TypeCotype.Mask.lower.Allowed a) :
    doubleNorm ν p (a • x) ≤ C * doubleNorm ν p x := by
  rw [doubleNorm_eq_eLpNorm_rademacherELpNorm, doubleNorm_eq_eLpNorm_rademacherELpNorm,
    ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp)]
  refine eLpNorm_mono_eNorm (aestronglyMeasurable_rademacherELpNorm_sum_mul_smul (a • x))
    fun ε ↦ ?_
  simp only [eNorm_eq_self]
  -- Fixing the row coefficients `ε`, the rows are coordinate random sums of the vectors
  -- `εᵢ • x (i, j)`, and the triangular mask truncates the `i`-th row to `j ≤ i`.
  have hrow : (fun i (ω : Fin k → 𝕜) ↦ ∑ j, (ε i * ω j) • x (i, j)) =
      fun i ω ↦ ∑ j, ω j • (ε i • x (i, j)) := by
    funext i ω
    simp only [mul_comm (ε i), mul_smul]
  have hlow : (fun i (ω : Fin k → 𝕜) ↦ ∑ j, (ε i * ω j) • (a • x) (i, j)) =
      fun i ω ↦ ∑ j ∈ Finset.Iic i, ω j • (ε i • x (i, j)) := by
    funext i ω
    rw [← Finset.filter_ge_eq_Iic, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply', TypeCotype.Mask.allowed_lower_iff.1 ha (i, j)]
    split_ifs <;> simp [mul_comm (ε i), mul_smul]
  rw [hrow, hlow]
  -- Being invariant under negation, `ν` is centred.
  have hmean : ∫ z, z ∂ν = 0 := integral_eq_zero_of_odd (.of_forall fun _ ↦ rfl)
  exact h.rademacherELpNorm_sum_Iic_le hp hp_top hν hmean fun ij ↦ ε ij.1 • x ij

end TauCeti.UMD

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [CompleteSpace E] {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- **Triangular truncation in UMD spaces.** For a coefficient law invariant under negation with
finite `p`-th moment, the triangular truncation constant `Δₚ` is at most the upper randomized UMD
constant `β⁺ₚ` of `E`, for `1 ≤ p < ∞`. -/
theorem maskConst_lower_le_betaRandom [ν.IsNegInvariant] (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hν : MemLp id p ν) : maskConst E .lower ν p ≤ UMD.betaRandom E true p := by
  rcases eq_or_ne (UMD.betaRandom E true p) ∞ with h | h
  · simp [h]
  refine maskConst_le_of_forall fun k x a ha ↦ ?_
  simpa only [ENNReal.coe_toNNReal h] using
    (UMD.randomBound_betaRandom_toNNReal h).doubleNorm_smul_le hp hp_top hν x ha

end TauCeti.TypeCotype
