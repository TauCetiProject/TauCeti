/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Norm.Double
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.Norm.Integral
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Diagonals, analysis and synthesis for arrays with product randomization

This file compares the random norm `MeasureTheory.Measure.lawNorm` of a finite tuple with the
double random norm `MeasureTheory.Measure.doubleNorm` of an array, for three operations: taking the
diagonal of an array, applying a tuple of operators to every vector of a tuple, and summing the
images of an array under a tuple of operators over its rows.

## Diagonals

Let `ν` be a unit probability law, that is, uniform signs over `ℝ` or uniform phases over `ℂ`.
A square array `x : ι × ι → E` randomized by the products `εᵢ ε'ⱼ` of two independent families
of coefficients has the double random norm `MeasureTheory.Measure.doubleNorm ν p x`. Passing to
the diagonal, randomized by a single family, is contractive for `1 ≤ p ≤ ∞`:

`lawNorm ν p (fun i ↦ x (i, i)) ≤ doubleNorm ν p x`

(`MeasureTheory.Measure.lawNorm_diag_le_doubleNorm`). It turns estimates for the array
`(i, j) ↦ Tᵢ xⱼ`, in which every operator meets every vector, into estimates for the diagonal
action `i ↦ Tᵢ xᵢ` of a family of operators.

For fixed column coefficients `w`, multiplying the `i`-th entry of the row tuple
`i ↦ ∑ j, wⱼ • x (i, j)` by the inverse unit `conj wᵢ` does not change its random norm. The mean
over `w` of the resulting tuple is the diagonal of `x`, and the random norm of a mean is at most
the mean of the random norms.

## Analysis and synthesis

Let `U i : X →L[𝕜] Y` be finitely many operators that randomize every vector boundedly,
`lawNorm ν p (fun i ↦ U i x) ≤ A * ‖x‖`. For every σ-finite coefficient law, the double random norm
of the array `(i, j) ↦ U i (x j)` is at most `A` times the random norm of `x`
(`MeasureTheory.Measure.doubleNorm_apply_le_mul_lawNorm`). For a unit probability law and `1 ≤ p`,
passing to the diagonal gives the same bound for the tuple `i ↦ U i (x i)`
(`MeasureTheory.Measure.lawNorm_apply_le_mul_lawNorm`).

Conversely, let `V i : W →L[𝕜] Z` be finitely many operators with `‖∑ i, a i • V i‖ ≤ B` whenever
all `‖a i‖ = 1`. For a sign-symmetric unimodular probability law and `1 ≤ p`, the random norm of
the column sums `j ↦ ∑ i, V i (y (i, j))` is at most `B` times the double random norm of `y`
(`MeasureTheory.Measure.lawNorm_sum_apply_le_mul_doubleNorm`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 8.4.5 and Proposition 8.4.6, pp. 214–216.
-/

public section

open MeasureTheory ProbabilityTheory UniformSpace
open scoped ENNReal ComplexConjugate

namespace MeasureTheory.Measure

section Analysis

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {p A : ℝ≥0∞}

/-- If the operators `U i` randomize every vector boundedly,
`lawNorm ν p (fun i ↦ U i x) ≤ A * ‖x‖`, then the array with entries `U i (x j)` has double random
norm at most `A` times the random norm of the vectors `x j`. This holds for every σ-finite
coefficient law and at every exponent. -/
theorem doubleNorm_apply_le_mul_lawNorm [SigmaFinite ν] {U : ι → X →L[𝕜] Y}
    (hU : ∀ x, lawNorm ν p (fun i ↦ U i x) ≤ A * ‖x‖ₑ) (x : κ → X) :
    doubleNorm ν p (fun ij : ι × κ ↦ U ij.1 (x ij.2)) ≤ A * lawNorm ν p x := by
  rw [doubleNorm_eq_eLpNorm_lawNorm_left, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_lawNorm_apply fun i ↦
    (by fun_prop : Continuous fun w : κ → 𝕜 ↦ ∑ j, w j • U i (x j)).stronglyMeasurable
    ).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  simpa only [eNorm_eq_self, _root_.map_sum, map_smul] using hU (∑ j, w j • x j)

end Analysis

section Diagonal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- **Diagonal projection.** For a unit probability law and `1 ≤ p ≤ ∞`, the random norm of the
diagonal of a square array is at most its double random norm with products of independent row
and column coefficients. -/
theorem lawNorm_diag_le_doubleNorm (hν : IsUnitLaw ν) (hp : 1 ≤ p) (x : ι × ι → E) :
    lawNorm ν p (fun i ↦ x (i, i)) ≤ doubleNorm ν p x := by
  classical
  let := NormedSpace.restrictScalars ℝ 𝕜 (Completion E)
  have : IsScalarTower ℝ 𝕜 (Completion E) := .restrictScalars ℝ 𝕜 (Completion E)
  set P := Measure.pi fun _ : ι ↦ ν
  -- Pass to the completion, where the mean recovers the diagonal.
  let L : E →ₗᵢ[𝕜] Completion E := Completion.toComplₗᵢ
  have hb : TauCeti.BiorthogonalAt (fun i (w : ι → 𝕜) ↦ w i) (fun i w ↦ w i) 2 P :=
    hν.biorthogonalAt_self
      (fun _ _ h ↦ (iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id).indepFun h)
      (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw) 2
  have hint (i j : ι) : Integrable (fun w : ι → 𝕜 ↦ (w j * conj (w i)) • L (x (i, j))) P :=
    ((hb.memLp_left j).integrable_mul (hb.memLp_right i).star).smul_const _
  have hexp (i : ι) (w : ι → 𝕜) : conj (w i) • L (∑ j, w j • x (i, j)) =
      ∑ j, (w j * conj (w i)) • L (x (i, j)) := by
    simp only [_root_.map_sum, _root_.map_smul, Finset.smul_sum, smul_smul, mul_comm]
  have hmean (i : ι) : ∫ w, conj (w i) • L (∑ j, w j • x (i, j)) ∂P = L (x (i, i)) := by
    simp only [hexp, integral_finsetSum _ fun j _ ↦ hint i j, integral_smul_const,
      hb.integral_mul_conj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hunit : ∀ᵐ w ∂P, ∀ i, ‖w i‖ = 1 := Measure.ae_pi_of_ae fun _ ↦ hν.ae_norm_eq_one
  have hmeas : AEStronglyMeasurable
      (fun w : ι → 𝕜 ↦ lawNorm ν p fun i ↦ ∑ j, w j • x (i, j)) P :=
    (measurable_lawNorm_apply fun i ↦
      (by fun_prop : Continuous fun w : ι → 𝕜 ↦ ∑ j, w j • x (i, j)).stronglyMeasurable
      ).aestronglyMeasurable
  calc
    lawNorm ν p (fun i ↦ x (i, i)) =
        lawNorm ν p (fun i ↦ ∫ w, conj (w i) • L (∑ j, w j • x (i, j)) ∂P) := by
      simp only [hmean, L.lawNorm_comp]
    _ ≤ ∫⁻ w, lawNorm ν p (fun i ↦ conj (w i) • L (∑ j, w j • x (i, j))) ∂P :=
      lawNorm_integral_le_lintegral_lawNorm hp fun i ↦ by
        simpa only [hexp] using integrable_finsetSum _ fun j _ ↦ hint i j
    _ = ∫⁻ w, lawNorm ν p (fun i ↦ ∑ j, w j • x (i, j)) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hunit] with w hw
      rw [← L.lawNorm_comp]
      exact lawNorm_smul_of_forall_norm_eq_one hν.symmetricLaw
        (a := fun i ↦ conj (w i)) (fun i ↦ by simp [hw i]) _
    _ ≤ doubleNorm ν p x := by
      rw [doubleNorm_eq_eLpNorm_lawNorm_left]
      simpa only [eLpNorm_one_eq_lintegral_eNorm hmeas, eNorm_eq_self] using
        eLpNorm_le_eLpNorm_of_exponent_le (μ := P)
          (f := fun w : ι → 𝕜 ↦ lawNorm ν p fun i ↦ ∑ j, w j • x (i, j)) hp

/-- **Diagonal extraction.** For a unit probability law and `1 ≤ p`, if the operators `U i`
randomize every vector boundedly, `lawNorm ν p (fun i ↦ U i x) ≤ A * ‖x‖`, then they satisfy the
finite test with constant `A`: `lawNorm ν p (fun i ↦ U i (x i)) ≤ A * lawNorm ν p x`. This holds at
every such exponent, including infinity. -/
theorem lawNorm_apply_le_mul_lawNorm {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (hν : IsUnitLaw ν) (hp : 1 ≤ p) {A : ℝ≥0∞}
    {U : ι → X →L[𝕜] Y} (hU : ∀ x, lawNorm ν p (fun i ↦ U i x) ≤ A * ‖x‖ₑ) (x : ι → X) :
    lawNorm ν p (fun i ↦ U i (x i)) ≤ A * lawNorm ν p x :=
  (lawNorm_diag_le_doubleNorm hν hp fun ij : ι × ι ↦ U ij.1 (x ij.2)).trans
    (doubleNorm_apply_le_mul_lawNorm hU x)

end Diagonal

section Synthesis

variable {𝕜 W Z ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [Fintype ι] [Fintype κ] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν] [ν.IsNegInvariant] {p B : ℝ≥0∞}

/-- **Synthesis.** If all combinations of the operators `V i` with coefficients of norm one have
norm at most `B`, then summing the images `V i (y (i, j))` of an array over its rows costs at most
`B`, from the double random norm of the array to the random norm of the column sums. This holds
for a sign-symmetric unimodular probability law and `1 ≤ p`, including infinity. -/
theorem lawNorm_sum_apply_le_mul_doubleNorm (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hp : 1 ≤ p)
    {V : ι → W →L[𝕜] Z} (hV : ∀ a : ι → 𝕜, (∀ i, ‖a i‖ = 1) → ‖∑ i, a i • V i‖ₑ ≤ B)
    (y : ι × κ → W) :
    lawNorm ν p (fun j ↦ ∑ i, V i (y (i, j))) ≤ B * doubleNorm ν p y := by
  rw [doubleNorm_eq_eLpNorm_lawNorm_left, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (by fun_prop : Continuous fun w : κ → 𝕜 ↦
    ∑ j, w j • ∑ i, V i (y (i, j))).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have hsum : ∑ j, w j • ∑ i, V i (y (i, j)) = ∑ i, V i (∑ j, w j • y (i, j)) := by
    simp only [Finset.smul_sum, _root_.map_sum, map_smul]
    exact Finset.sum_comm
  rw [hsum, eNorm_eq_self]
  exact enorm_sum_apply_le_mul_lawNorm hν hp hV _

end Synthesis

end MeasureTheory.Measure
