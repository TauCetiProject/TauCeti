/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw.Gaussian
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Gaussian sums with repeated vectors

For independent standard Gaussian coefficients `gᵢ`, a sum `∑ i, a i * g i` has the law of a
single coefficient multiplied by the Euclidean norm of `a`
(`MeasureTheory.Measure.IsStandardGaussianLaw.map_sum_mul_pi`). Sums over disjoint index sets are
independent. A Gaussian random sum in which vectors are repeated along a map `σ` therefore has the
random norm of the sum without repetitions, with weights the Euclidean norms of `a` on the fibers
of `σ` (`MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_smul_comp`).

For the projection `ι × κ → ι` all fibers have the same weight, so the random norm of the array
`a j • x i` is the Euclidean norm of `a` times the random norm of `x`
(`MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_prod_smul`). This identity compares the type
and cotype constants of two spaces through rank-one operator families.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.a, proof of 8.6.3, pp. 236–237.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Merging repeated vectors in a Gaussian sum.** For independent standard Gaussian
coefficients, the terms `a i • x (σ i)` with the same vector `x k` combine into one term, whose
weight is the Euclidean norm of `a` on the fiber of `σ` over `k`. The random norm is unchanged at
every moment. -/
theorem IsStandardGaussianLaw.lawNorm_smul_comp [DecidableEq κ] (hν : IsStandardGaussianLaw ν)
    (s : ℝ≥0∞) (σ : ι → κ) (a : ι → 𝕜) (x : κ → E) :
    lawNorm ν s (fun i ↦ a i • x (σ i)) =
      lawNorm ν s fun k ↦ (‖WithLp.toLp 2 fun i : {i // σ i = k} ↦ a i‖ : 𝕜) • x k := by
  have := hν.isProbabilityMeasure
  let c (k : κ) : 𝕜 := ‖WithLp.toLp 2 fun i : {i // σ i = k} ↦ a i‖
  let Φ (w : κ → 𝕜) : E := ∑ k, w k • x k
  have hΦ : Continuous Φ := by fun_prop
  -- The fiber sums and the rescaled coefficients have the same product law.
  have h₁ : MeasurePreserving (fun (z : ι → 𝕜) k ↦ ∑ i : {i // σ i = k}, a i * z i)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun k ↦ ν.map (c k * ·)) :=
    TauCeti.measurePreserving_pi_fiberwise σ (fun _ ↦ ν) (fun k ↦ ν.map (c k * ·))
      (g := fun k (v : {i // σ i = k} → 𝕜) ↦ ∑ i : {i // σ i = k}, a i * v i) fun k ↦
        ⟨by fun_prop, hν.map_sum_mul_pi fun i : {i // σ i = k} ↦ a i⟩
  have h₂ : MeasurePreserving (fun (w : κ → 𝕜) k ↦ c k * w k)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun k ↦ ν.map (c k * ·)) :=
    measurePreserving_pi _ _ fun k ↦ ⟨by fun_prop, rfl⟩
  calc
    _ = eLpNorm Φ s (Measure.pi fun k ↦ ν.map (c k * ·)) := by
      rw [lawNorm_def, ← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable h₁]
      congr 1
      ext z
      simp only [Φ, Function.comp_apply, Finset.sum_smul]
      rw [← Fintype.sum_fiberwise σ]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [i.property, smul_smul, mul_comm]
    _ = _ := by
      rw [lawNorm_def, ← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable h₂]
      congr 1
      ext w
      simp [Φ, c, smul_smul, mul_comm]

/-- For independent standard Gaussian coefficients indexed by `ι × κ`, the random norm of the
array `a j • x i` is the Euclidean norm of `a` times the random norm of `x`, at every moment. -/
theorem IsStandardGaussianLaw.lawNorm_prod_smul (hν : IsStandardGaussianLaw ν) (s : ℝ≥0∞)
    (x : ι → E) (a : κ → 𝕜) :
    lawNorm ν s (fun ij : ι × κ ↦ a ij.2 • x ij.1) =
      ENNReal.ofReal ‖WithLp.toLp 2 a‖ * lawNorm ν s x := by
  classical
  have hnorm (i : ι) : ‖WithLp.toLp 2 fun ij : {ij : ι × κ // ij.1 = i} ↦ a ij.val.2‖ =
      ‖WithLp.toLp 2 a‖ := by
    let e : {ij : ι × κ // ij.1 = i} ≃ κ :=
      ⟨fun ij ↦ ij.val.2, fun j ↦ ⟨(i, j), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl, fun _ ↦ rfl⟩
    simp only [PiLp.norm_eq_of_L2]
    exact congrArg _ (e.sum_comp fun j ↦ ‖a j‖ ^ 2)
  rw [hν.lawNorm_smul_comp s Prod.fst (fun ij ↦ a ij.2) x]
  simp only [hnorm, lawNorm_def, smul_comm _ (‖WithLp.toLp 2 a‖ : 𝕜), ← Finset.smul_sum]
  exact (eLpNorm_const_smul' (‖WithLp.toLp 2 a‖ : 𝕜) _ s _).trans (by simp)

end MeasureTheory.Measure
