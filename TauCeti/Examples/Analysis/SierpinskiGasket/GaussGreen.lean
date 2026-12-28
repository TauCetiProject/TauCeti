/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.GaussGreen
public import TauCeti.Examples.Analysis.SierpinskiGasket.LaplacianOne

/-!
# Worked checks of the Gauss–Green formula on the Sierpiński gasket

Let `K` be the gasket and `μ` its self-similar probability measure. For `u` continuous on `K` and
`v` with a Laplacian on `K`, the Gauss–Green formula reads
`lim E_m(u, v) = ∑ᵢ u(pᵢ) ∂ₙv(pᵢ) - ∫_K u Δv dμ`. This file checks its constants on two functions.

* *A harmonic function.* The one with corner values `1` at `pᵢ` and `0` at the other two has normal
  derivative `2` at `pᵢ` and `-1` at the others, and these values are attained at every level
  (`levelNetwork_laplacian_mulVec_cornerVertex_of_single`, `normalDerivative_of_single`).
* *The solution of `Δu = 1`* vanishing at the corners. Its normal derivatives are `1/3`
  (`normalDerivative_solution`), so its energy form with a function `f` of finite energy, continuous
  on `K`, is the mean of the corner values of `f` minus the integral of `f`
  (`energyFormLimit_solution`).

The second function also shows that both normalisations in the formula are forced.

* *The mass of the measure.* The invariance equation of `μ` is linear, so every multiple of `μ`
  satisfies it. But for `u = 1` and `v` the solution of `Δv = 1`, the formula holds for a measure
  `ν` exactly when `ν` gives `K` mass `1` (`tendsto_energyForm_one_solution_iff`). In particular it
  fails for `2μ` (`isSelfSimilarMeasure_two_smul_and_not_tendsto_energyForm_one_solution`).
* *The factor `3/2` in the Laplacian.* With another factor `c ≠ 0` in place of `3/2`, the equations
  `c 5^m ∑_(y ∼_m x) (f(y) - f(x)) = 1` at the vertices `x` of level `m` other than the corners are
  solved by the multiple `3/(2c)` of the solution (`mul_sum_neighbors_smul_solution_sub`). The sum
  of the normal derivatives of this function is the integral `1` of the right side only for
  `c = 3/2` (`sum_normalDerivative_smul_solution_eq_one_iff`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.2, Theorem 6.5, Lemma 6.8 and Proposition 7.3.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eq. (10) and Theorem 1.
-/

public section

noncomputable section

namespace TauCeti.Examples.SierpinskiGasketGaussGreen

open TauCeti SierpinskiGasket SierpinskiGasketLaplacianOne Filter MeasureTheory Topology
open scoped ENNReal Matrix

/-! ### Harmonic functions -/

/-- For the harmonic function with corner values `1` at `pᵢ` and `0` at the other two corners, the
level Laplacians `(5/3)^m ∑_(y ∼_m pⱼ) (f(pⱼ) - f(y))` at the corners are `2` at `pᵢ` and `-1` at
the others, at every level. -/
theorem levelNetwork_laplacian_mulVec_cornerVertex_of_single {f : Plane → ℝ} (hf : IsHarmonic f)
    {i : Fin 3} (hi : f ∘ corner = Pi.single i 1) (m : ℕ) (j : Fin 3) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) (cornerVertex m j) = if j = i then 2 else -1 := by
  have hb (k : Fin 3) : f (corner k) = if k = i then 1 else 0 := by
    simpa [Pi.single_apply] using congrFun hi k
  rw [hf.levelNetwork_laplacian_mulVec_cornerVertex, hb, hb, hb]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The harmonic function with corner values `1` at `pᵢ` and `0` at the other two corners has normal
derivative `2` at `pᵢ` and `-1` at the others. They sum to `0`. If the function is continuous on the
gasket, its Laplacian there is `0`, and the sum is the integral of the Laplacian. -/
theorem normalDerivative_of_single {f : Plane → ℝ} (hf : IsHarmonic f) {i : Fin 3}
    (hi : f ∘ corner = Pi.single i 1) (j : Fin 3) :
    normalDerivative f j = if j = i then 2 else -1 :=
  normalDerivative_eq_of_tendsto <| by
    simp only [levelNetwork_laplacian_mulVec_cornerVertex_of_single hf hi, tendsto_const_nhds]

/-! ### The solution of `Δu = 1` -/

/-- The solution of `Δu = 1` vanishing at the corners has normal derivative `1/3` at each corner. -/
@[simp]
theorem normalDerivative_solution (i : Fin 3) : normalDerivative solution i = 1 / 3 :=
  normalDerivative_eq_of_tendsto
    (tendsto_levelNetwork_laplacian_mulVec_solution_cornerVertex i)

variable {K : Set Plane} {μ : Measure Plane}

/-- The energy form of a function `f` of finite energy, continuous on the gasket, with the solution
of `Δu = 1` vanishing at the corners is the mean of the corner values of `f` minus its integral. For
`f` harmonic it is `0`. -/
theorem energyFormLimit_solution [IsProbabilityMeasure μ] (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (f : energyDomain)
    (hf : ContinuousOn (f : Plane → ℝ) K) :
    energyFormLimit f
        ⟨solution, mem_energyDomain.2 ((isLaplacianOn_solution hK).energyLimit_ne_top hK)⟩ =
      (∑ i, (f : Plane → ℝ) (corner i)) / 3 - ∫ x in K, (f : Plane → ℝ) x ∂μ := by
  simp [(isLaplacianOn_solution hK).energyFormLimit_eq hK hμ f hf, Finset.sum_mul, div_eq_mul_inv]

/-! ### The normalisation of the measure -/

/-- **The Gauss–Green formula determines the mass of the gasket.** For `u = 1` and `v` the solution
of `Δv = 1` vanishing at the corners, the level forms converge to the right side of the Gauss–Green
formula for a measure `ν` and a set `K`, in applications the gasket, exactly when `ν K = 1`. -/
theorem tendsto_energyForm_one_solution_iff {ν : Measure Plane} :
    Tendsto (fun m ↦ energyForm m 1 solution) atTop
      (𝓝 (∑ i, (1 : Plane → ℝ) (corner i) * normalDerivative solution i -
        ∫ x in K, (1 : Plane → ℝ) x * (1 : Plane → ℝ) x ∂ν)) ↔ ν.real K = 1 := by
  have h (m : ℕ) : energyForm m 1 solution = 0 := energyForm_const_left m 1 solution
  simp only [h, tendsto_const_nhds_iff, Pi.one_apply, one_mul, normalDerivative_solution,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul]
  constructor <;> intro hν <;> norm_num at hν ⊢ <;> linarith

/-- **The Gauss–Green formula needs a probability measure.** If `μ` is the self-similar probability
measure of the gasket, then `2μ` satisfies the same invariance equation, but the Gauss–Green formula
fails for it. -/
theorem isSelfSimilarMeasure_two_smul_and_not_tendsto_energyForm_one_solution
    [IsProbabilityMeasure μ] (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) :
    sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) ((2 : ℝ≥0∞) • μ) ∧
      ¬Tendsto (fun m ↦ energyForm m 1 solution) atTop
        (𝓝 (∑ i, (1 : Plane → ℝ) (corner i) * normalDerivative solution i -
          ∫ x in K, (1 : Plane → ℝ) x * (1 : Plane → ℝ) x ∂((2 : ℝ≥0∞) • μ))) := by
  refine ⟨hμ.smul 2, ?_⟩
  rw [tendsto_energyForm_one_solution_iff, measureReal_def, smul_apply,
    hK.measure_eq_one hμ]
  norm_num

/-! ### The normalisation of the Laplacian -/

/-- With a factor `c ≠ 0` in place of `3/2`, the level equations
`c 5^m ∑_(y ∼_m x) (f(y) - f(x)) = 1`, at the vertices `x` of level `m` other than the corners, are
solved by the multiple `3/(2c)` of the solution of `Δu = 1`. -/
theorem mul_sum_neighbors_smul_solution_sub {c : ℝ} (hc : c ≠ 0) {m : ℕ} {x : Plane}
    (hx : x ∈ vertices m) (hx₀ : x ∉ vertices 0) :
    c * 5 ^ m * ∑ y ∈ neighbors m x,
      (((3 / (2 * c)) • solution) y - ((3 / (2 * c)) • solution) x) = 1 := by
  rw [← mul_sum_neighbors_solution_sub hx hx₀]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
  field_simp

/-- **The factor `3/2` in the Laplacian is forced.** For `c ≠ 0`, the multiple `3/(2c)` of the
solution of `Δu = 1` solves the level equations with `c` in place of `3/2` at the vertices other
than the corners (`mul_sum_neighbors_smul_solution_sub`). The sum of its normal derivatives is `1`,
the integral of the right side over the gasket, exactly when `c = 3/2`. For `c = 0` the multiple is
the zero function, since `3/0 = 0` in Lean, and the equivalence still holds. -/
theorem sum_normalDerivative_smul_solution_eq_one_iff (c : ℝ) :
    ∑ i, normalDerivative ((3 / (2 * c)) • solution) i = 1 ↔ c = 3 / 2 := by
  have hK := sierpinskiIFS.isAttractor_attractor
  have h : ∑ i, normalDerivative ((3 / (2 * c)) • solution) i = 3 / 2 / c := by
    simp [(isLaplacianOn_solution hK).normalDerivative_const_smul hK]
    ring
  rw [h]
  rcases eq_or_ne c 0 with rfl | hc
  · norm_num
  · rw [div_eq_one_iff_eq hc, eq_comm]

end TauCeti.Examples.SierpinskiGasketGaussGreen
