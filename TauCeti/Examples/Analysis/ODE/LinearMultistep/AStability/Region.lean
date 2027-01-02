/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.AStability.BDF
public import TauCeti.Examples.Analysis.ODE.LinearMultistep.GStability

/-!
# Examples: regions of absolute stability

The regions of absolute stability of the simplest linear multistep methods.

* **Explicit Euler:** the open disc of radius `1` about `-1`. It does not contain `-2`, where the
  root of `ρ - μ σ` is `-1`.
* **Implicit Euler**, which is `bdf 1`: the complement of the closed disc of radius `1` about `1`.
* **The trapezoidal rule:** the open left half-plane.
* **The two-step backward differentiation formula:** the complement of the image of the closed unit
  disc under `w ↦ 3/2 - 2 w + w ^ 2 / 2`.
* **The three-step backward differentiation formula:** the complement of the image of the closed
  unit disc under `w ↦ 11/6 - 3 w + 3/2 w ^ 2 - w ^ 3 / 3`. It contains the half-plane
  `re μ < -1/12`. This bound is sharp: `μ = -1/12 + (3 √3 / 4) i` is not in the region, because
  `exp (i π / 3)` is a root of `ρ - μ σ`. So the formula is not A-stable, as
  `TauCeti.isAStable_bdf_iff` says.

The region `TauCeti.ButcherTableau.stabilityRegion` of a Runge–Kutta method is defined by
`‖R(μ)‖ ≤ 1`, not by a strict inequality. So the region of the explicit Euler method there is the
closed disc, which contains `-2`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 5, Definitions 9–11.
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959v1, 2024,
  Section 6.5.
-/

public section

namespace TauCeti.Examples.LinearMultistepMethod

open TauCeti TauCeti.LinearMultistepMethod Metric

/-! ### One-step methods -/

/-- The region of absolute stability of the explicit Euler method is the open disc of radius `1`
about `-1`. -/
theorem stabilityRegion_explicitEuler : explicitEuler.stabilityRegion = ball (-1) 1 := by
  ext μ
  rw [mem_stabilityRegion_iff, mem_ball, dist_eq_norm, sub_neg_eq_add]
  have hz (z : ℂ) : -1 + z = μ ↔ z = μ + 1 := by
    constructor <;> intro h <;> linear_combination h
  simp [aeval_rho, aeval_sigma, Fin.sum_univ_two, hz]

-- The point `-2` lies on the boundary circle, so it is not in the region.
example : (-2 : ℂ) ∉ explicitEuler.stabilityRegion := by
  rw [stabilityRegion_explicitEuler, mem_ball, dist_eq_norm]
  norm_num

/-- The region of absolute stability of the implicit Euler method `bdf 1` is the complement of the
closed disc of radius `1` about `1`. -/
theorem stabilityRegion_bdf_one : (bdf 1).stabilityRegion = {μ : ℂ | 1 < ‖μ - 1‖} := by
  have hf : (fun w : ℂ ↦ ∑ j : Fin 2, ((bdf 1).α j : ℂ) * w ^ (1 - (j : ℕ))) = fun w ↦ 1 - w := by
    ext w
    simp [bdf_one, Fin.sum_univ_two]
    ring
  rw [stabilityRegion_bdf, hf]
  ext μ
  simp only [Set.mem_compl_iff, Set.mem_image, mem_closedBall_zero_iff, Set.mem_ofPred_eq,
    ← not_le, not_iff_not]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · exact fun h ↦ ⟨1 - μ, by rwa [norm_sub_rev], by simp⟩

/-- The region of absolute stability of the trapezoidal rule is the open left half-plane. -/
theorem stabilityRegion_trapezoid : trapezoid.stabilityRegion = {μ : ℂ | μ.re < 0} := by
  refine Set.ext fun μ ↦ ⟨fun hμ ↦ ?_, (isAStable_iff _).1 trapezoid_isAStable μ⟩
  rw [Set.mem_ofPred_eq, ← not_le]
  intro hre
  have hne : 2 + μ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  -- the reciprocal root `w = (2 - μ) / (2 + μ)` lies in the closed unit disc
  refine (mem_stabilityRegion_iff_forall_sum_ne_zero _).1 hμ ((2 - μ) / (2 + μ)) ?_ ?_
  · rw [norm_div, div_le_one (norm_pos_iff.2 hne), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    nlinarith
  · simp [Fin.sum_univ_two]
    field_simp
    ring

/-! ### Backward differentiation formulas -/

/-- The region of absolute stability of the two-step backward differentiation formula is the
complement of the image of the closed unit disc under `w ↦ 3/2 - 2 w + w ^ 2 / 2`. -/
theorem stabilityRegion_bdf_two :
    (bdf 2).stabilityRegion =
      ((fun w : ℂ ↦ 3 / 2 - 2 * w + w ^ 2 / 2) '' closedBall 0 1)ᶜ := by
  rw [stabilityRegion_bdf]
  congr 2
  ext w
  simp [bdf_two, Fin.sum_univ_three]
  ring

/-- The region of absolute stability of the three-step backward differentiation formula is the
complement of the image of the closed unit disc under `w ↦ 11/6 - 3 w + 3/2 w ^ 2 - w ^ 3 / 3`. -/
theorem stabilityRegion_bdf_three :
    (bdf 3).stabilityRegion =
      ((fun w : ℂ ↦ 11 / 6 - 3 * w + 3 / 2 * w ^ 2 - w ^ 3 / 3) '' closedBall 0 1)ᶜ := by
  -- the coefficients are determined by exactness on `1`, `X`, `X ^ 2` and `X ^ 3`
  have h (n : ℕ) (hn : n ≤ 3) := sum_bdf_α_mul_eval (k := 3) (P := Polynomial.X ^ n)
    ((Polynomial.natDegree_X_pow_le n).trans hn)
  have h₀ := h 0 (by norm_num)
  have h₁ := h 1 (by norm_num)
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 le_rfl
  simp [Fin.sum_univ_four] at h₀ h₁ h₂ h₃
  have e₀ : (bdf 3).α 0 = -1 / 3 := by linarith
  have e₁ : (bdf 3).α 1 = 3 / 2 := by linarith
  have e₂ : (bdf 3).α 2 = -3 := by linarith
  have e₃ : (bdf 3).α 3 = 11 / 6 := by linarith
  rw [stabilityRegion_bdf]
  congr 2
  ext w
  simp [Fin.sum_univ_four, e₀, e₁, e₂, e₃]
  ring

/-- The region of absolute stability of the three-step backward differentiation formula contains the
half-plane `re μ < -1/12`. -/
theorem mem_stabilityRegion_bdf_three_of_re_lt {μ : ℂ} (hμ : μ.re < -1 / 12) :
    μ ∈ (bdf 3).stabilityRegion := by
  rw [stabilityRegion_bdf_three]
  rintro ⟨w, hw, rfl⟩
  have hw' : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw)
  have hx : w.re ≤ 1 := (Complex.re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
  have hre : (11 / 6 - 3 * w + 3 / 2 * w ^ 2 - w ^ 3 / 3).re =
      -1 / 12 + (1 - 2 * w.re) ^ 2 * (5 - 4 * w.re) / 12 +
        (1 - (w.re * w.re + w.im * w.im)) * (3 / 2 - w.re) := by
    simp [pow_succ]
    ring
  have h₁ : 0 ≤ (1 - 2 * w.re) ^ 2 * (5 - 4 * w.re) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h₂ : 0 ≤ (1 - (w.re * w.re + w.im * w.im)) * (3 / 2 - w.re) :=
    mul_nonneg (by linarith) (by linarith)
  simp only [hre] at hμ
  linarith

/-- The point `-1/12 + (3 √3 / 4) i` is not in the region of absolute stability of the three-step
backward differentiation formula, so the bound `-1/12` in
`mem_stabilityRegion_bdf_three_of_re_lt` is sharp. -/
theorem notMem_stabilityRegion_bdf_three :
    (⟨-1 / 12, 3 * √3 / 4⟩ : ℂ) ∉ (bdf 3).stabilityRegion := by
  rw [stabilityRegion_bdf_three, Set.notMem_compl_iff]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  -- the image of `w = exp (-i π / 3)`
  refine ⟨⟨1 / 2, -√3 / 2⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    linarith
  · apply Complex.ext
    · simp [pow_succ]
      linarith
    · simp [pow_succ]
      linear_combination -√3 / 24 * h3

end TauCeti.Examples.LinearMultistepMethod
