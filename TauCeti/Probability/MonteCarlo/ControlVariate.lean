/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple

/-!
# Control variates: the optimal coefficients

A control variate estimate of `E Y` subtracts from `Y` a linear combination `∑ βⱼ Zⱼ` of
controls `Zⱼ` whose means are known, and adds those means back, so that its mean is still `E Y`.
Its variance is `Var(Y − ∑ βⱼ Zⱼ)`, which does not depend on the known means. This file finds the
coefficients `β` that make this variance least.

Write `Σ = obsCov P Z id` for the covariance matrix `(Cov(Zᵢ, Zⱼ))ᵢⱼ` of the controls and
`c = (Cov(Zⱼ, Y))ⱼ` for their covariances with `Y`. Then
`Var(Y − βᵀZ) = Var Y − 2 βᵀc + βᵀΣβ`, a convex quadratic in `β`. The system `Σβ = c` always has
a solution, and its solutions are exactly the minimizers; for positive definite `Σ` the unique
minimizer is `Σ⁻¹c` and the least variance is `Var Y − cᵀΣ⁻¹c`. With one control `Z` this reads
`Var Y − Cov(Y, Z)²/Var Z = (1 − ρ²) Var Y`, attained at `β = Cov(Y, Z)/Var Z`, and it holds also
when `Var Z = 0` through the convention `x / 0 = 0`.

These are the minimizations of simple kriging (`TauCeti.isBestAffinePredictor_iff_of_memLp`) with
the intercept removed: the variance is the mean squared error of the best intercept.

## Main results

* `TauCeti.variance_sub_sum_mul`: `Var(Y − βᵀZ) = Var Y − 2 βᵀc + βᵀΣβ`.
* `TauCeti.variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq`: completing the square around a
  solution `v` of `Σv = c`.
* `TauCeti.isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq`: for every solution `v` of `Σv = c`,
  the least variance is `Var Y − vᵀc`, attained at `v`.
* `TauCeti.isMinOn_variance_sub_sum_mul_iff`: `β` minimizes the variance if and only if `Σβ = c`.
* `TauCeti.isLeast_variance_sub_controls`, `TauCeti.variance_sub_sum_inv_mulVec_mul`: for
  positive definite `Σ`, the least variance is `Var Y − cᵀΣ⁻¹c`, attained at `β = Σ⁻¹c`.
* `TauCeti.isLeast_variance_sub_mul`, `TauCeti.variance_sub_covariance_div_variance_mul`: one
  control, with no hypothesis on `Var Z`.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 8 (Variance reduction),
  §8.9 (Control variates), (8.31) and (8.32), pp. 29–31; file `Ch-var-basic.pdf` at
  artowen.su.domains/mc.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Several

variable {ι : Type*} [Fintype ι] [IsFiniteMeasure P] {Y : Ω → ℝ} {Z : ι → Ω → ℝ}

/-- **The variance of a control variate combination** `Y − ∑ βⱼ Zⱼ` is the quadratic
`Var Y − 2 βᵀc + βᵀΣβ`, with `Σ = (Cov(Zᵢ, Zⱼ))ᵢⱼ` and `c = (Cov(Zⱼ, Y))ⱼ`. -/
theorem variance_sub_sum_mul (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P) (β : ι → ℝ) :
    Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P] =
      Var[Y; P] - 2 * (β ⬝ᵥ fun j ↦ cov[Z j, Y; P]) + β ⬝ᵥ (obsCov P Z id *ᵥ β) := by
  have hZβ : ∀ j, MemLp (fun ω ↦ β j * Z j ω) 2 P := fun j ↦ (hZ j).const_mul (β j)
  rw [variance_fun_sub hY (memLp_finsetSum _ fun j _ ↦ hZβ j),
    covariance_fun_sum_right hZβ hY, dotProduct_obsCov_mulVec (isSecondOrderField_iff.2 hZ)]
  simp [covariance_const_mul_left, covariance_comm Y, dotProduct]

/-- **Completing the square**: if `Σv = c`, then
`Var(Y − βᵀZ) = (Var Y − vᵀc) + (β − v)ᵀΣ(β − v)`. -/
theorem variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq (hY : MemLp Y 2 P)
    (hZ : ∀ j, MemLp (Z j) 2 P) {v : ι → ℝ}
    (hv : obsCov P Z id *ᵥ v = fun j ↦ cov[Z j, Y; P]) (β : ι → ℝ) :
    Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P] =
      (Var[Y; P] - v ⬝ᵥ fun j ↦ cov[Z j, Y; P]) + (β - v) ⬝ᵥ (obsCov P Z id *ᵥ (β - v)) := by
  -- `vᵀΣβ = (Σv)ᵀβ = cᵀβ`, by symmetry of `Σ`.
  have hvβ : v ⬝ᵥ (obsCov P Z id *ᵥ β) = β ⬝ᵥ fun j ↦ cov[Z j, Y; P] := by
    rw [dotProduct_mulVec, ← mulVec_transpose, obsCov_transpose, hv, dotProduct_comm]
  rw [variance_sub_sum_mul hY hZ, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hvβ,
    hv]
  ring

/-- At a solution `v` of `Σv = c`, the variance of `Y − vᵀZ` is `Var Y − vᵀc`. -/
theorem variance_sub_sum_mul_of_obsCov_mulVec_eq (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P)
    {v : ι → ℝ} (hv : obsCov P Z id *ᵥ v = fun j ↦ cov[Z j, Y; P]) :
    Var[fun ω ↦ Y ω - ∑ j, v j * Z j ω; P] = Var[Y; P] - v ⬝ᵥ fun j ↦ cov[Z j, Y; P] := by
  simp [variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq hY hZ hv]

/-- **Optimal control variate coefficients, any rank**: for every solution `v` of `Σv = c`, the
least value of `Var(Y − βᵀZ)` over `β` is `Var Y − vᵀc`, attained at `β = v`. Such a solution
always exists (`TauCeti.exists_obsCov_mulVec_eq_of_memLp`). -/
theorem isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq (hY : MemLp Y 2 P)
    (hZ : ∀ j, MemLp (Z j) 2 P) {v : ι → ℝ} (hv : obsCov P Z id *ᵥ v = fun j ↦ cov[Z j, Y; P]) :
    IsLeast (Set.range fun β : ι → ℝ ↦ Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P])
      (Var[Y; P] - v ⬝ᵥ fun j ↦ cov[Z j, Y; P]) := by
  refine ⟨⟨v, variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hv⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  dsimp only
  rw [variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq hY hZ hv β, le_add_iff_nonneg_right,
    dotProduct_obsCov_mulVec (isSecondOrderField_iff.2 hZ)]
  exact variance_nonneg _ _

/-- **The optimal control variate coefficients are the solutions of `Σβ = c`**: `β` minimizes
`Var(Y − βᵀZ)` if and only if `Σβ = c`, whatever the rank of `Σ`. -/
theorem isMinOn_variance_sub_sum_mul_iff (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P)
    (β : ι → ℝ) :
    IsMinOn (fun β : ι → ℝ ↦ Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P]) Set.univ β ↔
      obsCov P Z id *ᵥ β = fun j ↦ cov[Z j, Y; P] := by
  rw [isMinOn_univ_iff]
  refine ⟨fun h ↦ ?_, fun hβ β' ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_of_memLp hZ hY
    -- Comparing with the minimizer `v`, the excess `(β − v)ᵀΣ(β − v) ≥ 0` must vanish.
    have hle := h v
    rw [variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq hY hZ hv β,
      variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hv, add_le_iff_nonpos_right] at hle
    have hK := posSemidef_obsCov (isSecondOrderField_iff.2 hZ) id
    have hzero := hK.dotProduct_mulVec_zero_iff.1
      (by rw [star_trivial]; exact le_antisymm hle (hK.dotProduct_mulVec_nonneg (β - v)))
    rwa [mulVec_sub, sub_eq_zero, hv] at hzero
  · exact (variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hβ).trans_le
      ((isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hβ).2 ⟨β', rfl⟩)

variable [DecidableEq ι]

/-- At `β = Σ⁻¹c`, for a positive definite covariance matrix `Σ` of the controls, the variance of
`Y − βᵀZ` is `Var Y − cᵀΣ⁻¹c`. -/
theorem variance_sub_sum_inv_mulVec_mul (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P)
    (hK : (obsCov P Z id).PosDef) :
    Var[fun ω ↦ Y ω - ∑ j, ((obsCov P Z id)⁻¹ *ᵥ fun j ↦ cov[Z j, Y; P]) j * Z j ω; P] =
      Var[Y; P] - (fun j ↦ cov[Z j, Y; P]) ⬝ᵥ ((obsCov P Z id)⁻¹ *ᵥ fun j ↦ cov[Z j, Y; P]) := by
  rw [variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ, dotProduct_comm]
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK.isUnit), one_mulVec]

/-- **Optimal control variate coefficients** (Owen, (8.31) and (8.32)): if `Y` and the controls
`Zⱼ` are square integrable and their covariance matrix `Σ` is positive definite, the least value of
`Var(Y − βᵀZ)` over `β` is `Var Y − cᵀΣ⁻¹c`, attained at `β = Σ⁻¹c`
(`TauCeti.variance_sub_sum_inv_mulVec_mul`). Since `Σ` is invertible, `Σ⁻¹c` is the only
minimizer, by `TauCeti.isMinOn_variance_sub_sum_mul_iff`. -/
theorem isLeast_variance_sub_controls (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P)
    (hK : (obsCov P Z id).PosDef) :
    IsLeast (Set.range fun β : ι → ℝ ↦ Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P])
      (Var[Y; P] - (fun j ↦ cov[Z j, Y; P]) ⬝ᵥ ((obsCov P Z id)⁻¹ *ᵥ fun j ↦ cov[Z j, Y; P])) := by
  rw [dotProduct_comm]
  refine isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ ?_
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK.isUnit), one_mulVec]

end Several

section One

variable [IsFiniteMeasure P] {Y Z : Ω → ℝ}

/-- With one control `Z`, the coefficient `β = Cov(Y, Z)/Var Z` solves the normal equation
`Var Z · β = Cov(Z, Y)`, also when `Var Z = 0`, since the covariance then vanishes too. -/
private theorem obsCov_unit_mulVec_covariance_div (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    obsCov P (fun _ : Unit ↦ Z) id *ᵥ (fun _ ↦ cov[Y, Z; P] / Var[Z; P]) =
      fun _ ↦ cov[Z, Y; P] := by
  obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_of_memLp (fun _ : Unit ↦ hZ) hY
  have hv' := congrFun hv ()
  simp only [mulVec, dotProduct, obsCov_apply, Finset.univ_unique, Finset.sum_singleton,
    covariance_self hZ.aemeasurable] at hv'
  funext
  simp only [mulVec, dotProduct, obsCov_apply, Finset.univ_unique, Finset.sum_singleton,
    covariance_self hZ.aemeasurable, covariance_comm Y]
  rcases eq_or_ne Var[Z; P] 0 with h | h
  · rw [h, zero_mul] at hv'
    rw [← hv', h, zero_mul]
  · field_simp

/-- At `β = Cov(Y, Z)/Var Z` the variance of `Y − βZ` is `Var Y − Cov(Y, Z)²/Var Z`, for every
square-integrable control `Z`; when `Var Z = 0` both the coefficient and the correction are `0`. -/
theorem variance_sub_covariance_div_variance_mul (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    Var[fun ω ↦ Y ω - cov[Y, Z; P] / Var[Z; P] * Z ω; P] =
      Var[Y; P] - cov[Y, Z; P] ^ 2 / Var[Z; P] := by
  have h := variance_sub_sum_mul_of_obsCov_mulVec_eq hY (fun _ : Unit ↦ hZ)
    (obsCov_unit_mulVec_covariance_div hY hZ)
  simp only [Finset.univ_unique, Finset.sum_singleton, dotProduct] at h
  rw [h, covariance_comm Z]
  ring

/-- **The optimal single control variate**: the least value of `Var(Y − βZ)` over `β ∈ ℝ` is
`Var Y − Cov(Y, Z)²/Var Z`, the fraction `1 − ρ²` of `Var Y`, attained at `β = Cov(Y, Z)/Var Z`
(`TauCeti.variance_sub_covariance_div_variance_mul`). No hypothesis on `Var Z` is needed: when it
vanishes, the least variance is `Var Y`. -/
theorem isLeast_variance_sub_mul (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    IsLeast (Set.range fun β : ℝ ↦ Var[fun ω ↦ Y ω - β * Z ω; P])
      (Var[Y; P] - cov[Y, Z; P] ^ 2 / Var[Z; P]) := by
  refine ⟨⟨_, variance_sub_covariance_div_variance_mul hY hZ⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  have h := (isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq hY (fun _ : Unit ↦ hZ)
    (obsCov_unit_mulVec_covariance_div hY hZ)).2 ⟨fun _ ↦ β, rfl⟩
  simp only [Finset.univ_unique, Finset.sum_singleton, dotProduct] at h
  rw [covariance_comm Z] at h
  convert h using 1
  ring

end One

end TauCeti
