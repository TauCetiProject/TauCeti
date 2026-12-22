/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Isotropic.Basic
public import TauCeti.Analysis.PositiveDefinite.Wendland.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.PositiveDefinite.Function.Autocorrelation

/-!
# The triangular function is an isotropic correlation on the line only

The triangular function `t ↦ (1 - |t| / a)₊` with range `a > 0` is an isotropic correlation
function on the line and in no higher dimension: it lies in `Φ_d = TauCeti.isotropicClass d`
exactly for `d ≤ 1`.

On the line it is `a⁻¹` times the autocorrelation of the indicator of an interval of length `a`,
so it is positive definite. In the plane, take the `5 × 5` square grid with spacing `a / √2`. The
function is `1` at distance `0`, `1 - 1 / √2` between horizontal and vertical neighbours, and `0`
at every larger distance in the grid, since diagonal neighbours are at distance `a`. With the
product weights `w ⊗ w`, `w = (1, -2, 2, -2, 1)`, the quadratic form is
`196 - 672 (1 - 1 / √2) < 0`. The classes `Φ_d` decrease in `d`, so the planar case excludes
every `d ≥ 2`.

For `a = 1` the function agrees on `[0, ∞)` with the truncated power `(1 - t)₊`,
`TauCeti.wendlandTruncatedPower 1`.

## Main statements

* `TauCeti.isPositiveDefiniteSub_triangular`: `x ↦ (1 - |x| / a)₊` is positive definite on `ℝ`.
* `TauCeti.triangular_mem_isotropicClass_iff`: for `a > 0`, the triangular function lies in `Φ_d`
  exactly when `d ≤ 1`.
* `TauCeti.triangular_mem_isotropicClass`: it lies in `Φ_1` and not in `Φ_2`.
* `TauCeti.wendlandTruncatedPower_one_mem_isotropicClass_iff`: the same for `(1 - t)₊`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  pp. 30–31.
* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, pp. 63–64.

The planar counterexample follows `MSSS/RandomFields/Isotropic.lean`
(`MSSS.triangular_not_mem_isotropicClass_two`) of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

open MeasureTheory Set
open scoped ComplexOrder

namespace TauCeti

/-! ### The line -/

/-- The overlap of two intervals of length `a` with left end points `-x` and `-y`, written as an
integral of indicators, is `(a - |x - y|)₊`. -/
private theorem integral_indicator_Ico_mul (a x y : ℝ) :
    ∫ s, (Ico 0 a).indicator 1 (s + x) * (Ico 0 a).indicator (1 : ℝ → ℝ) (s + y) =
      max (a - |x - y|) 0 := by
  have h : (fun s ↦ (Ico 0 a).indicator 1 (s + x) * (Ico 0 a).indicator (1 : ℝ → ℝ) (s + y)) =
      (Ico (max (-x) (-y)) (min (a - x) (a - y))).indicator 1 := by
    rw [← Ico_inter_Ico, inter_indicator_one]
    ext s
    simp [indicator_apply, neg_le_iff_add_nonneg, lt_sub_iff_add_lt]
  rw [h, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico, min_sub_sub_left,
    max_neg_neg, ← max_sub_min_eq_abs, max_comm y x, min_comm y x]
  congr 1
  ring

/-- **The triangular function is positive definite on the line**: for `a ≥ 0`,
`x ↦ (1 - |x| / a)₊` is positive definite on `ℝ`. For `a = 0` it is the constant `1`. -/
theorem isPositiveDefiniteSub_triangular {a : ℝ} (ha : 0 ≤ a) :
    IsPositiveDefiniteSub fun x : ℝ ↦ ((max (1 - |x| / a) 0 : ℝ) : ℂ) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using isPositiveDefiniteSub_const (G := ℝ) zero_le_one
  have hf : MemLp ((Ico 0 a).indicator (1 : ℝ → ℝ)) 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_Ico_lt_top.ne)
  have h := hf.isPositiveDefiniteSub_convolution_neg.real_smul (inv_nonneg.2 ha.le)
  refine (congrArg IsPositiveDefiniteSub (funext fun x ↦ ?_)).mp h
  have hx := convolution_comp_neg_sub_eq_integral (μ := (volume : Measure ℝ))
    ((Ico 0 a).indicator 1) x 0
  rw [integral_indicator_Ico_mul, sub_zero] at hx
  rw [hx, Complex.real_smul, ← Complex.ofReal_mul, mul_max_of_nonneg _ _ (inv_nonneg.2 ha.le),
    mul_zero, mul_sub, inv_mul_cancel₀ ha.ne', div_eq_inv_mul]

/-! ### The plane -/

/-- Squared distance in the `5 × 5` integer grid. -/
private def gridSq (u v : Fin 5 × Fin 5) : ℕ :=
  ((u.1 : ℤ) - v.1).natAbs ^ 2 + ((u.2 : ℤ) - v.2).natAbs ^ 2

/-- The weights `w ⊗ w`, `w = (1, -2, 2, -2, 1)`, on the `5 × 5` grid. -/
private def gridWeight (u : Fin 5 × Fin 5) : ℤ :=
  ![1, -2, 2, -2, 1] u.1 * ![1, -2, 2, -2, 1] u.2

/-- The `5 × 5` grid in the plane with spacing `c`. -/
private noncomputable def gridPoint (c : ℝ) (u : Fin 5 × Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  c • !₂[(u.1 : ℝ), (u.2 : ℝ)]

private theorem norm_gridPoint_sub {c : ℝ} (hc : 0 ≤ c) (u v : Fin 5 × Fin 5) :
    ‖gridPoint c u - gridPoint c v‖ = c * √(gridSq u v) := by
  rw [gridPoint, gridPoint, ← smul_sub, norm_smul, Real.norm_of_nonneg hc, EuclideanSpace.norm_eq]
  simp [gridSq, Nat.cast_natAbs]

/-- The triangular function of range `a` on the grid of spacing `a / √2` vanishes beyond the
horizontal and vertical neighbours. -/
private theorem triangular_gridPoint {a : ℝ} (ha : 0 < a) (u v : Fin 5 × Fin 5) :
    max (1 - |‖gridPoint (a / √2) u - gridPoint (a / √2) v‖| / a) 0 =
      (if gridSq u v = 0 then 1 else 0) + (1 - 1 / √2) * (if gridSq u v = 1 then 1 else 0) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hq : |‖gridPoint (a / √2) u - gridPoint (a / √2) v‖| / a = √(gridSq u v) / √2 := by
    rw [abs_norm, norm_gridPoint_sub (by positivity)]
    field_simp
  rw [hq]
  obtain h | h | h : gridSq u v = 0 ∨ gridSq u v = 1 ∨ 2 ≤ gridSq u v := by omega
  · simp [h]
  · have : 1 / √2 ≤ 1 := (div_le_one h2).2 (Real.one_le_sqrt.2 one_le_two)
    simpa [h] using this
  · have : 1 ≤ √(gridSq u v) / √2 :=
      (one_le_div h2).2 (Real.sqrt_le_sqrt (by exact_mod_cast h))
    rw [max_eq_right (sub_nonpos.2 this), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- The diagonal terms of the quadratic form add up to `196`. -/
private theorem sum_gridWeight_zero : ∑ u, ∑ v, gridWeight u * gridWeight v *
    (if gridSq u v = 0 then 1 else 0) = 196 := by
  decide

/-- The neighbour terms of the quadratic form add up to `-672`. -/
private theorem sum_gridWeight_one : ∑ u, ∑ v, gridWeight u * gridWeight v *
    (if gridSq u v = 1 then 1 else 0) = -672 := by
  decide

private theorem triangular_notMem_isotropicClass_two {a : ℝ} (ha : 0 < a) :
    (fun t ↦ max (1 - |t| / a) 0) ∉ isotropicClass 2 := by
  intro h
  have hQ := (mem_isotropicClass.1 h).2.2.sum_nonneg (fun u ↦ ((gridWeight u : ℝ) : ℂ))
    (gridPoint (a / √2))
  simp only [triangular_gridPoint ha, Complex.conj_ofReal] at hQ
  have hR : (0 : ℝ) ≤ ∑ u, ∑ v, (gridWeight u : ℝ) * gridWeight v *
      ((if gridSq u v = 0 then 1 else 0) +
        (1 - 1 / √2) * (if gridSq u v = 1 then 1 else 0)) := by
    exact_mod_cast hQ
  have h0 := congrArg (Int.cast : ℤ → ℝ) sum_gridWeight_zero
  have h1 := congrArg (Int.cast : ℤ → ℝ) sum_gridWeight_one
  push_cast at h0 h1
  simp only [mul_add, Finset.sum_add_distrib, h0, mul_left_comm _ (1 - 1 / √2),
    ← Finset.mul_sum, h1] at hR
  have h24 : 24 / 17 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have : 1 / √2 < 17 / 24 := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-! ### The classes containing the triangular function -/

/-- **The triangular function is an isotropic correlation on the line only**: for `a > 0`,
`t ↦ (1 - |t| / a)₊` lies in `Φ_d` if and only if `d ≤ 1`. -/
theorem triangular_mem_isotropicClass_iff {a : ℝ} (ha : 0 < a) {d : ℕ} :
    (fun t ↦ max (1 - |t| / a) 0) ∈ isotropicClass d ↔ d ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isotropicClass_antitone h (mem_isotropicClass.2
    ⟨by fun_prop, by simp, ?_⟩)⟩
  · by_contra! hd
    exact triangular_notMem_isotropicClass_two ha (isotropicClass_antitone hd h)
  · convert (isPositiveDefiniteSub_triangular ha.le).comp_addMonoidHom
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.toAddMonoidHom using 5 with x
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- **The triangular function** `t ↦ (1 - |t| / a)₊`, `a > 0`, lies in `Φ_1` and not in `Φ_2`. -/
theorem triangular_mem_isotropicClass {a : ℝ} (ha : 0 < a) :
    (fun t ↦ max (1 - |t| / a) 0) ∈ isotropicClass 1 ∧
      (fun t ↦ max (1 - |t| / a) 0) ∉ isotropicClass 2 := by
  simp [triangular_mem_isotropicClass_iff ha]

/-- The truncated power `t ↦ (1 - t)₊` of exponent `1` lies in `Φ_d` if and only if `d ≤ 1`. -/
theorem wendlandTruncatedPower_one_mem_isotropicClass_iff {d : ℕ} :
    wendlandTruncatedPower 1 ∈ isotropicClass d ↔ d ≤ 1 := by
  rw [← triangular_mem_isotropicClass_iff one_pos]
  refine mem_isotropicClass_congr fun t ht ↦ ?_
  simp [wendlandTruncatedPower_def, abs_of_nonneg (mem_Ici.1 ht)]

end TauCeti
