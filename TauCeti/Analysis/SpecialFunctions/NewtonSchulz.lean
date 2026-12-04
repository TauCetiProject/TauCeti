/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Dynamics.FixedPoints.Topology

/-!
# Scalar dynamics of the cubic and quintic Newton–Schulz iterations

An odd polynomial iteration of Newton–Schulz type replaces a linear map `X` by
`∑ⱼ cⱼ X (X† X)ʲ`. If `X = U D V†` with `U`, `V` fixed and `D` real diagonal (initially a singular
value decomposition), the new map is `U D' V†`, where `D'` applies the odd real polynomial
`oddScalar c t = ∑ⱼ cⱼ t^(2j+1)` to each signed diagonal coefficient of `D`; the singular values
of the new map are the absolute values of these coefficients. So whether the iteration converges
to the polar factor `U V†` is a question about the orbits of `oddScalar c` starting at the
singular values of `X`. This file answers it for the two classical iterations.

* The **cubic** Newton–Schulz map `g(t) = (3t - t³)/2`, with coefficients `cubicCoeffs`. Its
  defect from `1` factors as `1 - g(t) = (1 - t)² (2 + t) / 2`. Every orbit starting in
  `(0, √3)` converges to `1`; on `(0, 1]` the orbit is nondecreasing, and `(1, √3)` is mapped
  into `(0, 1)`. Writing `eₖ = 1 - g^[k] s`, the error satisfies `eₖ₊₁ = eₖ² (3 - eₖ) / 2`, so
  the convergence is quadratic: the errors satisfy `0 ≤ eₖ₊₁ ≤ (3/2) eₖ²` for `s ∈ [0, 1]`, and
  they tend to `0` for `s ∈ (0, 1]`; the orbit from `0` stays at `0`. The endpoint
  `√3` is mapped to `0`, which is fixed.
* The **quintic** Newton–Schulz map `q(t) = (15t - 10t³ + 3t⁵)/8`, with coefficients
  `quinticCoeffs`. Here `1 - q(t) = (1 - t)³ (3t² + 9t + 8) / 8` and
  `q'(t) = 15 (1 - t²)² / 8`, so `q` is tangent to `1` to second order at `1`. Every orbit
  starting in `(0, 1]` converges to `1` nondecreasingly, and `0 ≤ 1 - q(t) ≤ (5/2) (1 - t)³`
  on `[0, 1]`.

The cubic convergence statement on invertible matrices is in Bernstein–Newhouse; the error
recursion, the boundary behaviour and the quintic statements are elementary.

## Main definitions

* `TauCeti.oddScalar c`: the odd polynomial `t ↦ ∑ⱼ cⱼ t^(2j+1)`.
* `TauCeti.cubicCoeffs`, `TauCeti.quinticCoeffs`: the coefficients `(3/2, -1/2)` and
  `(15/8, -5/4, 3/8)` of the cubic and quintic Newton–Schulz maps.

## Main statements

* `TauCeti.tendsto_cubic_iterate`: the cubic orbit of every `s ∈ (0, √3)` converges to `1`.
* `TauCeti.one_sub_cubic_iterate_succ_le`: the quadratic error bound `0 ≤ eₖ₊₁ ≤ (3/2) eₖ²` of
  the cubic for `s ∈ [0, 1]`.
* `TauCeti.tendsto_quintic_iterate`: the quintic orbit of every `s ∈ (0, 1]` converges to `1`.
* `TauCeti.one_sub_oddScalar_quinticCoeffs_le`: the bound `1 - q(t) ≤ (5/2) (1 - t)³`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Appendix A, Equation (36).
-/

public section

open Filter Set Topology

namespace TauCeti

/-! ### Odd polynomials -/

/-- The odd real polynomial `t ↦ ∑ⱼ cⱼ t^(2j+1)` with coefficients `c₀, …, cₙ₋₁`. An odd
polynomial iteration of Newton–Schulz type applies it to every signed diagonal coefficient in a
fixed singular-vector representation; the singular values are the absolute values of these. -/
noncomputable def oddScalar {n : ℕ} (c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * t ^ (2 * (j : ℕ) + 1)

/-- The defining formula of `oddScalar`. -/
theorem oddScalar_def {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    oddScalar c t = ∑ j, c j * t ^ (2 * (j : ℕ) + 1) :=
  (rfl)

/-- An odd polynomial vanishes at `0`. -/
@[simp]
theorem oddScalar_zero {n : ℕ} (c : Fin n → ℝ) : oddScalar c 0 = 0 := by
  simp [oddScalar_def]

/-- An odd polynomial is an odd function. -/
@[simp]
theorem oddScalar_neg {n : ℕ} (c : Fin n → ℝ) (t : ℝ) : oddScalar c (-t) = -oddScalar c t := by
  simp [oddScalar_def, Odd.neg_pow (odd_two_mul_add_one _), ← Finset.sum_neg_distrib]

/-- An odd polynomial is continuous. -/
@[fun_prop]
theorem continuous_oddScalar {n : ℕ} (c : Fin n → ℝ) : Continuous (oddScalar c) := by
  unfold oddScalar
  fun_prop

/-- The coefficients `(3/2, -1/2)` of the cubic Newton–Schulz map `g(t) = (3t - t³)/2`. -/
noncomputable def cubicCoeffs : Fin 2 → ℝ := ![3 / 2, -1 / 2]

/-- The coefficients `(15/8, -5/4, 3/8)` of the quintic Newton–Schulz map
`q(t) = (15t - 10t³ + 3t⁵)/8`. -/
noncomputable def quinticCoeffs : Fin 3 → ℝ := ![15 / 8, -5 / 4, 3 / 8]

/-- The defining value of `cubicCoeffs`. -/
theorem cubicCoeffs_def : cubicCoeffs = ![3 / 2, -1 / 2] :=
  (rfl)

/-- The defining value of `quinticCoeffs`. -/
theorem quinticCoeffs_def : quinticCoeffs = ![15 / 8, -5 / 4, 3 / 8] :=
  (rfl)

/-- The cubic Newton–Schulz map is `g(t) = (3t - t³)/2`. -/
@[simp]
theorem oddScalar_cubicCoeffs (t : ℝ) : oddScalar cubicCoeffs t = (3 * t - t ^ 3) / 2 := by
  simp [oddScalar_def, cubicCoeffs_def, Fin.sum_univ_two]
  ring

/-- The quintic Newton–Schulz map is `q(t) = (15t - 10t³ + 3t⁵)/8`. -/
@[simp]
theorem oddScalar_quinticCoeffs (t : ℝ) :
    oddScalar quinticCoeffs t = (15 * t - 10 * t ^ 3 + 3 * t ^ 5) / 8 := by
  simp [oddScalar_def, quinticCoeffs_def, Fin.sum_univ_three]
  ring

/-! ### The cubic Newton–Schulz map -/

/-- The defect of the cubic Newton–Schulz map from `1` vanishes to second order at `1`. -/
theorem one_sub_oddScalar_cubicCoeffs (t : ℝ) :
    1 - oddScalar cubicCoeffs t = (1 - t) ^ 2 * (2 + t) / 2 := by
  rw [oddScalar_cubicCoeffs]
  ring

/-- The cubic Newton–Schulz map moves no point of `[0, 1]` down. -/
theorem le_oddScalar_cubicCoeffs {t : ℝ} (ht : t ∈ Icc 0 1) : t ≤ oddScalar cubicCoeffs t := by
  rw [oddScalar_cubicCoeffs]
  nlinarith [mul_nonneg ht.1 (mul_nonneg (sub_nonneg.2 ht.2) (by linarith [ht.1] : 0 ≤ 1 + t))]

/-- The cubic Newton–Schulz map preserves `[0, 1]`. -/
theorem mapsTo_oddScalar_cubicCoeffs_Icc :
    MapsTo (oddScalar cubicCoeffs) (Icc 0 1) (Icc 0 1) := fun t ht ↦ by
  refine ⟨ht.1.trans (le_oddScalar_cubicCoeffs ht), ?_⟩
  have := one_sub_oddScalar_cubicCoeffs t
  nlinarith [mul_nonneg (sq_nonneg (1 - t)) (by linarith [ht.1] : 0 ≤ 2 + t)]

/-- The cubic Newton–Schulz map sends `(1, √3)` into `(0, 1)`. -/
theorem mapsTo_oddScalar_cubicCoeffs_Ioo :
    MapsTo (oddScalar cubicCoeffs) (Ioo 1 √3) (Ioo 0 1) := fun t ht ↦ by
  have h3 : t ^ 2 < 3 := (Real.lt_sqrt (by linarith [ht.1])).1 ht.2
  have h1 := one_sub_oddScalar_cubicCoeffs t
  rw [oddScalar_cubicCoeffs] at h1 ⊢
  constructor
  · nlinarith [mul_pos (by linarith [ht.1] : (0 : ℝ) < t) (by linarith : (0 : ℝ) < 3 - t ^ 2)]
  · nlinarith [mul_pos (pow_pos (by linarith [ht.1] : (0 : ℝ) < t - 1) 2)
      (by linarith [ht.1] : (0 : ℝ) < 2 + t)]

/-- The cubic Newton–Schulz map sends `√3` to `0`. -/
theorem oddScalar_cubicCoeffs_sqrt_three : oddScalar cubicCoeffs √3 = 0 := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [oddScalar_cubicCoeffs, pow_succ, h]
  ring

/-- The cubic orbit from `√3` is `√3, 0, 0, …`. -/
theorem cubic_iterate_succ_sqrt_three (k : ℕ) : (oddScalar cubicCoeffs)^[k + 1] √3 = 0 := by
  rw [Function.iterate_succ_apply, oddScalar_cubicCoeffs_sqrt_three]
  exact Function.iterate_fixed (oddScalar_zero _) k

/-- The cubic orbit of every point of `[0, 1]` is nondecreasing. -/
theorem monotone_cubic_iterate {s : ℝ} (hs : s ∈ Icc 0 1) :
    Monotone fun k ↦ (oddScalar cubicCoeffs)^[k] s :=
  mapsTo_oddScalar_cubicCoeffs_Icc.monotone_iterate_of_le_map
    (fun _ ↦ le_oddScalar_cubicCoeffs) hs

/-- The error recursion of the cubic Newton–Schulz iteration: with `eₖ = 1 - g^[k] s`,
`eₖ₊₁ = eₖ² (3 - eₖ) / 2`. -/
theorem one_sub_cubic_iterate_succ (s : ℝ) (k : ℕ) :
    1 - (oddScalar cubicCoeffs)^[k + 1] s =
      (1 - (oddScalar cubicCoeffs)^[k] s) ^ 2 * (3 - (1 - (oddScalar cubicCoeffs)^[k] s)) / 2 := by
  rw [Function.iterate_succ_apply', one_sub_oddScalar_cubicCoeffs]
  ring

/-- For `t ≤ 1` the defect of the cubic Newton–Schulz map from `1` is at most `3/2` times the
square of the defect of its argument. -/
theorem one_sub_oddScalar_cubicCoeffs_le {t : ℝ} (ht : t ≤ 1) :
    1 - oddScalar cubicCoeffs t ≤ 3 / 2 * (1 - t) ^ 2 := by
  rw [one_sub_oddScalar_cubicCoeffs]
  nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 ht)]

/-- The quadratic error bound of the cubic Newton–Schulz iteration on `[0, 1]`: for `s ∈ [0, 1]`
the errors `eₖ = 1 - g^[k] s` satisfy `0 ≤ eₖ₊₁ ≤ (3/2) eₖ²`. Together with
`TauCeti.tendsto_cubic_iterate`, this gives quadratic convergence to `1` for `s ∈ (0, 1]`; the
orbit from the fixed point `0` does not converge to `1`. -/
theorem one_sub_cubic_iterate_succ_le {s : ℝ} (hs : s ∈ Icc 0 1) (k : ℕ) :
    0 ≤ 1 - (oddScalar cubicCoeffs)^[k + 1] s ∧
      1 - (oddScalar cubicCoeffs)^[k + 1] s ≤ 3 / 2 * (1 - (oddScalar cubicCoeffs)^[k] s) ^ 2 := by
  refine ⟨sub_nonneg.2 (mapsTo_oddScalar_cubicCoeffs_Icc.iterate (k + 1) hs).2, ?_⟩
  rw [Function.iterate_succ_apply']
  exact one_sub_oddScalar_cubicCoeffs_le (mapsTo_oddScalar_cubicCoeffs_Icc.iterate k hs).2

/-- **Convergence of the cubic Newton–Schulz iteration.** The orbit of every `s ∈ (0, √3)` under
`g(t) = (3t - t³)/2` converges to `1`. -/
theorem tendsto_cubic_iterate {s : ℝ} (hs : s ∈ Ioo 0 √3) :
    Tendsto (fun k ↦ (oddScalar cubicCoeffs)^[k] s) atTop (𝓝 1) := by
  have key {s : ℝ} (hs : s ∈ Ioc 0 1) :
      Tendsto (fun k ↦ (oddScalar cubicCoeffs)^[k] s) atTop (𝓝 1) := by
    refine mapsTo_oddScalar_cubicCoeffs_Icc.tendsto_iterate_of_le_map_of_mem_Ioc
      (fun _ ↦ le_oddScalar_cubicCoeffs) (continuous_oddScalar _).continuousOn
      (fun t ht hfix ↦ ?_) hs
    rw [oddScalar_cubicCoeffs] at hfix
    nlinarith [mul_pos ht.1 (mul_pos ht.1 ht.1), mul_nonneg ht.1.le (sub_nonneg.2 ht.2)]
  rcases le_or_gt s 1 with h | h
  · exact key ⟨hs.1, h⟩
  · have hmem := mapsTo_oddScalar_cubicCoeffs_Ioo ⟨h, hs.2⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Function.iterate_succ_apply] using key ⟨hmem.1, hmem.2.le⟩

/-! ### The quintic Newton–Schulz map -/

/-- The defect of the quintic Newton–Schulz map from `1` vanishes to third order at `1`. -/
theorem one_sub_oddScalar_quinticCoeffs (t : ℝ) :
    1 - oddScalar quinticCoeffs t = (1 - t) ^ 3 * (3 * t ^ 2 + 9 * t + 8) / 8 := by
  rw [oddScalar_quinticCoeffs]
  ring

/-- The derivative of the quintic Newton–Schulz map is `15 (1 - t²)² / 8`. -/
theorem hasDerivAt_oddScalar_quinticCoeffs (t : ℝ) :
    HasDerivAt (oddScalar quinticCoeffs) (15 * (1 - t ^ 2) ^ 2 / 8) t := by
  have hq : oddScalar quinticCoeffs = fun t ↦ (15 * t - 10 * t ^ 3 + 3 * t ^ 5) / 8 :=
    funext oddScalar_quinticCoeffs
  rw [hq]
  convert HasDerivAt.div_const (HasDerivAt.add (HasDerivAt.sub ((hasDerivAt_id' t).const_mul 15)
    ((hasDerivAt_pow 3 t).const_mul 10)) ((hasDerivAt_pow 5 t).const_mul 3)) 8 using 1
  simp only [Nat.add_one_sub_one]
  ring

/-- The displacement `q(t) - t` of the quintic Newton–Schulz map factors as
`t (1 - t) (1 + t) (7 - 3t²) / 8`. -/
theorem oddScalar_quinticCoeffs_sub_self (t : ℝ) :
    oddScalar quinticCoeffs t - t = t * (1 - t) * (1 + t) * (7 - 3 * t ^ 2) / 8 := by
  rw [oddScalar_quinticCoeffs]
  ring

/-- The quintic Newton–Schulz map moves every point of `(0, 1)` strictly up. -/
theorem lt_oddScalar_quinticCoeffs {t : ℝ} (ht : t ∈ Ioo 0 1) :
    t < oddScalar quinticCoeffs t := by
  have h := oddScalar_quinticCoeffs_sub_self t
  have : 0 < t * (1 - t) * (1 + t) * (7 - 3 * t ^ 2) :=
    mul_pos (mul_pos (mul_pos ht.1 (sub_pos.2 ht.2)) (by linarith [ht.1]))
      (by nlinarith [ht.1, ht.2])
  linarith

/-- The quintic Newton–Schulz map moves no point of `[0, 1]` down. -/
theorem le_oddScalar_quinticCoeffs {t : ℝ} (ht : t ∈ Icc 0 1) :
    t ≤ oddScalar quinticCoeffs t := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · norm_num
  exact (lt_oddScalar_quinticCoeffs ⟨h0, h1⟩).le

/-- The quintic Newton–Schulz map preserves `[0, 1]`. -/
theorem mapsTo_oddScalar_quinticCoeffs_Icc :
    MapsTo (oddScalar quinticCoeffs) (Icc 0 1) (Icc 0 1) := fun t ht ↦ by
  refine ⟨ht.1.trans (le_oddScalar_quinticCoeffs ht), ?_⟩
  have := one_sub_oddScalar_quinticCoeffs t
  have : 0 ≤ (1 - t) ^ 3 * (3 * t ^ 2 + 9 * t + 8) :=
    mul_nonneg (pow_nonneg (sub_nonneg.2 ht.2) 3) (by nlinarith [ht.1])
  linarith

/-- On `[-4, 1]`, and in particular on `[0, 1]`, the defect of the quintic Newton–Schulz map
from `1` is at most `5/2` times the cube of the defect of its argument. -/
theorem one_sub_oddScalar_quinticCoeffs_le {t : ℝ} (ht : t ∈ Icc (-4) 1) :
    1 - oddScalar quinticCoeffs t ≤ 5 / 2 * (1 - t) ^ 3 := by
  rw [one_sub_oddScalar_quinticCoeffs]
  have : 0 ≤ (1 - t) ^ 3 * ((1 - t) * (3 * t + 12)) :=
    mul_nonneg (pow_nonneg (sub_nonneg.2 ht.2) 3)
      (mul_nonneg (sub_nonneg.2 ht.2) (by linarith [ht.1]))
  nlinarith

/-- The quintic orbit of every point of `[0, 1]` is nondecreasing. -/
theorem monotone_quintic_iterate {s : ℝ} (hs : s ∈ Icc 0 1) :
    Monotone fun k ↦ (oddScalar quinticCoeffs)^[k] s :=
  mapsTo_oddScalar_quinticCoeffs_Icc.monotone_iterate_of_le_map
    (fun _ ↦ le_oddScalar_quinticCoeffs) hs

/-- **Convergence of the quintic Newton–Schulz iteration.** The orbit of every `s ∈ (0, 1]` under
`q(t) = (15t - 10t³ + 3t⁵)/8` converges to `1`. -/
theorem tendsto_quintic_iterate {s : ℝ} (hs : s ∈ Ioc 0 1) :
    Tendsto (fun k ↦ (oddScalar quinticCoeffs)^[k] s) atTop (𝓝 1) := by
  refine mapsTo_oddScalar_quinticCoeffs_Icc.tendsto_iterate_of_le_map_of_mem_Ioc
    (fun _ ↦ le_oddScalar_quinticCoeffs) (continuous_oddScalar _).continuousOn
    (fun t ht hfix ↦ ?_) hs
  by_contra h1
  exact (lt_oddScalar_quinticCoeffs ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩).ne' hfix

end TauCeti
