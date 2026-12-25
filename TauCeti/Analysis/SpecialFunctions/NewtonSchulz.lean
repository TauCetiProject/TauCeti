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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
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
singular values of `X`. This file answers it for the two classical iterations, and describes the
orbits of the quintic used by the Muon optimizer, which does not converge to `1` but enters and
stays in an explicit band around it.

* The **cubic** Newton–Schulz map `g(t) = (3t - t³)/2`, with coefficients `cubicCoeffs`. Its
  defect from `1` factors as `1 - g(t) = (1 - t)² (2 + t) / 2`. Every orbit starting in
  `(0, √3)` converges to `1`; on `(0, 1]` the orbit is nondecreasing, `(1, √3)` is mapped
  into `(0, 1)`, `(0, √3)` into `(0, 1]` and `[0, √3]` into `[0, 1]`. Writing
  `eₖ = 1 - g^[k] s`, the error satisfies `eₖ₊₁ = eₖ² (3 - eₖ) / 2`, so the convergence is
  quadratic: the errors satisfy `0 ≤ eₖ₊₁ ≤ (3/2) eₖ²` for `s ∈ [0, 1]`, and they tend to `0`
  for `s ∈ (0, 1]`; the orbit from `0` stays at `0`. The endpoint `√3` is mapped to `0`, which
  is fixed. For `t ∈ [1, √3]` the error after at least one step is at most `(3/8) (t² - 1)²`.
  The map sends `[-2, 2]` into `[-1, 1]`, so every orbit from `[-2, 2]` stays in `[-1, 1]` after
  at least one step.
* The **quintic** Newton–Schulz map `q(t) = (15t - 10t³ + 3t⁵)/8`, with coefficients
  `quinticCoeffs`. Here `1 - q(t) = (1 - t)³ (3t² + 9t + 8) / 8` and
  `q'(t) = 15 (1 - t²)² / 8`, so `q` is tangent to `1` to second order at `1`. Every orbit
  starting in `(0, 1]` converges to `1` nondecreasingly, and `0 ≤ 1 - q(t) ≤ (5/2) (1 - t)³`
  on `[0, 1]`.
* **Muon's quintic** `m(t) = 3.4445t - 4.775t³ + 2.0315t⁵`, with coefficients `muonCoeffs` read
  as exact rationals. Here `m(1) = 0.701`, and the fixed points of `m` are `0` and the real roots
  of `2.0315t⁴ - 4.775t² + 2.4445`, so no orbit converges to `1`. Instead `m` maps the band
  `J = [17/25, 5/4]` into itself, and maps `[3/10, 5/4]` into `J`. On `[0, 3/10]` it multiplies by
  at least `3` without leaving `[0, 5/4]`, so the orbit of `s ∈ (0, 5/4]` lies in `J` from step
  `1 + ⌈log₃ (3 / (10 s))⌉₊` on, and five steps suffice for every `s ∈ [1/270, 5/4]`.

The cubic convergence statement on invertible matrices is in Bernstein–Newhouse; the error
recursion, the boundary behaviour and the quintic statements are elementary. The coefficients of
Muon's quintic are those of Jordan et al., who aim empirically for the band `[0.7, 1.3]`; the
band `J`, its entry time and the five-step threshold `1/270` are proved here. A prior
formalization for invertible square matrices, in lean4-mlir, covers the cubic and quintic
convergence, the failure of Muon's quintic to converge to `1` and a five-step bound at `1/2`.

## Main definitions

* `TauCeti.oddScalar c`: the odd polynomial `t ↦ ∑ⱼ cⱼ t^(2j+1)`.
* `TauCeti.cubicCoeffs`, `TauCeti.quinticCoeffs`: the coefficients `(3/2, -1/2)` and
  `(15/8, -5/4, 3/8)` of the cubic and quintic Newton–Schulz maps.
* `TauCeti.muonCoeffs`: the coefficients `(3.4445, -4.775, 2.0315)` of Muon's quintic.

## Main statements

* `TauCeti.tendsto_cubic_iterate`: the cubic orbit of every `s ∈ (0, √3)` converges to `1`;
  `TauCeti.tendsto_cubic_iterate_of_mem_Ioc` is the case `s ∈ (0, 1]`.
* `TauCeti.one_sub_cubic_iterate_succ_le`: the quadratic error bound `0 ≤ eₖ₊₁ ≤ (3/2) eₖ²` of
  the cubic for `s ∈ [0, 1]`.
* `TauCeti.cubic_iterate_mem_Icc`, `TauCeti.one_sub_cubic_iterate_le_one_sub_oddScalar`: from
  `s ∈ [0, √3]`, every cubic iterate after the first lies in `[0, 1]`, with error at most that
  of the first step.
* `TauCeti.abs_cubic_iterate_le_one`: from `s ∈ [-2, 2]`, every cubic iterate after the first
  lies in `[-1, 1]`.
* `TauCeti.cubic_iterate_pos`: the cubic orbit of every `s ∈ (0, √3)` stays positive.
* `TauCeti.one_sub_oddScalar_cubicCoeffs_le_mul_sq_sq_sub_one`: the first-step error bound
  `1 - g(t) ≤ (3/8) (t² - 1)²` for `t ≥ 1`.
* `TauCeti.abs_cubic_iterate_sub_one_le`: from `s ∈ [1, √3]`, every cubic iterate after the first
  is within `(3/8) (s² - 1)²` of `1`.
* `TauCeti.tendsto_quintic_iterate`: the quintic orbit of every `s ∈ (0, 1]` converges to `1`.
* `TauCeti.one_sub_oddScalar_quinticCoeffs_le`: the bound `1 - q(t) ≤ (5/2) (1 - t)³`.
* `TauCeti.not_tendsto_muon_iterate`: no orbit of Muon's quintic converges to `1`.
* `TauCeti.mapsTo_oddScalar_muonCoeffs_Icc`: Muon's quintic maps `[17/25, 5/4]` into itself.
* `TauCeti.mapsTo_oddScalar_muonCoeffs_Ioc`, `TauCeti.mapsTo_oddScalar_muonCoeffs_Icc_zero`:
  Muon's quintic maps `(0, 5/4]` and `[0, 5/4]` into themselves.
* `TauCeti.muon_iterate_mem_Icc`: the orbit of `s ∈ (0, 5/4]` lies in `[17/25, 5/4]` from step
  `1 + ⌈log₃ (3 / (10 s))⌉₊` on.
* `TauCeti.muon_iterate_five_mem_Icc`: five steps of Muon's quintic take `[1/270, 5/4]` into
  `[17/25, 5/4]`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Appendix A, Equation (36).
* K. Jordan et al., *Muon: an optimizer for hidden layers in neural networks*, 2024,
  <https://kellerjordan.github.io/posts/muon/>, section *Tuning the coefficients*.
* A prior formalization of the cubic and quintic convergence, the failure of Muon's quintic to
  converge to `1` and a five-step bound is in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Foundation/Muon/NewtonSchulz.lean`, BSD-3 licensed).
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

/-- The cubic Newton–Schulz map sends `[0, √3]` into `[0, 1]`. -/
theorem mapsTo_oddScalar_cubicCoeffs_Icc_zero_sqrt_three :
    MapsTo (oddScalar cubicCoeffs) (Icc 0 √3) (Icc 0 1) := fun t ht ↦ by
  have h3 : t ^ 2 ≤ 3 := (Real.le_sqrt ht.1 (by norm_num)).1 ht.2
  have h1 := one_sub_oddScalar_cubicCoeffs t
  rw [oddScalar_cubicCoeffs] at h1 ⊢
  constructor
  · nlinarith [mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ 3 - t ^ 2)]
  · nlinarith [mul_nonneg (sq_nonneg (1 - t)) (by linarith [ht.1] : (0 : ℝ) ≤ 2 + t)]

/-- The cubic Newton–Schulz map preserves `[0, 1]`. -/
theorem mapsTo_oddScalar_cubicCoeffs_Icc :
    MapsTo (oddScalar cubicCoeffs) (Icc 0 1) (Icc 0 1) :=
  mapsTo_oddScalar_cubicCoeffs_Icc_zero_sqrt_three.mono_left
    (Icc_subset_Icc_right (Real.one_le_sqrt.2 (by norm_num)))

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

/-- The cubic Newton–Schulz map sends `(0, √3)` into `(0, 1]`. -/
theorem mapsTo_oddScalar_cubicCoeffs_Ioo_zero_sqrt_three :
    MapsTo (oddScalar cubicCoeffs) (Ioo 0 √3) (Ioc 0 1) := fun t ht ↦ by
  have h3 : t ^ 2 < 3 := (Real.lt_sqrt ht.1.le).1 ht.2
  refine ⟨?_, (mapsTo_oddScalar_cubicCoeffs_Icc_zero_sqrt_three ⟨ht.1.le, ht.2.le⟩).2⟩
  rw [oddScalar_cubicCoeffs]
  nlinarith [mul_pos ht.1 (by linarith : (0 : ℝ) < 3 - t ^ 2)]

/-- The cubic Newton–Schulz map sends `[-2, 2]` into `[-1, 1]`. The interval `[-2, 2]` is the
largest with this property, since `g(±2) = ∓1` and `|g|` increases beyond. -/
theorem mapsTo_oddScalar_cubicCoeffs_Icc_neg_two_two :
    MapsTo (oddScalar cubicCoeffs) (Icc (-2) 2) (Icc (-1) 1) := fun t ht ↦ by
  rw [oddScalar_cubicCoeffs]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1 + t)) (by linarith [ht.2] : (0 : ℝ) ≤ 2 - t)]
  · nlinarith [mul_nonneg (sq_nonneg (1 - t)) (by linarith [ht.1] : (0 : ℝ) ≤ 2 + t)]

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

/-- After at least one step, the cubic Newton–Schulz orbit of every `s ∈ [0, √3]` lies
in `[0, 1]`. -/
theorem cubic_iterate_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 √3) {k : ℕ} (hk : k ≠ 0) :
    (oddScalar cubicCoeffs)^[k] s ∈ Icc 0 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Function.iterate_succ_apply]
  exact mapsTo_oddScalar_cubicCoeffs_Icc.iterate j
    (mapsTo_oddScalar_cubicCoeffs_Icc_zero_sqrt_three hs)

/-- After at least one step, the cubic Newton–Schulz orbit of every `s ∈ [-2, 2]` lies
in `[-1, 1]`. -/
theorem abs_cubic_iterate_le_one {s : ℝ} (hs : s ∈ Icc (-2) 2) {k : ℕ} (hk : k ≠ 0) :
    |(oddScalar cubicCoeffs)^[k] s| ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Function.iterate_succ_apply']
  exact abs_le.2 <| mapsTo_oddScalar_cubicCoeffs_Icc_neg_two_two <|
    (mapsTo_oddScalar_cubicCoeffs_Icc_neg_two_two.mono_right
      (Icc_subset_Icc (by norm_num) (by norm_num))).iterate j hs

/-- The cubic Newton–Schulz orbit of every `s ∈ (0, √3)` stays positive. -/
theorem cubic_iterate_pos {s : ℝ} (hs : s ∈ Ioo 0 √3) (k : ℕ) :
    0 < (oddScalar cubicCoeffs)^[k] s := by
  have hsub : Ioc 0 1 ⊆ Ioo 0 √3 := fun t ht ↦
    ⟨ht.1, ht.2.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))⟩
  exact ((mapsTo_oddScalar_cubicCoeffs_Ioo_zero_sqrt_three.mono_right hsub).iterate k hs).1

/-- After at least one step, the error `1 - g^[k] s` of the cubic Newton–Schulz orbit of
`s ∈ [0, √3]` is at most the error `1 - g s` after the first step. -/
theorem one_sub_cubic_iterate_le_one_sub_oddScalar {s : ℝ} (hs : s ∈ Icc 0 √3) {k : ℕ}
    (hk : k ≠ 0) : 1 - (oddScalar cubicCoeffs)^[k] s ≤ 1 - oddScalar cubicCoeffs s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Function.iterate_succ_apply]
  exact sub_le_sub_left (monotone_cubic_iterate
    (mapsTo_oddScalar_cubicCoeffs_Icc_zero_sqrt_three hs) (Nat.zero_le j)) 1

/-- For `t ≥ 1` the defect of the cubic Newton–Schulz map from `1` is at most `3/8` times
`(t² - 1)²`. At `t = √(1 + s²)` this is a quartic bound in `s`. The constant `3/8` is
optimal: it is the limit of `(1 - g(t)) / (t² - 1)²` as `t → 1`. -/
theorem one_sub_oddScalar_cubicCoeffs_le_mul_sq_sq_sub_one {t : ℝ} (ht : 1 ≤ t) :
    1 - oddScalar cubicCoeffs t ≤ 3 / 8 * (t ^ 2 - 1) ^ 2 := by
  have h : (2 + t) / 2 ≤ 3 / 8 * (t + 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : (0 : ℝ) ≤ 3 * t + 5)]
  rw [one_sub_oddScalar_cubicCoeffs]
  linear_combination (1 - t) ^ 2 * h

/-- After at least one step, the cubic Newton–Schulz orbit of every `s ∈ [1, √3]` is within
`(3/8) (s² - 1)²` of `1`. -/
theorem abs_cubic_iterate_sub_one_le {s : ℝ} (hs : s ∈ Icc 1 √3) {k : ℕ} (hk : k ≠ 0) :
    |(oddScalar cubicCoeffs)^[k] s - 1| ≤ 3 / 8 * (s ^ 2 - 1) ^ 2 := by
  have hs' : s ∈ Icc 0 √3 := ⟨zero_le_one.trans hs.1, hs.2⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (cubic_iterate_mem_Icc hs' hk).2)]
  exact (one_sub_cubic_iterate_le_one_sub_oddScalar hs' hk).trans
    (one_sub_oddScalar_cubicCoeffs_le_mul_sq_sq_sub_one hs.1)

/-- The cubic Newton–Schulz orbit of every `s ∈ (0, 1]` converges to `1`. -/
theorem tendsto_cubic_iterate_of_mem_Ioc {s : ℝ} (hs : s ∈ Ioc 0 1) :
    Tendsto (fun k ↦ (oddScalar cubicCoeffs)^[k] s) atTop (𝓝 1) := by
  refine mapsTo_oddScalar_cubicCoeffs_Icc.tendsto_iterate_of_le_map_of_mem_Ioc
    (fun _ ↦ le_oddScalar_cubicCoeffs) (continuous_oddScalar _).continuousOn
    (fun t ht hfix ↦ ?_) hs
  rw [oddScalar_cubicCoeffs] at hfix
  nlinarith [mul_pos ht.1 (mul_pos ht.1 ht.1), mul_nonneg ht.1.le (sub_nonneg.2 ht.2)]

/-- **Convergence of the cubic Newton–Schulz iteration.** The orbit of every `s ∈ (0, √3)` under
`g(t) = (3t - t³)/2` converges to `1`. -/
theorem tendsto_cubic_iterate {s : ℝ} (hs : s ∈ Ioo 0 √3) :
    Tendsto (fun k ↦ (oddScalar cubicCoeffs)^[k] s) atTop (𝓝 1) := by
  rcases le_or_gt s 1 with h | h
  · exact tendsto_cubic_iterate_of_mem_Ioc ⟨hs.1, h⟩
  · have hmem := mapsTo_oddScalar_cubicCoeffs_Ioo ⟨h, hs.2⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Function.iterate_succ_apply] using
      tendsto_cubic_iterate_of_mem_Ioc ⟨hmem.1, hmem.2.le⟩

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

/-! ### Muon's quintic -/

/-- The coefficients `(3.4445, -4.775, 2.0315)` of the quintic
`m(t) = 3.4445t - 4.775t³ + 2.0315t⁵` used by the Muon optimizer, read as exact rationals. -/
noncomputable def muonCoeffs : Fin 3 → ℝ := ![34445 / 10000, -4775 / 1000, 20315 / 10000]

/-- The defining value of `muonCoeffs`. -/
theorem muonCoeffs_def : muonCoeffs = ![34445 / 10000, -4775 / 1000, 20315 / 10000] :=
  (rfl)

/-- Muon's quintic is `m(t) = 3.4445t - 4.775t³ + 2.0315t⁵`. -/
@[simp]
theorem oddScalar_muonCoeffs (t : ℝ) :
    oddScalar muonCoeffs t =
      34445 / 10000 * t - 4775 / 1000 * t ^ 3 + 20315 / 10000 * t ^ 5 := by
  simp [oddScalar_def, muonCoeffs_def, Fin.sum_univ_three]
  ring

/-- Muon's quintic sends `1` to `0.701`, so `1` is not a fixed point. -/
theorem oddScalar_muonCoeffs_one : oddScalar muonCoeffs 1 = 701 / 1000 := by
  norm_num

/-- The displacement `m(t) - t` of Muon's quintic factors as
`t (2.0315t⁴ - 4.775t² + 2.4445)`. -/
theorem oddScalar_muonCoeffs_sub_self (t : ℝ) :
    oddScalar muonCoeffs t - t =
      t * (20315 / 10000 * t ^ 4 - 4775 / 1000 * t ^ 2 + 24445 / 10000) := by
  rw [oddScalar_muonCoeffs]
  ring

/-- The fixed points of Muon's quintic are `0` and the real roots of
`2.0315t⁴ - 4.775t² + 2.4445`; the positive ones are about `0.868` and `1.264`. -/
theorem isFixedPt_oddScalar_muonCoeffs_iff {t : ℝ} :
    Function.IsFixedPt (oddScalar muonCoeffs) t ↔
      t = 0 ∨ 20315 / 10000 * t ^ 4 - 4775 / 1000 * t ^ 2 + 24445 / 10000 = 0 := by
  rw [Function.IsFixedPt, ← sub_eq_zero, oddScalar_muonCoeffs_sub_self, mul_eq_zero]

/-- **Muon's quintic does not converge to `1`.** Since `m(1) ≠ 1`, no orbit of `m` tends to
`1`. -/
theorem not_tendsto_muon_iterate (s : ℝ) :
    ¬Tendsto (fun k ↦ (oddScalar muonCoeffs)^[k] s) atTop (𝓝 1) := fun h ↦ by
  have := isFixedPt_of_tendsto_iterate h (continuous_oddScalar _).continuousAt
  norm_num [Function.IsFixedPt] at this

/-- On `[0, 3/10]`, Muon's quintic multiplies by at least `3`. -/
theorem three_mul_le_oddScalar_muonCoeffs {t : ℝ} (ht : t ∈ Icc 0 (3 / 10)) :
    3 * t ≤ oddScalar muonCoeffs t := by
  rw [oddScalar_muonCoeffs]
  nlinarith [mul_nonneg ht.1 (mul_nonneg (sub_nonneg.2 ht.2) (by linarith [ht.1] :
    (0 : ℝ) ≤ t + 3 / 10)), pow_nonneg ht.1 5]

/-- Muon's quintic is at most `5/4` on `(-∞, 5/4]`. Its greatest value on `[0, 5/4]` is about
`1.2024`, at its local maximum near `0.5545`, and it is nonpositive on `(-∞, 0]`. -/
theorem oddScalar_muonCoeffs_le {t : ℝ} (ht : t ≤ 5 / 4) : oddScalar muonCoeffs t ≤ 5 / 4 := by
  rw [oddScalar_muonCoeffs]
  rcases le_total 0 t with h1 | h1
  · have h2 := sub_nonneg.2 ht
    nlinarith [mul_nonneg h1 h2, sq_nonneg (t - 11 / 20), mul_nonneg h1 (sq_nonneg (t - 11 / 20)),
      mul_nonneg h2 (sq_nonneg (t - 11 / 20))]
  · -- For `t ≤ 0`, `m(t) = t (3.4445 - 4.775t² + 2.0315t⁴)` and the second factor is positive.
    have : 0 ≤ 34445 / 10000 - 4775 / 1000 * t ^ 2 + 20315 / 10000 * t ^ 4 := by
      nlinarith [sq_nonneg (t ^ 2 - 6 / 5)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 this]

/-- Muon's quintic maps `[3/10, 5/4]` into the band `[17/25, 5/4]`. The lower bound is tight to
within `0.002`: the least value of `m` on `[3/10, 5/4]` is about `0.6818`, at its local minimum
near `1.0501`. -/
theorem mapsTo_oddScalar_muonCoeffs_Icc_three_tenths :
    MapsTo (oddScalar muonCoeffs) (Icc (3 / 10) (5 / 4)) (Icc (17 / 25) (5 / 4)) := fun t ht ↦ by
  refine ⟨?_, oddScalar_muonCoeffs_le ht.2⟩
  have h1 := sub_nonneg.2 ht.1
  rw [oddScalar_muonCoeffs]
  nlinarith [mul_nonneg h1 (sub_nonneg.2 ht.2), sq_nonneg (t - 21 / 20),
    mul_nonneg h1 (sq_nonneg (t - 21 / 20)),
    mul_nonneg (mul_nonneg h1 h1) (sq_nonneg (t - 21 / 20))]

/-- **The Muon band is invariant.** Muon's quintic maps `[17/25, 5/4]` into itself. -/
theorem mapsTo_oddScalar_muonCoeffs_Icc :
    MapsTo (oddScalar muonCoeffs) (Icc (17 / 25) (5 / 4)) (Icc (17 / 25) (5 / 4)) :=
  mapsTo_oddScalar_muonCoeffs_Icc_three_tenths.mono_left (Icc_subset_Icc (by norm_num) le_rfl)

/-- Muon's quintic maps `(0, 5/4]` into itself. -/
theorem mapsTo_oddScalar_muonCoeffs_Ioc :
    MapsTo (oddScalar muonCoeffs) (Ioc 0 (5 / 4)) (Ioc 0 (5 / 4)) := fun t ht ↦ by
  refine ⟨?_, oddScalar_muonCoeffs_le ht.2⟩
  rcases le_total t (3 / 10) with h | h
  · linarith [three_mul_le_oddScalar_muonCoeffs ⟨ht.1.le, h⟩, ht.1]
  · linarith [(mapsTo_oddScalar_muonCoeffs_Icc_three_tenths ⟨h, ht.2⟩).1]

/-- Muon's quintic maps `[0, 5/4]` into itself. -/
theorem mapsTo_oddScalar_muonCoeffs_Icc_zero :
    MapsTo (oddScalar muonCoeffs) (Icc 0 (5 / 4)) (Icc 0 (5 / 4)) := fun t ht ↦ by
  rcases ht.1.eq_or_lt with rfl | h
  · rwa [oddScalar_zero]
  · exact Ioc_subset_Icc_self (mapsTo_oddScalar_muonCoeffs_Ioc ⟨h, ht.2⟩)

/-- **Entry into the Muon band.** If `s ≤ 5/4` and `3ⁿ s ≥ 3/10`, then the orbit of `s` under
Muon's quintic lies in `[17/25, 5/4]` at every step after the `n`-th. -/
theorem muon_iterate_mem_Icc_of_le_three_pow_mul {s : ℝ} (hs : s ≤ 5 / 4) {n k : ℕ}
    (hn : 3 / 10 ≤ 3 ^ n * s) (hk : n < k) :
    (oddScalar muonCoeffs)^[k] s ∈ Icc (17 / 25) (5 / 4) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  clear hk
  -- From `[3/10, 5/4]` one step enters the band, which is invariant.
  have entry {t : ℝ} (ht : t ∈ Icc (3 / 10) (5 / 4)) (i : ℕ) :
      (oddScalar muonCoeffs)^[i + 1] t ∈ Icc (17 / 25) (5 / 4) := by
    rw [Function.iterate_succ_apply]
    exact mapsTo_oddScalar_muonCoeffs_Icc.iterate i
      (mapsTo_oddScalar_muonCoeffs_Icc_three_tenths ht)
  -- Below `3/10` each step multiplies by at least `3` without exceeding `5/4`.
  induction n generalizing s with
  | zero => exact entry ⟨by simpa using hn, hs⟩ _
  | succ n ih =>
    rcases le_total (3 / 10) s with h | h
    · exact entry ⟨h, hs⟩ _
    · have hs₀ : 0 ≤ s := nonneg_of_mul_nonneg_right (by linarith) (by positivity)
      rw [show n + 1 + j + 1 = n + j + 1 + 1 by omega, Function.iterate_succ_apply]
      refine ih (oddScalar_muonCoeffs_le hs) ?_
      calc (3 / 10 : ℝ) ≤ 3 ^ (n + 1) * s := hn
        _ = 3 ^ n * (3 * s) := by ring
        _ ≤ 3 ^ n * oddScalar muonCoeffs s := by
          gcongr
          exact three_mul_le_oddScalar_muonCoeffs ⟨hs₀, h⟩

/-- **The entry time of the Muon band.** The orbit of every `s ∈ (0, 5/4]` under Muon's quintic
lies in `[17/25, 5/4]` from step `K(s) = 1 + ⌈log₃ (3 / (10 s))⌉₊` on; so `K(s) = 1` for
`s ≥ 3/10`. -/
theorem muon_iterate_mem_Icc {s : ℝ} (hs : s ∈ Ioc 0 (5 / 4)) {k : ℕ}
    (hk : ⌈Real.logb 3 (3 / (10 * s))⌉₊ < k) :
    (oddScalar muonCoeffs)^[k] s ∈ Icc (17 / 25) (5 / 4) := by
  have hs₀ := hs.1
  refine muon_iterate_mem_Icc_of_le_three_pow_mul hs.2 ?_ hk
  have h3 : 3 / (10 * s) ≤ (3 : ℝ) ^ ⌈Real.logb 3 (3 / (10 * s))⌉₊ := by
    rw [← Real.rpow_natCast]
    calc 3 / (10 * s) = (3 : ℝ) ^ Real.logb 3 (3 / (10 * s)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [div_le_iff₀ (by positivity)] at h3
  linarith

/-- **Five steps of Muon's quintic.** For every `s ∈ [1/270, 5/4]`, the fifth iterate of Muon's
quintic lies in `[17/25, 5/4]`. -/
theorem muon_iterate_five_mem_Icc {s : ℝ} (hs : s ∈ Icc (1 / 270) (5 / 4)) :
    (oddScalar muonCoeffs)^[5] s ∈ Icc (17 / 25) (5 / 4) :=
  muon_iterate_mem_Icc_of_le_three_pow_mul (n := 4) hs.2
    (by linarith [hs.1]) (by norm_num)

end TauCeti
