/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Fourier.PeriodicSinc
public import TauCeti.Analysis.Fourier.Torus.Projection
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fourier transforms of functions constant on lattice cubes

Fix `a > 0` and a finitely supported family `c : ℤᵈ →₀ X` of vectors. The function on `ℝᵈ` equal
to `c k` on the cube `a ([0, 1]ᵈ - k)` (up to the cube boundaries) has Fourier transform

`𝓕 f (ξ) = aᵈ ∏ⱼ exp (-π i a ξⱼ) sinc (π a ξⱼ) • P (a ξ)`,

where `P (t) = ∑ₖ exp (2π i ⟨k, t⟩) c k` is the trigonometric polynomial on the torus `𝕋ᵈ` with
coefficients `c` (`TauCeti.fourier_sum_indicator_cube`). Integrating the `q`-th power of its norm
and folding `ℝᵈ` onto the unit cube by periodicity of `P` gives, for every `q > 1`,

`∫ ‖𝓕 f‖^q = a^((q - 1) d) ∫_{(0, 1]ᵈ} ∏ⱼ H_q(tⱼ) ‖P (t)‖^q dt`,

with the periodized sinc powers `H_q(t) = ∑_{m ∈ ℤ} |sinc (π (t + m))|^q` of
`TauCeti.sincPeriodicSum` (`TauCeti.lintegral_rpow_eNorm_fourier_sum_indicator_cube`).

With the normalization `a^(-d/p)` of the values, where `1/p + 1/q = 1`, the factor `a^((q - 1) d)`
disappears. The bounds `C_q ≤ H_q ≤ 1` for `q ≥ 2`, where `C_q` is the infimum
`TauCeti.sincLower`, then compare the `L^q` norm of the Fourier transform on `ℝᵈ` with the `L^q`
norm of `P` on the torus:

`C_q^(d/q) ‖P‖_{L^q(𝕋ᵈ)} ≤ ‖𝓕 f‖_{L^q(ℝᵈ)} ≤ ‖P‖_{L^q(𝕋ᵈ)}`

(`TauCeti.sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube` and
`TauCeti.eLpNorm_fourier_sum_indicator_cube_le`). These inequalities pass bounds for the Fourier
transform between `ℝᵈ` and the lattice `ℤᵈ`, the step in comparing Fourier type on Euclidean space
with Fourier type on the torus.

## Main results

* `TauCeti.fourier_indicator_Icc_one`: the Fourier transform of the indicator of an interval
  `[α, β]` is `(β - α) exp (-π i (α + β) w) sinc (π (β - α) w)`.
* `TauCeti.fourier_indicator_cube`: the Fourier transform of a vector times the indicator of the
  cube `a ([0, 1]ᵈ - k)`.
* `TauCeti.fourier_sum_indicator_cube`, `TauCeti.norm_fourier_sum_indicator_cube`: the Fourier
  transform of a function constant on the cubes `a ([0, 1]ᵈ - k)`, and its norm.
* `TauCeti.lintegral_rpow_eNorm_fourier_sum_indicator_cube`: the integral of the `q`-th power of
  its norm, for `q > 1`, as an integral over the unit cube weighted by the periodized sinc powers.
* `TauCeti.sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube`,
  `TauCeti.eLpNorm_fourier_sum_indicator_cube_le`: the two-sided comparison with the trigonometric
  polynomial on the torus.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Chapter 2, on Fourier type and the passage between `ℝᵈ` and the torus.
-/

public section

noncomputable section

open Complex MeasureTheory Set UnitAddTorus
open TauCeti.UnitAddTorus (proj proj_apply)
open scoped ENNReal Real RealInnerProductSpace FourierTransform

namespace TauCeti

/-! ### The interval -/

/-- The Fourier transform of the indicator of the interval `[α, β]` is
`(β - α) exp (-π i (α + β) w) sinc (π (β - α) w)`. -/
theorem fourier_indicator_Icc_one {α β : ℝ} (hαβ : α ≤ β) (w : ℝ) :
    𝓕 ((Icc α β).indicator (1 : ℝ → ℂ)) w =
      (β - α) * (cexp (-(π * (α + β) * w : ℝ) * I) * Real.sinc (π * (β - α) * w)) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ β = α + a := ⟨β - α, by linarith, by ring⟩
  have hexp : cexp (-(π * (α + (α + a)) * w : ℝ) * I) =
      cexp (-(2 * π * α * w : ℝ) * I) * cexp (-(π * a * w : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [add_sub_cancel_left, hexp, fourier_indicator_Icc_eq_intervalIntegral hαβ]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  -- Substitute `x = α + a s`, `s ∈ [0, 1]`, and integrate the exponential.
  have hsplit (s : ℝ) : cexp (↑(-2 * π * (α + a * s) * w) * I) =
      cexp (-(2 * π * α * w : ℝ) * I) * cexp (2 * (-(π * a * w) : ℝ) * I * s) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsub := intervalIntegral.integral_comp_add_mul
    (fun x : ℝ ↦ cexp (↑(-2 * π * x * w) * I)) ha.ne' α (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, hsplit, intervalIntegral.integral_const_mul,
    Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc, Real.sinc_neg] at hsub
  rw [eq_inv_smul_iff₀ ha.ne', Complex.real_smul] at hsub
  rw [← hsub]
  push_cast
  ring

/-! ### Cubes -/

/-- The integrand of the Fourier transform of `y` times the indicator of the cube
`a ([0, 1]ᵈ - k)` is a product of one-dimensional factors. -/
private theorem fourierChar_smul_indicator_cube_eq {d X : Type*} [Fintype d]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (a : ℝ) (k : d → ℤ) (y : X)
    (ξ v : EuclideanSpace ℝ d) :
    𝐞 (-⟪v, ξ⟫) • {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun _ ↦ y) v =
      (∏ j, {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
        (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) (v j)) • y := by
  classical
  by_cases hv : v ∈ {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}
  · rw [indicator_of_mem hv, Finset.prod_congr rfl fun j _ ↦
      indicator_of_mem (s := {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}) (hv j) _,
      Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_sum]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · obtain ⟨j, hj⟩ := not_forall.1 hv
    rw [indicator_of_notMem hv, Finset.prod_eq_zero (Finset.mem_univ j)
      (indicator_of_notMem (s := {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}) hj _), smul_zero,
      zero_smul]

/-- The one-dimensional factors of the cube `a ([0, 1]ᵈ - k)` are indicators of intervals of
length `a`. -/
private theorem setOf_div_add_mem_Icc_eq {a : ℝ} (ha : 0 < a) (k : ℤ) :
    {x : ℝ | x / a + k ∈ Icc (0 : ℝ) 1} = Icc (a * -k) (a * -k + a) := by
  ext x
  have hx : x = a * (x / a) := by field_simp
  simp only [mem_ofPred_eq, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

variable {d X : Type*} [Fintype d] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The one-dimensional factor of the cube `a ([0, 1]ᵈ - k)` in the direction `j`, against the
Fourier kernel at frequency `w`. -/
private theorem integral_indicator_div_add_mem_Icc {a : ℝ} (ha : 0 < a) (k : ℤ) (w : ℝ) :
    ∫ x, {x : ℝ | x / a + k ∈ Icc (0 : ℝ) 1}.indicator (fun x ↦ cexp (↑(-2 * π * x * w) * I)) x =
      a * cexp (-(2 * π * (a * -k) * w : ℝ) * I) *
        (cexp (-(π * a * w : ℝ) * I) * Real.sinc (π * a * w)) := by
  have hexp : cexp (-(2 * π * (a * -k) * w : ℝ) * I) * cexp (-(π * a * w : ℝ) * I) =
      cexp (-(π * (a * -k + (a * -k + a)) * w : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha' : (a : ℂ) = ((a * -k + a : ℝ) : ℂ) - ((a * -k : ℝ) : ℂ) := by
    push_cast
    ring
  rw [mul_assoc, ← mul_assoc (cexp _), hexp, ha',
    show π * a * w = π * (a * -k + a - a * -k) * w by ring,
    ← fourier_indicator_Icc_one (by linarith), Real.fourier_real_eq_integral_exp_smul,
    setOf_div_add_mem_Icc_eq ha]
  congr 1
  ext x
  simp only [indicator_apply, Pi.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The product of the one-dimensional factors of the cube `a ([0, 1]ᵈ - k)` is integrable. -/
private theorem integrable_prod_indicator_div_add_mem_Icc {a : ℝ} (ha : 0 < a) (k : d → ℤ)
    (ξ : EuclideanSpace ℝ d) :
    Integrable fun v : EuclideanSpace ℝ d ↦ ∏ j, {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) (v j) := by
  refine ((PiLp.volume_preserving_toLp d).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding).1 ?_
  refine Integrable.fintype_prod (μ := fun _ ↦ volume)
    (f := fun j x ↦ {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) x) fun j ↦ ?_
  rw [setOf_div_add_mem_Icc_eq ha]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

/-- The integrand of the Fourier transform of `y` times the indicator of the cube
`a ([0, 1]ᵈ - k)` is integrable. -/
private theorem integrable_fourierChar_smul_indicator_cube {a : ℝ} (ha : 0 < a) (k : d → ℤ)
    (y : X) (ξ : EuclideanSpace ℝ d) :
    Integrable fun v : EuclideanSpace ℝ d ↦ 𝐞 (-⟪v, ξ⟫) •
      {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) v := by
  simp_rw [fourierChar_smul_indicator_cube_eq a k y ξ]
  exact (integrable_prod_indicator_div_add_mem_Icc ha k ξ).smul_const y

/-- **The Fourier transform of a vector on a lattice cube.** For `a > 0`, the Fourier transform of
`y` times the indicator of the cube `a ([0, 1]ᵈ - k)` is
`aᵈ ∏ⱼ exp (-π i a ξⱼ) sinc (π a ξⱼ) eₖ (a ξ) y`, where `eₖ` is the Fourier mode of the torus. -/
theorem fourier_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a) (k : d → ℤ) (y : X)
    (ξ : EuclideanSpace ℝ d) :
    𝓕 ({u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator fun _ ↦ y) ξ =
      ((a : ℂ) ^ Fintype.card d *
          (∏ j, cexp (-(π * a * ξ j : ℝ) * I) * Real.sinc (π * a * ξ j)) *
        mFourier k (proj (a • ξ))) • y := by
  rw [Real.fourier_eq]
  simp_rw [fourierChar_smul_indicator_cube_eq a k y ξ]
  rw [integral_smul_const]
  congr 1
  rw [← (PiLp.volume_preserving_toLp d).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : d ↦ ℝ)
    (fun j x ↦ {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) x)]
  simp_rw [integral_indicator_div_add_mem_Icc ha]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hproj : proj (a • ξ) = fun j ↦ ((a * ξ j : ℝ) : UnitAddCircle) := by
    ext j
    simp
  rw [hproj, TauCeti.UnitAddTorus.mFourier_coe_apply, Finset.mul_sum, Complex.exp_sum]
  rw [mul_right_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

/-- **The Fourier transform of a function constant on lattice cubes.** For `a > 0` and a finitely
supported family `c : ℤᵈ →₀ X`, the function equal to `c k` on the cube `a ([0, 1]ᵈ - k)` has
Fourier transform `aᵈ ∏ⱼ exp (-π i a ξⱼ) sinc (π a ξⱼ) P (a ξ)`, where
`P = ∑ₖ eₖ • c k` is the trigonometric polynomial on the torus with coefficients `c`. -/
theorem fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a) (c : (d → ℤ) →₀ X)
    (ξ : EuclideanSpace ℝ d) :
    𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) ξ =
      ((a : ℂ) ^ Fintype.card d * ∏ j, cexp (-(π * a * ξ j : ℝ) * I) * Real.sinc (π * a * ξ j)) •
        c.sum fun k y ↦ mFourier k (proj (a • ξ)) • y := by
  have hk (k : d → ℤ) (y : X) : ∫ v, 𝐞 (-⟪v, ξ⟫) •
      {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) v =
      ((a : ℂ) ^ Fintype.card d * ∏ j, cexp (-(π * a * ξ j : ℝ) * I) *
        Real.sinc (π * a * ξ j)) • mFourier k (proj (a • ξ)) • y := by
    rw [← Real.fourier_eq, fourier_indicator_cube ha, mul_smul]
  rw [Real.fourier_eq]
  simp only [Finsupp.sum, Finset.smul_sum]
  rw [integral_finsetSum _ fun k _ ↦ integrable_fourierChar_smul_indicator_cube ha k (c k) ξ]
  simp_rw [hk]

/-- The norm of the Fourier transform of a function constant on the lattice cubes
`a ([0, 1]ᵈ - k)`: `‖𝓕 f (ξ)‖ = aᵈ ∏ⱼ |sinc (π a ξⱼ)| ‖P (a ξ)‖`. -/
theorem norm_fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    (c : (d → ℤ) →₀ X) (ξ : EuclideanSpace ℝ d) :
    ‖𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) ξ‖ =
      a ^ Fintype.card d * (∏ j, |Real.sinc (π * a * ξ j)|) *
        ‖c.sum fun k y ↦ mFourier k (proj (a • ξ)) • y‖ := by
  rw [fourier_sum_indicator_cube ha, norm_smul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha.le, norm_prod]
  simp only [norm_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- Scaling the values of a function constant on lattice cubes scales its Fourier transform. -/
private theorem fourier_sum_indicator_cube_smul (a r : ℝ) (c : (d → ℤ) →₀ X) :
    𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ r • y) u) =
      r • 𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) := by
  ext ξ
  simp only [indicator_const_smul_apply, ← Finsupp.smul_sum, Real.fourier_eq, Pi.smul_apply,
    ← integral_smul]
  congr 1
  ext v
  rw [smul_comm]

/-- The Fourier transform of a function constant on the lattice cubes `a ([0, 1]ᵈ - k)` is
continuous. -/
private theorem continuous_fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    (r : ℝ) (c : (d → ℤ) →₀ X) :
    Continuous (𝓕 fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ r • y) u) := by
  rw [fourier_sum_indicator_cube_smul, funext (fourier_sum_indicator_cube ha c)]
  have hcoord (j : d) : Continuous fun ξ : EuclideanSpace ℝ d ↦ ξ j := PiLp.continuous_apply 2 _ j
  refine continuous_const.smul (Continuous.smul (continuous_const.mul
    (continuous_finsetProd _ fun j _ ↦ ?_)) ?_)
  · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (hcoord j))).neg.mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul (hcoord j))))
  · simp only [Finsupp.sum]
    exact continuous_finsetSum _ fun k _ ↦ ((mFourier k).continuous.comp
      (proj.continuous.comp (continuous_const_smul a))).smul continuous_const

/-- **The `L^q` norm of the Fourier transform of a function constant on lattice cubes.** For
`a > 0` and `q > 1`, the integral of `‖𝓕 f‖^q` for the function `f` equal to `c k` on the cube
`a ([0, 1]ᵈ - k)` is `a^((q - 1) d)` times the integral over the unit cube `(0, 1]ᵈ` of
`∏ⱼ H_q(tⱼ) ‖P (t)‖^q`, where `H_q` is the periodized sinc power `TauCeti.sincPeriodicSum q` and
`P = ∑ₖ eₖ • c k` is the trigonometric polynomial on the torus with coefficients `c`. -/
theorem lintegral_rpow_eNorm_fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    {q : ℝ} (hq : 1 < q) (c : (d → ℤ) →₀ X) :
    ∫⁻ ξ, ‖𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u)
        ξ‖ₑ ^ q =
      ENNReal.ofReal (a ^ ((q - 1) * Fintype.card d)) *
        ∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
          ENNReal.ofReal (∏ j, sincPeriodicSum q (v j)) *
            ‖c.sum fun k y ↦ mFourier k (proj v) • y‖ₑ ^ q := by
  set P : UnitAddTorus d → X := fun t ↦ c.sum fun k y ↦ mFourier k t • y with hP
  have hPc : Continuous P := by
    simp only [hP, Finsupp.sum]
    fun_prop
  -- The integrand, as a function of `η = a ξ`.
  set W : EuclideanSpace ℝ d → ℝ≥0∞ := fun η ↦
    (∏ j, ENNReal.ofReal (|Real.sinc (π * η j)| ^ q)) * ‖P (proj η)‖ₑ ^ q with hW
  have hWm : Measurable W := by
    refine (Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp ?_).mul
      ((hPc.comp proj.continuous).eNorm.measurable.pow_const q)
    exact ((Real.continuous_sinc.comp (continuous_const.mul
      (PiLp.continuous_apply 2 _ j))).abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hpt (ξ : EuclideanSpace ℝ d) : ‖𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u)
        ξ‖ₑ ^ q = ENNReal.ofReal (a ^ (q * Fintype.card d)) * W (a • ξ) := by
    rw [← ofReal_norm, norm_fourier_sum_indicator_cube ha,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.finsetProd_rpow _ _ (fun j _ ↦ abs_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    simp only [hW, hP, PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_comm (Fintype.card d : ℝ) q]
  -- Folding `ℝᵈ` onto the unit cube by the periodicity of `P`.
  have hfold (v : EuclideanSpace ℝ d) : ∑' n : d → ℤ, W (v + latticePoint n) =
      ENNReal.ofReal (∏ j, sincPeriodicSum q (v j)) * ‖P (proj v)‖ₑ ^ q := by
    simp only [hW, map_add, TauCeti.UnitAddTorus.proj_latticePoint, add_zero, PiLp.add_apply,
      latticePoint_apply]
    rw [ENNReal.tsum_mul_right, ← ENNReal.prod_tsum fun j (m : ℤ) ↦
      ENNReal.ofReal (|Real.sinc (π * (v j + m))| ^ q),
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ sincPeriodicSum_nonneg q _]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sincPeriodicSum_def, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
      (Real.summable_abs_sinc_pi_mul_add_intCast_rpow hq _)]
  -- Rescaling `ξ ↦ a ξ`.
  have hscale : ∫⁻ ξ, W (a • ξ) = ENNReal.ofReal (|a ^ Fintype.card d|⁻¹) * ∫⁻ η, W η := by
    rw [← lintegral_map hWm (measurable_const_smul a), Measure.map_addHaar_smul volume ha.ne',
      finrank_euclideanSpace, lintegral_smul_measure, smul_eq_mul, abs_inv]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale,
    TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_tsum_add_latticePoint hWm]
  simp_rw [hfold]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
  congr 3
  ring

/-! ### Comparison with the torus -/

/-- With values normalized by `a^(-d/p)`, where `1 / p + 1 / q = 1`, the integral of the `q`-th
power of the norm of the Fourier transform is the weighted integral over the unit cube. -/
private theorem lintegral_rpow_eNorm_fourier_sum_indicator_cube_toReal [CompleteSpace X]
    {p q : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (hpq : p⁻¹ + q⁻¹ = 1) (hq : 1 < q) (hq_top : q ≠ ∞)
    (c : (d → ℤ) →₀ X) :
    ∫⁻ ξ, ‖𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ (a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ) • y) u) ξ‖ₑ ^ q.toReal =
      ∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
        ENNReal.ofReal (∏ j, sincPeriodicSum q.toReal (v j)) *
          ‖c.sum fun k y ↦ mFourier k (proj v) • y‖ₑ ^ q.toReal := by
  have hq' : 1 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono hq_top hq
  have hpq' : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have hp : p⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_self_add)
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_add hp (ENNReal.inv_ne_top.2 (zero_lt_one.trans hq).ne'), hpq,
      ENNReal.toReal_one]
  have hr : ‖(a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ)‖ₑ =
      ENNReal.ofReal (a ^ (-(Fintype.card d : ℝ) / p.toReal)) :=
    Real.eNorm_of_nonneg (by positivity)
  simp only [fourier_sum_indicator_cube_smul, Pi.smul_apply, eNorm_smul, hr,
    ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hq'.le)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top),
    lintegral_rpow_eNorm_fourier_sum_indicator_cube ha hq', ← mul_assoc,
    ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by linarith), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul ha.le,
    ← Real.rpow_add ha]
  have hexp : -(Fintype.card d : ℝ) / p.toReal * q.toReal + (q.toReal - 1) * Fintype.card d =
      0 := by
    rw [div_eq_mul_inv, show p.toReal⁻¹ = 1 - q.toReal⁻¹ by linarith]
    field_simp
    ring
  rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

variable [CompleteSpace X] {p q : ℝ≥0∞}

/-- **Lower bound in the transference between `ℝᵈ` and the torus.** Let `1 / p + 1 / q = 1` with
`1 < q < ∞`, `a > 0`, and let `f` equal `a^(-d/p) c k` on the cube `a ([0, 1]ᵈ - k)`. Then
`C_q^(d/q) ‖P‖_{L^q(𝕋ᵈ)} ≤ ‖𝓕 f‖_{L^q(ℝᵈ)}`, where `P = ∑ₖ eₖ • c k` is the trigonometric
polynomial on the torus with coefficients `c` and `C_q` is `TauCeti.sincLower q`. -/
theorem sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube {a : ℝ} (ha : 0 < a)
    (hpq : p⁻¹ + q⁻¹ = 1) (hq : 1 < q) (hq_top : q ≠ ∞) (c : (d → ℤ) →₀ X) :
    ENNReal.ofReal (sincLower q.toReal ^ ((Fintype.card d : ℝ) / q.toReal)) *
        eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y) q volume ≤
      eLpNorm (𝓕 fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ (a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ) • y) u) q volume := by
  have hq' : 1 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono hq_top hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hPc : Continuous fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y := by
    simp only [Finsupp.sum]
    fun_prop
  have hFc := continuous_fourier_sum_indicator_cube ha (a ^ (-(Fintype.card d : ℝ) / p.toReal)) c
  have hC := sincLower_pos hq'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hPc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hFc.aestronglyMeasurable,
    lintegral_rpow_eNorm_fourier_sum_indicator_cube_toReal ha hpq hq hq_top,
    TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_comp_proj
      (hPc.eNorm.measurable.pow_const _),
    div_eq_mul_one_div (Fintype.card d : ℝ), Real.rpow_mul hC.le, Real.rpow_natCast,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.rpow_le_rpow (setLIntegral_mono' ?_ fun v _ ↦ ?_) (by positivity)
  · exact PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Ioc
  · gcongr
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hC.le) fun j _ ↦ sincLower_le_sincPeriodicSum _ _

/-- **Upper bound in the transference between `ℝᵈ` and the torus.** Let `1 / p + 1 / q = 1` with
`2 ≤ q < ∞`, `a > 0`, and let `f` equal `a^(-d/p) c k` on the cube `a ([0, 1]ᵈ - k)`. Then
`‖𝓕 f‖_{L^q(ℝᵈ)} ≤ ‖P‖_{L^q(𝕋ᵈ)}`, where `P = ∑ₖ eₖ • c k` is the trigonometric polynomial on the
torus with coefficients `c`. -/
theorem eLpNorm_fourier_sum_indicator_cube_le {a : ℝ} (ha : 0 < a) (hpq : p⁻¹ + q⁻¹ = 1)
    (hq : 2 ≤ q) (hq_top : q ≠ ∞) (c : (d → ℤ) →₀ X) :
    eLpNorm (𝓕 fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ (a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ) • y) u) q volume ≤
      eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y) q volume := by
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num) hq
  have hq' : 2 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hPc : Continuous fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y := by
    simp only [Finsupp.sum]
    fun_prop
  have hFc := continuous_fourier_sum_indicator_cube ha (a ^ (-(Fintype.card d : ℝ) / p.toReal)) c
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hPc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hFc.aestronglyMeasurable,
    lintegral_rpow_eNorm_fourier_sum_indicator_cube_toReal ha hpq hq1 hq_top,
    TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_comp_proj
      (hPc.eNorm.measurable.pow_const _)]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun v ↦ ?_) (by positivity)
  refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
  exact Finset.prod_le_one₀ (fun j _ ↦ sincPeriodicSum_nonneg _ _)
    fun j _ ↦ sincPeriodicSum_le_one hq' _

end TauCeti
