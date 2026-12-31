/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley
public import TauCeti.MeasureTheory.Function.Lp.SquareFunction
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The Littlewood–Paley characterization of the Bessel-potential norms

Let `V` be a finite-dimensional real inner product space, `φ` a smooth bump function on `V`, and
`ψ₀ = φ, ψ₁, ψ₂, …` the inhomogeneous Littlewood–Paley partition built from it
(`ContDiffBump.inhomogeneousLittlewoodPaley`), with blocks `Δⱼ` the Fourier multipliers with
symbols `ψⱼ`. The Bessel potential `J^s` is the Fourier multiplier with symbol `⟨ξ⟩^s`, where
`⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`, and the Bessel-potential space `H^{s,p}` is normed by `‖J^s f‖_p`.
This file proves that for every real `s` and `1 < p < ∞` this norm is equivalent to the `Lᵖ` norm
of the weighted Littlewood–Paley square function:

`‖J^s f‖_p ≈ ‖(∑ⱼ 2^{2js} |Δⱼ f|²)^{1/2}‖_p`

for Schwartz functions `f` with values in a complex Hilbert space, with constants depending on
`V`, `F`, `s`, `p` and `φ` only. The two inequalities are
`ContDiffBump.exists_eLpNorm_tsum_inhomogeneousLittlewoodPaley_le_mul_eLpNorm_fourierMultiplierCLM`
and
`ContDiffBump.exists_eLpNorm_fourierMultiplierCLM_le_mul_eLpNorm_tsum_inhomogeneousLittlewoodPaley`.
On the Schwartz space `J^s` is the Fourier multiplier `SchwartzMap.fourierMultiplierCLM` with
symbol `⟨ξ⟩^s`, which agrees on Schwartz functions with Mathlib's
`TemperedDistribution.besselPotential`. At `s = 0`
this is the Littlewood–Paley theorem itself. The square function is the one of the
Triebel–Lizorkin space `F^s_{p,2}`, and its norm, unlike the Besov norms
`‖(2^{js} ‖Δⱼ f‖_p)ⱼ‖_{ℓ^q}`, sees `H^{s,p}` exactly also for `p ≠ 2`. Square functions of this
kind are what the proofs of fractional Leibniz rules in `Lᵖ` estimate, and through them the algebra
property of `H^{s,p}` for `s > n / p`.

## The argument

Put `g = J^s f`. Then `2^{js} Δⱼ f = Bⱼ g` for the multiplier `Bⱼ` with symbol
`2^{js} ⟨ξ⟩^{-s} ψⱼ` (`ContDiffBump.besselLittlewoodPaley`), so the statements are bounds between
`‖g‖_p` and `‖(∑ⱼ |Bⱼ g|²)^{1/2}‖_p` for `g ∈ L²`
(`φ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow_le` and
`φ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow`
in `ContDiffBump`), and the identity
`Bⱼ (J^s f) = 2^{js} Δⱼ f` is `ContDiffBump.fourierMultiplierCLM_besselLittlewoodPaley_toLp`.

* **The square function bound.** On the support of `ψⱼ` the weight `⟨ξ⟩` is comparable to `2^j`,
  so the weighted pieces `2^{jt} ⟨ξ⟩^{-t} χⱼ` of any cutoffs `χⱼ` adapted to the dyadic scales have
  the derivative bounds `O(2^{-jk})` of the pieces themselves, and bounded sums of squares. They
  form a dyadic family, for which the square function is bounded on `Lᵖ`
  (`exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_one_add_norm_sq_rpow_mul_sq_rpow_le_of_dyadic`
  in `TauCeti`, through
  `TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le_of_dyadic`).
* **The reverse bound, by duality.** With the enlarged cutoffs `Ψⱼ`, equal to `1` on the support
  of `ψⱼ` (`ContDiffBump.enlargedLittlewoodPaley`), the multipliers `B'ⱼ` with symbols
  `2^{-js} ⟨ξ⟩^s Ψⱼ` satisfy `Bⱼ B'ⱼ = Δⱼ`, so `⟪g, h⟫ = ∑ⱼ ⟪Bⱼ g, B'ⱼ h⟫`. The weighted family
  `B'ⱼ` is dyadic too, and its square function bound at the conjugate exponent gives
  `‖g‖_p ≤ C ‖(∑ⱼ |Bⱼ g|²)^{1/2}‖_p`
  (`TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_tendsto`).

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250, Springer,
  2014, Theorem 1.3.6.
-/

public section

noncomputable section

open scoped ENNReal NNReal SchwartzMap ContDiff InnerProductSpace Topology
open MeasureTheory Filter Metric

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (φ : ContDiffBump (0 : E))

/-- The piece `ψⱼ` of the inhomogeneous Littlewood–Paley partition weighted by `2^{js} ⟨ξ⟩^{-s}`,
where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`: the symbol of the operator `2^{js} Δⱼ J^{-s}`. On the support
of `ψⱼ` the weight is bounded above and below independently of `j`, so these symbols behave like
the pieces `ψⱼ` themselves. -/
def besselLittlewoodPaley (s : ℝ) (j : ℕ) (ξ : E) : ℝ :=
  ((2 : ℝ) ^ j) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * φ.inhomogeneousLittlewoodPaley j ξ

/-- Unfolding `ContDiffBump.besselLittlewoodPaley`. -/
theorem besselLittlewoodPaley_apply (s : ℝ) (j : ℕ) (ξ : E) :
    φ.besselLittlewoodPaley s j ξ =
      ((2 : ℝ) ^ j) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * φ.inhomogeneousLittlewoodPaley j ξ :=
  (rfl)

/-- Without weight, `s = 0`, the weighted pieces are the pieces of the partition. -/
@[simp]
theorem besselLittlewoodPaley_zero : φ.besselLittlewoodPaley 0 = φ.inhomogeneousLittlewoodPaley :=
  funext fun j ↦ funext fun ξ ↦ by simp [besselLittlewoodPaley_apply]

/-- **The weighted pieces factor the weighted blocks through the Bessel potential.**
`2^{js} ⟨ξ⟩^{-s} ψⱼ ξ · ⟨ξ⟩^s = 2^{js} ψⱼ ξ`. -/
theorem besselLittlewoodPaley_mul_one_add_norm_sq_rpow (s : ℝ) (j : ℕ) (ξ : E) :
    φ.besselLittlewoodPaley s j ξ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) =
      ((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ := by
  have h : (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
  rw [besselLittlewoodPaley_apply]
  linear_combination ((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ * h

/-- Each weighted piece is smooth. -/
@[fun_prop]
theorem contDiff_besselLittlewoodPaley {n : ℕ∞} (s : ℝ) (j : ℕ) :
    ContDiff ℝ n (φ.besselLittlewoodPaley s j) := by
  simp_rw [funext (φ.besselLittlewoodPaley_apply s j)]
  exact (contDiff_const.mul (TauCeti.contDiff_one_add_norm_sq_rpow _)).mul
    (φ.contDiff_inhomogeneousLittlewoodPaley j)

/-- Each weighted piece is compactly supported. -/
theorem hasCompactSupport_besselLittlewoodPaley (s : ℝ) (j : ℕ) :
    HasCompactSupport (φ.besselLittlewoodPaley s j) := by
  simp_rw [funext (φ.besselLittlewoodPaley_apply s j)]
  exact (φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).mul_left

/-- Each weighted piece vanishes off the support of the corresponding piece of the partition. -/
theorem tsupport_besselLittlewoodPaley_subset (s : ℝ) (j : ℕ) :
    tsupport (φ.besselLittlewoodPaley s j) ⊆ tsupport (φ.inhomogeneousLittlewoodPaley j) := by
  simp_rw [funext (φ.besselLittlewoodPaley_apply s j)]
  exact tsupport_mul_subset_right

/-- Each weighted piece, as a complex-valued symbol, is essentially bounded. Its `L^∞` class is a
symbol `m j` for the square function theorems of this file. -/
theorem memLp_besselLittlewoodPaley [MeasurableSpace E] [BorelSpace E] (s : ℝ) (j : ℕ) :
    MemLp (fun ξ ↦ (φ.besselLittlewoodPaley s j ξ : ℂ)) ∞ (volume : Measure E) :=
  (Complex.continuous_ofReal.comp
    (φ.contDiff_besselLittlewoodPaley (n := 0) s j).continuous).memLp_top_of_hasCompactSupport
    ((φ.hasCompactSupport_besselLittlewoodPaley s j).comp_left Complex.ofReal_zero) _

end ContDiffBump

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### Weighted dyadic families -/

variable {χ : ℕ → V → ℝ}

omit [FiniteDimensional ℝ V] in
/-- **Dyadic cutoffs are symbols of order `0`.** If the derivatives of order `i` of `χⱼ` are
`O(2^{-ji})` and `⟨ξ⟩` is comparable to `2^j` on the support of `χⱼ`, then
`‖D^i χⱼ ξ‖ ≤ C ⟨ξ⟩^{-i}` with `C` independent of `j`. -/
theorem exists_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow_of_dyadic
    (hcomp : ∀ r : ℝ, ∃ c, 0 ≤ c ∧ ∀ j, ∀ ξ ∈ tsupport (χ j),
      (1 + ‖ξ‖ ^ 2) ^ (r / 2) ≤ c * ((2 : ℝ) ^ j) ^ r)
    (hderiv : ∀ k : ℕ, ∃ B, 0 ≤ B ∧ ∀ j ξ, ‖iteratedFDeriv ℝ k (χ j) ξ‖ ≤ B / (2 ^ j) ^ k)
    (i : ℕ) : ∃ C, ∀ (j : ℕ) (ξ : V),
      ‖iteratedFDeriv ℝ i (χ j) ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - i) / 2) := by
  obtain ⟨B, hB0, hB⟩ := hderiv i
  obtain ⟨c, hc0, hc⟩ := hcomp i
  refine ⟨B * c, fun j ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ tsupport (χ j)
  · have hX : 0 < (1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2) := by positivity
    have h2 : (0 : ℝ) < (2 ^ j) ^ i := by positivity
    have hci := hc j ξ hξ
    rw [Real.rpow_natCast] at hci
    -- `2^{-ji} ≤ c ⟨ξ⟩^{-i}`.
    have key : (((2 : ℝ) ^ j) ^ i)⁻¹ ≤ c * ((1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ h2, mul_comm, ← mul_assoc, ← div_eq_mul_inv,
        one_le_div hX]
      linarith
    calc ‖iteratedFDeriv ℝ i (χ j) ξ‖ ≤ B / (2 ^ j) ^ i := hB j ξ
      _ = B * (((2 : ℝ) ^ j) ^ i)⁻¹ := div_eq_mul_inv _ _
      _ ≤ B * (c * ((1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2))⁻¹) := by gcongr
      _ = B * c * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - i) / 2) := by
        rw [show ((0 : ℝ) - i) / 2 = -((i : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
        ring
  · rw [Function.notMem_support.1 (fun h ↦ hξ (support_iteratedFDeriv_subset (𝕜 := ℝ) i h)),
      norm_zero]
    exact mul_nonneg (mul_nonneg hB0 hc0) (by positivity)

omit [FiniteDimensional ℝ V] in
/-- **Derivative bounds for weighted cutoffs.** Let `χⱼ` be smooth cutoffs whose derivatives of
order `k` are `O(2^{-jk})`, on whose supports `⟨ξ⟩` is comparable to `2^j`. Then for every real `t`
the derivatives of order `k` of the weighted cutoffs `2^{jt} ⟨ξ⟩^{-t} χⱼ` are again `O(2^{-jk})`
uniformly in `j`: the weight is a symbol of order `-t`, the cutoffs are symbols of order `0`
uniformly in `j`, and on the support `2^{jt} ⟨ξ⟩^{-t-k}` is `O(2^{-jk})`. -/
theorem exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_mul_le_of_dyadic
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hcomp : ∀ r : ℝ, ∃ c, 0 ≤ c ∧ ∀ j, ∀ ξ ∈ tsupport (χ j),
      (1 + ‖ξ‖ ^ 2) ^ (r / 2) ≤ c * ((2 : ℝ) ^ j) ^ r)
    (hderiv : ∀ k : ℕ, ∃ B, 0 ≤ B ∧ ∀ j ξ, ‖iteratedFDeriv ℝ k (χ j) ξ‖ ≤ B / (2 ^ j) ^ k)
    (t : ℝ) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : V), ‖iteratedFDeriv ℝ k
      (fun ξ ↦ ((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ) ξ‖ ≤ B / (2 ^ j) ^ k := by
  -- The weight `⟨ξ⟩^{-t}` is a symbol of order `-t`.
  have hw : ∀ i ≤ k, ∃ C, ∀ (_ : ℕ) (ξ : V),
      ‖iteratedFDeriv ℝ i (fun ξ : V ↦ (1 + ‖ξ‖ ^ 2) ^ (-t / 2)) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((-t - i) / 2) := by
    intro i _
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := V) (-t / 2) i
    refine ⟨C, fun _ ξ ↦ ?_⟩
    have h := hC ξ
    rwa [show -t / 2 - (i : ℝ) / 2 = (-t - i) / 2 by ring] at h
  -- The Leibniz rule gives the symbol estimate of order `-t` for the product.
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_mul_le_one_add_norm_sq_rpow (ι := ℕ) (𝔸 := ℝ)
    (f := fun _ ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-t / 2)) (g := χ) (k := k) (a := -t) (b := 0)
    (fun _ ↦ contDiff_one_add_norm_sq_rpow _) (fun j ↦ (hχ j).of_le (by exact_mod_cast le_top))
    hw fun i _ ↦ exists_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow_of_dyadic hcomp hderiv i
  obtain ⟨c, hc0, hc⟩ := hcomp (-t - k)
  refine ⟨|C| * c, by positivity, fun j ξ ↦ ?_⟩
  have hfun : (fun ξ ↦ ((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ) =
      fun ξ ↦ ((2 : ℝ) ^ j) ^ t • ((1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ) :=
    funext fun ξ ↦ by rw [smul_eq_mul, mul_assoc]
  have hsmooth : ContDiff ℝ k fun ξ : V ↦ (1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ :=
    (contDiff_one_add_norm_sq_rpow _).mul ((hχ j).of_le (by exact_mod_cast le_top))
  rw [hfun, iteratedFDeriv_const_smul_apply' hsmooth.contDiffAt, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  by_cases hξ : ξ ∈ tsupport (χ j)
  · have h2 : (0 : ℝ) < 2 ^ j := by positivity
    -- `2^{jt} 2^{j(-t-k)} = 2^{-jk}`.
    have hexp : ((2 : ℝ) ^ j) ^ t * ((2 : ℝ) ^ j) ^ (-t - k) = (((2 : ℝ) ^ j) ^ k)⁻¹ := by
      rw [← Real.rpow_add h2, show t + (-t - k) = -(k : ℝ) by ring, Real.rpow_neg h2.le,
        Real.rpow_natCast]
    have hck := hc j ξ hξ
    have hCk := hC j ξ
    rw [show -t + 0 - (k : ℝ) = -t - k by ring] at hCk
    calc ((2 : ℝ) ^ j) ^ t * ‖iteratedFDeriv ℝ k
          (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ) ξ‖
        ≤ ((2 : ℝ) ^ j) ^ t * (|C| * (c * ((2 : ℝ) ^ j) ^ (-t - k))) := by
          gcongr
          exact hCk.trans (mul_le_mul (le_abs_self C) hck (by positivity) (abs_nonneg C))
      _ = |C| * c * (((2 : ℝ) ^ j) ^ t * ((2 : ℝ) ^ j) ^ (-t - k)) := by ring
      _ = |C| * c / (2 ^ j) ^ k := by rw [hexp, div_eq_mul_inv]
  · -- Off the support of `χⱼ` the product vanishes with all its derivatives.
    rw [Function.notMem_support.1 (fun h ↦ hξ (tsupport_mul_subset_right
      (support_iteratedFDeriv_subset (𝕜 := ℝ) k h))), norm_zero, mul_zero]
    positivity

/-- The dyadic weights cancel: `2^{jt} 2^{-jt} = 1`. -/
private theorem two_pow_rpow_mul_rpow_neg (j : ℕ) (t : ℝ) :
    ((2 : ℝ) ^ j) ^ t * ((2 : ℝ) ^ j) ^ (-t) = 1 := by
  rw [Real.rpow_neg (by positivity), mul_inv_cancel₀ (by positivity)]

/-- **Weighted cutoffs form a dyadic family.** For cutoffs `χⱼ` as in
`TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_mul_le_of_dyadic` with bounded sums of
squares, and every real `t`, the square function of the multipliers with symbols
`2^{jt} ⟨ξ⟩^{-t} χⱼ` is bounded on `Lᵖ`, `1 < p < ∞`. -/
theorem exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_one_add_norm_sq_rpow_mul_sq_rpow_le_of_dyadic
    [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hcomp : ∀ r : ℝ, ∃ c, 0 ≤ c ∧ ∀ j, ∀ ξ ∈ tsupport (χ j),
      (1 + ‖ξ‖ ^ 2) ^ (r / 2) ≤ c * ((2 : ℝ) ^ j) ^ r)
    (hderiv : ∀ k : ℕ, ∃ B, 0 ≤ B ∧ ∀ j ξ, ‖iteratedFDeriv ℝ k (χ j) ξ‖ ≤ B / (2 ^ j) ^ k)
    (hsum : ∃ L : ℕ, ∀ (s : Finset ℕ) (ξ : V), ∑ j ∈ s, χ j ξ ^ 2 ≤ L) (t : ℝ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V),
      (∀ j, m j =ᵐ[volume]
        fun ξ ↦ ((((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ : ℝ) : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume ≤ C * eLpNorm f p volume := by
  -- On the support of `χⱼ` the weight `2^{jt} ⟨ξ⟩^{-t}` is at most a constant `c`.
  have hweight : ∃ c, 0 ≤ c ∧ ∀ (j : ℕ) (ξ : V),
      |((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ| ≤ c * |χ j ξ| := by
    obtain ⟨c, hc0, hc⟩ := hcomp (-t)
    refine ⟨c, hc0, fun j ξ ↦ ?_⟩
    by_cases hξ : ξ ∈ tsupport (χ j)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      calc ((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (-t / 2)
          ≤ ((2 : ℝ) ^ j) ^ t * (c * ((2 : ℝ) ^ j) ^ (-t)) := by gcongr; exact hc j ξ hξ
        _ = c * (((2 : ℝ) ^ j) ^ t * ((2 : ℝ) ^ j) ^ (-t)) := by ring
        _ = c := by rw [two_pow_rpow_mul_rpow_neg, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  obtain ⟨c, -, hc⟩ := hweight
  obtain ⟨c₁, -, hc₁⟩ := hcomp 1
  refine exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le_of_dyadic (a := Nat.cast)
    Nat.cast_injective
    (fun j ↦ (contDiff_const.mul (contDiff_one_add_norm_sq_rpow _)).mul (hχ j))
    (R := c₁ + 1) (fun j ξ hξ ↦ ?_) (fun k ↦ ?_) ?_ hp hp_top
  · -- The weighted cutoff vanishes off the support of `χⱼ`, where `‖ξ‖ ≤ ⟨ξ⟩ ≤ c₁ 2^j`.
    have hξ' : ξ ∈ tsupport (χ j) := subset_tsupport _ fun h ↦ hξ (by rw [h, mul_zero])
    have h1 := hc₁ j ξ hξ'
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h1
    rw [zpow_natCast]
    calc ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      _ ≤ c₁ * 2 ^ j := h1
      _ < 2 ^ j * (c₁ + 1) := by nlinarith [pow_pos (two_pos (α := ℝ)) j]
  · obtain ⟨B, hB0, hB⟩ :=
      exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_mul_le_of_dyadic hχ hcomp hderiv t k
    exact ⟨B, hB0, fun j ξ ↦ by simpa only [zpow_natCast] using hB j ξ⟩
  · -- The sums of squares are bounded by `c²` times those of the `χⱼ`.
    obtain ⟨L, hL⟩ := hsum
    refine ⟨⌈c ^ 2 * L⌉₊, fun s ξ ↦ ?_⟩
    calc ∑ j ∈ s, (((2 : ℝ) ^ j) ^ t * (1 + ‖ξ‖ ^ 2) ^ (-t / 2) * χ j ξ) ^ 2
        ≤ ∑ j ∈ s, (c * |χ j ξ|) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc j ξ) 2
      _ = c ^ 2 * ∑ j ∈ s, χ j ξ ^ 2 := by simp only [Finset.mul_sum, mul_pow, sq_abs]
      _ ≤ c ^ 2 * L := by gcongr; exact hL s ξ
      _ ≤ ⌈c ^ 2 * L⌉₊ := Nat.le_ceil _

end TauCeti

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-! ### The square function bounds on `L²` -/

open TauCeti in
/-- **The weighted Littlewood–Paley square function is bounded by the `Lᵖ` norm.** Let `φ` be a
smooth bump function on `V`, `s` real and `1 < p < ∞`, and let `Bⱼ` be the `L²` Fourier multipliers
with the weighted pieces `2^{js} ⟨ξ⟩^{-s} ψⱼ` of the inhomogeneous Littlewood–Paley partition as
symbols (`ContDiffBump.besselLittlewoodPaley`). For every complex Hilbert space `F` there is a
constant `C` such that for every `g ∈ L²(V, F)`,

`‖(∑ⱼ ‖Bⱼ g‖²)^{1/2}‖_p ≤ C ‖g‖_p`.

Each symbol enters as any element of `L^∞` almost everywhere equal to the weighted piece. For
`g = J^s f`, `Bⱼ g = 2^{js} Δⱼ f`. -/
theorem exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow_le
    (φ : ContDiffBump (0 : V)) (s : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.besselLittlewoodPaley s j ξ : ℂ)) →
      ∀ g : Lp F 2 (volume : Measure V),
        eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume ≤ C * eLpNorm g p volume :=
  exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_one_add_norm_sq_rpow_mul_sq_rpow_le_of_dyadic
    (χ := φ.inhomogeneousLittlewoodPaley)
    (fun j ↦ φ.contDiff_inhomogeneousLittlewoodPaley j)
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley
    φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le
    φ.exists_sum_sq_inhomogeneousLittlewoodPaley_le s hp hp_top

open TauCeti in
/-- **The dual weighted family.** For the enlarged cutoffs `Ψⱼ`, equal to `1` on the support of
`ψⱼ`, the symbols `2^{-js} ⟨ξ⟩^s Ψⱼ` have a square function bounded on `L^q`, `1 < q < ∞`, and
their products with the weighted pieces `2^{js} ⟨ξ⟩^{-s} ψⱼ` are the pieces `ψⱼ`. -/
private theorem exists_dual_besselLittlewoodPaley (φ : ContDiffBump (0 : V)) (s : ℝ)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ (∞ : ℝ≥0∞)) :
    ∃ (m' : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)) (C : ℝ≥0),
      (∀ h : Lp F 2 (volume : Measure V),
        eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m' j) h x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q
          volume ≤ C * eLpNorm h q volume) ∧
      ∀ m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V),
        (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.besselLittlewoodPaley s j ξ : ℂ)) →
        ∀ j, (m j • m' j : Lp ℂ ∞ (volume : Measure V)) =ᵐ[volume]
          fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  set Ψ : ℕ → V → ℝ := φ.enlargedLittlewoodPaley L
  set w : ℕ → V → ℝ := fun j ξ ↦ ((2 : ℝ) ^ j) ^ (-s) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) * Ψ j ξ
  have hw : ∀ j, MemLp (fun ξ ↦ (w j ξ : ℂ)) ∞ (volume : Measure V) := fun j ↦
    (Complex.continuous_ofReal.comp ((contDiff_const.mul (contDiff_one_add_norm_sq_rpow _)).mul
      (φ.contDiff_enlargedLittlewoodPaley (n := 0) L j)).continuous).memLp_top_of_hasCompactSupport
      (((φ.hasCompactSupport_enlargedLittlewoodPaley L j).mul_left).comp_left Complex.ofReal_zero)
      _
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_one_add_norm_sq_rpow_mul_sq_rpow_le_of_dyadic
      (F := F) (χ := Ψ)
    (fun j ↦ φ.contDiff_enlargedLittlewoodPaley L j)
    (φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_enlargedLittlewoodPaley L)
    (φ.isDyadicFamily_enlargedLittlewoodPaley L).exists_nonneg_and_norm_iteratedFDeriv_le
    (φ.exists_sum_sq_enlargedLittlewoodPaley_le L) (-s) hq hq_top
  simp only [neg_neg] at hC
  refine ⟨fun j ↦ (hw j).toLp _, C, hC _ fun j ↦ (hw j).coeFn_toLp, fun m hm j ↦ ?_⟩
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (m j) ((hw j).toLp _), hm j, (hw j).coeFn_toLp]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.smul_apply', h₂, h₃, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  -- The weight `⟨ξ⟩` cancels by `besselLittlewoodPaley_mul_one_add_norm_sq_rpow`, the dyadic
  -- weight `2^j` by `two_pow_rpow_mul_rpow_neg`, and `Ψⱼ ψⱼ = ψⱼ`.
  calc φ.besselLittlewoodPaley s j ξ * w j ξ
      = φ.besselLittlewoodPaley s j ξ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ((2 : ℝ) ^ j) ^ (-s) * Ψ j ξ := by
        simp only [w]; ring
    _ = ((2 : ℝ) ^ j) ^ s * ((2 : ℝ) ^ j) ^ (-s) *
          (Ψ j ξ * φ.inhomogeneousLittlewoodPaley j ξ) := by
        rw [φ.besselLittlewoodPaley_mul_one_add_norm_sq_rpow]; ring
    _ = φ.inhomogeneousLittlewoodPaley j ξ := by
        rw [two_pow_rpow_mul_rpow_neg, one_mul,
          φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]

/-- **The `Lᵖ` norm is bounded by the weighted Littlewood–Paley square function.** Let `φ` be a
smooth bump function on `V`, `s` real and `1 < p < ∞`, and let `Bⱼ` be the `L²` Fourier multipliers
with the weighted pieces `2^{js} ⟨ξ⟩^{-s} ψⱼ` of the inhomogeneous Littlewood–Paley partition as
symbols (`ContDiffBump.besselLittlewoodPaley`). For every complex Hilbert space `F` there is a
constant `C` such that for every `g ∈ L²(V, F)`,

`‖g‖_p ≤ C ‖(∑ⱼ ‖Bⱼ g‖²)^{1/2}‖_p`.

Each symbol enters as any element of `L^∞` almost everywhere equal to the weighted piece. Neither
side is assumed finite. -/
theorem exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow
    (φ : ContDiffBump (0 : V)) (s : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.besselLittlewoodPaley s j ξ : ℂ)) →
      ∀ g : Lp F 2 (volume : Measure V),
        eLpNorm g p volume ≤ C * eLpNorm
          (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  -- The conjugate exponent `q = (1 - p⁻¹)⁻¹` also lies in `(1, ∞)`.
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.le
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨m', C, hC, hprod⟩ := exists_dual_besselLittlewoodPaley (F := F) φ s hq hq_top
  refine ⟨C, fun m hm g ↦ TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_tendsto (𝕜 := ℂ)
    (fun j ↦ Lp.fourierMultiplierCLM F (m j)) (fun j ↦ Lp.fourierMultiplierCLM F (m' j)) hC
    Finset.range fun h ↦ ?_⟩
  -- `Bⱼ` is self-adjoint and `Bⱼ B'ⱼ = Δⱼ`, so the paired sums are `⟪g, ∑_{j < N} Δⱼ h⟫ → ⟪g, h⟫`.
  have hpair : ∀ j, ⟪Lp.fourierMultiplierCLM F (m j) g, Lp.fourierMultiplierCLM F (m' j) h⟫_ℂ =
      ⟪g, Lp.fourierMultiplierCLM F (m j • m' j) h⟫_ℂ := fun j ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      (Lp.isSelfAdjoint_fourierMultiplierCLM (Lp.star_eq_self_of_ae_eq_ofReal (hm j))).adjoint_eq,
      Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  simp_rw [hpair, ← inner_sum]
  exact tendsto_const_nhds.inner
    (Lp.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley φ (hprod m hm) h)

/-! ### Schwartz functions -/

open SchwartzMap

/-- **The weighted blocks of `f` are the weighted pieces applied to `J^s f`.** For a Schwartz
function `f`, the `L²` multiplier with symbol `2^{js} ⟨ξ⟩^{-s} ψⱼ` applied to `J^s f` is the
multiplier with symbol `2^{js} ψⱼ` applied to `f`. -/
theorem fourierMultiplierCLM_besselLittlewoodPaley_toLp (φ : ContDiffBump (0 : V))
    (s : ℝ) (j : ℕ) (f : 𝓢(V, F)) :
    Lp.fourierMultiplierCLM F ((φ.memLp_besselLittlewoodPaley s j).toLp _)
        ((fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f).toLp 2) =
      (fourierMultiplierCLM F
        (fun ξ ↦ ((((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) f).toLp 2 := by
  have hc : HasCompactSupport fun ξ ↦ (φ.besselLittlewoodPaley s j ξ : ℂ) :=
    (φ.hasCompactSupport_besselLittlewoodPaley s j).comp_left Complex.ofReal_zero
  have h₁ : (fun ξ ↦ (φ.besselLittlewoodPaley s j ξ : ℂ)).HasTemperateGrowth :=
    hc.hasTemperateGrowth (Complex.ofRealCLM.contDiff.comp (φ.contDiff_besselLittlewoodPaley s j))
  have h₂ : (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _
  rw [toLp_fourierMultiplierCLM_eq h₁, fourierMultiplierCLM_fourierMultiplierCLM_apply h₁ h₂]
  congr 3
  funext ξ
  simp only [Pi.mul_apply, ← Complex.ofReal_mul, φ.besselLittlewoodPaley_mul_one_add_norm_sq_rpow]

/-- The weighted square function of a Schwartz function `f` is almost everywhere that of the
weighted pieces applied to `J^s f`. -/
private theorem eLpNorm_tsum_besselLittlewoodPaley_eq (φ : ContDiffBump (0 : V)) (s : ℝ)
    (f : 𝓢(V, F)) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F
        ((φ.memLp_besselLittlewoodPaley s j).toLp _)
        ((fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f).toLp 2)
        x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
      eLpNorm (fun x ↦ (∑' j, ‖fourierMultiplierCLM F
        (fun ξ ↦ ((((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) f x‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume := by
  refine eLpNorm_congr_ae ?_
  have h : ∀ j, ∀ᵐ x ∂(volume : Measure V), Lp.fourierMultiplierCLM F
      ((φ.memLp_besselLittlewoodPaley s j).toLp _)
      ((fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f).toLp 2) x =
        fourierMultiplierCLM F
          (fun ξ ↦ ((((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) f x :=
    fun j ↦ by
      rw [fourierMultiplierCLM_besselLittlewoodPaley_toLp]
      exact coeFn_toLp _ two_ne_zero volume
  filter_upwards [ae_all_iff.2 h] with x hx
  simp only [hx]

/-- **The weighted Littlewood–Paley square function is bounded by the Bessel-potential norm.** Let
`φ` be a smooth bump function on `V`, with the blocks `Δⱼ` of its inhomogeneous Littlewood–Paley
partition, let `s` be real and `1 < p < ∞`. For every complex Hilbert space `F` there is a constant
`C` such that for every Schwartz function `f : 𝓢(V, F)`,

`‖(∑ⱼ ‖2^{js} Δⱼ f‖²)^{1/2}‖_p ≤ C ‖J^s f‖_p`,

where `2^{js} Δⱼ` and the Bessel potential `J^s` are the Fourier multipliers with symbols
`2^{js} ψⱼ` and `(1 + ‖ξ‖ ^ 2) ^ (s / 2)`. -/
theorem exists_eLpNorm_tsum_inhomogeneousLittlewoodPaley_le_mul_eLpNorm_fourierMultiplierCLM
    (φ : ContDiffBump (0 : V)) (s : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(V, F),
      eLpNorm (fun x ↦ (∑' j, ‖fourierMultiplierCLM F
        (fun ξ ↦ ((((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) f x‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm (fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f) p
          volume := by
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow_le (F := F) s hp
      hp_top
  refine ⟨C, fun f ↦ ?_⟩
  have h := hC _ (fun j ↦ (φ.memLp_besselLittlewoodPaley s j).coeFn_toLp)
    ((fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f).toLp 2)
  rwa [eLpNorm_tsum_besselLittlewoodPaley_eq,
    eLpNorm_congr_ae (coeFn_toLp _ two_ne_zero volume)] at h

/-- **The Bessel-potential norm is bounded by the weighted Littlewood–Paley square function.**
Let `φ` be a smooth bump function on `V`, with the blocks `Δⱼ` of its inhomogeneous Littlewood–Paley
partition, let `s` be real and `1 < p < ∞`. For every complex Hilbert space `F` there is a constant
`C` such that for every Schwartz function `f : 𝓢(V, F)`,

`‖J^s f‖_p ≤ C ‖(∑ⱼ ‖2^{js} Δⱼ f‖²)^{1/2}‖_p`,

where `2^{js} Δⱼ` and the Bessel potential `J^s` are the Fourier multipliers with symbols
`2^{js} ψⱼ` and `(1 + ‖ξ‖ ^ 2) ^ (s / 2)`. -/
theorem exists_eLpNorm_fourierMultiplierCLM_le_mul_eLpNorm_tsum_inhomogeneousLittlewoodPaley
    (φ : ContDiffBump (0 : V)) (s : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(V, F),
      eLpNorm (fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f) p volume ≤
        C * eLpNorm (fun x ↦ (∑' j, ‖fourierMultiplierCLM F
          (fun ξ ↦ ((((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) f x‖ₑ ^
            2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow
      (F := F) s hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  have h := hC _ (fun j ↦ (φ.memLp_besselLittlewoodPaley s j).coeFn_toLp)
    ((fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f).toLp 2)
  rwa [eLpNorm_tsum_besselLittlewoodPaley_eq,
    eLpNorm_congr_ae (coeFn_toLp _ two_ne_zero volume)] at h

end ContDiffBump
