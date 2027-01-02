/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GautschiKershaw
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Gaussian approximation for marginals of the uniform sphere

In a finite-dimensional real inner product space `E` of dimension `d ≥ 1`, let `U` be uniformly
distributed on the unit sphere `S_E`. For every unit vector `θ`, the scaled marginal
`√d * ⟪θ, U⟫` is close to the standard Gaussian law `N(0, 1)` (the Poincaré / Maxwell–Borel
lemma).

For `d ≥ 2`, the scaled marginal `√d * ⟪θ, U⟫` has the explicit Lebesgue density
`sphereMarginalPDFReal d s = c_d * (1 - s² / d) ^ ((d - 3) / 2)` on `(-√d, √d)` and `0` outside,
where `c_d = Γ(d / 2) / (√(π * d) * Γ((d - 1) / 2))`. This is obtained from the symmetric Beta
identification of sphere coordinates (`map_inner_uniformSphereMeasure`) by an affine change of
variables and the centered symmetric Beta density (`betaPDFReal_self_add_one_div_two`). In
dimension `3`, the exponent vanishes and the scaled marginal is uniform on `(-√3, √3)`
(Archimedes' hat-box theorem).

For `d ≥ 3`, Gautschi's inequality gives `c_d ≥ (1 - 2 / d) / √(2π)`, and the logarithmic bound
`-log (1 - u) ≤ u + 2 u²` on `(-∞, 1 / 2]` (`Real.neg_log_one_sub_le_add_two_mul_sq`) yields the
global pointwise lower bound `(1 - 2 / d - s⁴ / d) * φ(s) ≤ sphereMarginalPDFReal d s` against the
standard Gaussian density `φ`. Integrating via Scheffé's identity and the fourth Gaussian moment
`∫ s⁴ φ(s) ds = 3` gives the sharp `O(1 / d)` total variation bound `tvDist ≤ 10 / d`, hence also
`kolmogorovDist ≤ 5 / d` and `kolmogorovDist ≤ 5 / √d`. The low dimensions `d = 1, 2` follow
directly from `tvDist ≤ 2`. By scaling invariance, the same rates hold for every linear observable
`⟪v, U⟫` against the centered Gaussian of matching variance `‖v‖² / d`, including `v = 0`.

## Main definitions

* `TauCeti.Probability.sphereMarginalPDFReal`: the real-valued Lebesgue density of `√d * ⟪θ, U⟫`
  in dimension `d`.

## Main results

* `TauCeti.Probability.sphereMarginalPDFReal_def`,
  `TauCeti.Probability.sphereMarginalPDFReal_of_abs_lt`,
  `TauCeti.Probability.sphereMarginalPDFReal_of_sqrt_le_abs`,
  `TauCeti.Probability.sphereMarginalPDFReal_zero`,
  `TauCeti.Probability.sphereMarginalPDFReal_one`,
  `TauCeti.Probability.sphereMarginalPDFReal_three`: defining equation, interior/exterior
  evaluations, and low-dimension specializations of `sphereMarginalPDFReal`.
* `TauCeti.Probability.map_sqrt_finrank_mul_inner_uniformSphereMeasure_eq_withDensity`: exact
  Lebesgue density of `√d * ⟪θ, U⟫` for `d ≥ 2` and `‖θ‖ = 1`.
* `TauCeti.Probability.map_sqrt_finrank_mul_inner_uniformSphereMeasure_of_finrank_eq_three`: in
  dimension `3`, `√3 * ⟪θ, U⟫` is uniform on `(-√3, √3)`.
* `TauCeti.Probability.tvDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le`: total variation
  distance at most `10 / d` to `gaussianReal 0 1` for every unit `θ`.
* `TauCeti.Probability.kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div` and
  `TauCeti.Probability.kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le`:
  Kolmogorov distance at most `5 / d` and at most `5 / √d` to `gaussianReal 0 1` for every unit
  `θ`.
* `TauCeti.Probability.tvDist_map_inner_uniformSphereMeasure_le` and
  `TauCeti.Probability.kolmogorovDist_map_inner_uniformSphereMeasure_le`: scale-invariant bounds
  for every linear observable `⟪v, U⟫` against `gaussianReal 0 (‖v‖² / d).toNNReal` (the total
  variation bound needs positive dimension; the Kolmogorov bound holds even in dimension `0`).
* `TauCeti.Probability.tendsto_tvDist_map_sqrt_mul_inner_uniformSphereMeasure` and
  `TauCeti.Probability.tendsto_kolmogorovDist_map_sqrt_mul_inner_uniformSphereMeasure`:
  convergence in total variation and Kolmogorov distance to `N(0, 1)` as `d → ∞`.
* `ProbabilityTheory.HasLaw.hasPDF_sqrt_finrank_mul_inner_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.pdf_sqrt_finrank_mul_inner_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.tvDist_sqrt_finrank_mul_inner_uniformSphereMeasure_le`,
  `ProbabilityTheory.HasLaw.kolmogorovDist_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div`,
  and `ProbabilityTheory.HasLaw.kolmogorovDist_sqrt_finrank_mul_inner_uniformSphereMeasure_le`:
  random-variable corollaries.

## References

* P. Diaconis and D. Freedman, *A dozen de Finetti-style results in search of a theory*,
  Ann. Inst. H. Poincaré Probab. Statist. 23 (1987), 397–423.
* D. Fresen, *A simplified proof of CLT for convex bodies*, arXiv:1907.06785.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Real
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace TauCeti.Probability

/-! ### The explicit marginal density -/

/-- The real-valued Lebesgue density of `√d * ⟪θ, U⟫` for a uniform unit vector `U` in dimension
`d` and a unit vector `θ`: `c_d * (1 - s ^ 2 / d) ^ ((d - 3) / 2)` for `|s| < √d` and `0` outside,
where `c_d = Γ(d / 2) / (√(π * d) * Γ((d - 1) / 2))`. For `d ≥ 2` this is a probability density
on `ℝ`; for `d = 0, 1` it vanishes identically. -/
def sphereMarginalPDFReal (d : ℕ) (s : ℝ) : ℝ :=
  if |s| < √(d : ℝ) then
    Gamma ((d : ℝ) / 2) / (√(π * d) * Gamma (((d : ℝ) - 1) / 2)) *
      (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2)
  else 0

/-- The defining equation of `sphereMarginalPDFReal`. -/
theorem sphereMarginalPDFReal_def (d : ℕ) (s : ℝ) :
    sphereMarginalPDFReal d s =
      if |s| < √(d : ℝ) then
        Gamma ((d : ℝ) / 2) / (√(π * d) * Gamma (((d : ℝ) - 1) / 2)) *
          (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2)
      else 0 := (rfl)

/-- Inside `(-√d, √d)`, `sphereMarginalPDFReal d s` evaluates to its closed-form Beta-normalized
expression. -/
@[simp]
theorem sphereMarginalPDFReal_of_abs_lt {d : ℕ} {s : ℝ} (hs : |s| < √(d : ℝ)) :
    sphereMarginalPDFReal d s =
      Gamma ((d : ℝ) / 2) / (√(π * d) * Gamma (((d : ℝ) - 1) / 2)) *
        (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2) :=
  ite_eq_left hs

/-- Outside `(-√d, √d)`, including at the endpoints `±√d`, `sphereMarginalPDFReal d s` vanishes. -/
@[simp]
theorem sphereMarginalPDFReal_of_sqrt_le_abs {d : ℕ} {s : ℝ} (hs : √(d : ℝ) ≤ |s|) :
    sphereMarginalPDFReal d s = 0 :=
  ite_eq_right (not_lt.mpr hs)

/-- In dimension `0`, the totalized sphere marginal density vanishes identically (already simplified
by `simp` via `sphereMarginalPDFReal_of_sqrt_le_abs`). -/
theorem sphereMarginalPDFReal_zero (s : ℝ) : sphereMarginalPDFReal 0 s = 0 :=
  sphereMarginalPDFReal_of_sqrt_le_abs (by simp [abs_nonneg])

/-- In dimension `1`, the totalized sphere marginal density vanishes identically (the actual
marginal is the atomic Rademacher law). -/
@[simp]
theorem sphereMarginalPDFReal_one (s : ℝ) : sphereMarginalPDFReal 1 s = 0 := by
  simp [sphereMarginalPDFReal_def]

/-- The marginal density `sphereMarginalPDFReal d` is nonnegative everywhere. -/
theorem sphereMarginalPDFReal_nonneg (d : ℕ) (s : ℝ) :
    0 ≤ sphereMarginalPDFReal d s := by
  rcases d with _ | _ | d
  · simp
  · simp
  · by_cases hs : |s| < √(((d + 2 : ℕ) : ℝ))
    · rw [sphereMarginalPDFReal_of_abs_lt hs]
      have hd : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
      have hsub : 0 < 1 - s ^ 2 / ((d + 2 : ℕ) : ℝ) := by
        rw [sub_pos, div_lt_one hd, ← sq_abs]
        exact (sq_lt_sq₀ (abs_nonneg s) (sqrt_nonneg _)).mpr hs |>.trans_eq (sq_sqrt hd.le)
      have h1 : 0 < (((d + 2 : ℕ) : ℝ) - 1) / 2 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        push_cast
        linarith
      have h2 : 0 < ((d + 2 : ℕ) : ℝ) / 2 := by positivity
      exact mul_nonneg
        (div_nonneg (Gamma_pos_of_pos h2).le
          (mul_nonneg (sqrt_nonneg _) (Gamma_pos_of_pos h1).le))
        (rpow_nonneg hsub.le _)
    · rw [sphereMarginalPDFReal_of_sqrt_le_abs (not_lt.mp hs)]

/-- The marginal density `sphereMarginalPDFReal d` is measurable. -/
@[fun_prop]
theorem measurable_sphereMarginalPDFReal (d : ℕ) :
    Measurable (sphereMarginalPDFReal d) := by
  rw [funext (sphereMarginalPDFReal_def d)]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact measurableSet_lt continuous_abs.measurable measurable_const

/-- In dimension `3`, the scaled sphere marginal density is constant and equal to `(2 * √3)⁻¹`
on `(-√3, √3)` and `0` outside. -/
theorem sphereMarginalPDFReal_three (s : ℝ) :
    sphereMarginalPDFReal 3 s = if |s| < √3 then (2 * √3)⁻¹ else 0 := by
  by_cases hs : |s| < √3
  · rw [ite_eq_left hs, sphereMarginalPDFReal_of_abs_lt (by simpa using hs), Nat.cast_ofNat]
    have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    have h1 : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
    have h0 : ((3 : ℝ) - 3) / 2 = 0 := by norm_num
    rw [h32, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq, h1, Gamma_one,
      h0, rpow_zero, mul_one, mul_one, sqrt_mul pi_pos.le]
    field_simp [(sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  · rw [ite_eq_right hs, sphereMarginalPDFReal_of_sqrt_le_abs (by simpa using not_lt.mp hs)]

/-- Affinely transforming the symmetric `Beta((d - 1) / 2, (d - 1) / 2)` density onto
`(-√d, √d)` yields `sphereMarginalPDFReal d` for every `d : ℕ`. -/
private theorem affineDensity_betaPDF_eq_sphereMarginalPDFReal (d : ℕ) (s : ℝ) :
    affineDensity (-√(d : ℝ)) (2 * √(d : ℝ))
        (betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) s =
      ENNReal.ofReal (sphereMarginalPDFReal d s) := by
  rcases d with _ | _ | d
  · simp [affineDensity_apply]
  · simp [affineDensity_apply]
  · set n : ℕ := d + 2
    set a : ℝ := ((n : ℝ) - 1) / 2
    have hn : (0 : ℝ) < n := by positivity
    have hsqn : 0 < √(n : ℝ) := sqrt_pos.mpr hn
    have ha : 0 < a := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      dsimp [a]; linarith
    rw [affineDensity_apply, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(n : ℝ)), betaPDF,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have harg : (s - -√(n : ℝ)) / (2 * √(n : ℝ)) = (s / √(n : ℝ) + 1) / 2 := by
      field_simp [hsqn.ne']; ring
    rw [harg]
    by_cases hs : |s| < √(n : ℝ)
    · have hz : s / √(n : ℝ) ∈ Ioo (-1) 1 := by
        rw [mem_Ioo, lt_div_iff₀ hsqn, div_lt_iff₀ hsqn]
        simpa [neg_one_mul, one_mul] using abs_lt.mp hs
      rw [sphereMarginalPDFReal_of_abs_lt hs, betaPDFReal_self_add_one_div_two a hz, beta,
        Gamma_one_half_eq, show (1 / 2 : ℝ) + a = (n : ℝ) / 2 by dsimp [a]; ring,
        show a - 1 = ((n : ℝ) - 3) / 2 by dsimp [a]; ring, div_pow, sq_sqrt hn.le,
        sqrt_mul pi_pos.le]
      have hga : Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Gamma_pos_of_pos ha).ne'
      dsimp only [a]
      field_simp [(sqrt_pos.mpr pi_pos).ne', hsqn.ne', hga,
        (Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2)).ne']
    · have hnot : ¬ (0 < (s / √(n : ℝ) + 1) / 2 ∧ (s / √(n : ℝ) + 1) / 2 < 1) := by
        rintro ⟨h1, h2⟩
        exact hs (abs_lt.mpr
          ⟨by simpa using (lt_div_iff₀ hsqn).mp (by linarith : (-1 : ℝ) < s / √(n : ℝ)),
           by simpa using (div_lt_iff₀ hsqn).mp (by linarith : s / √(n : ℝ) < 1)⟩)
      rw [sphereMarginalPDFReal_of_sqrt_le_abs (not_lt.mp hs), betaPDFReal, ite_eq_right hnot,
        mul_zero]

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Explicit marginal density of a uniform sphere.** In dimension `d ≥ 2`, the scaled linear
projection `√d * ⟪θ, U⟫` along a unit vector `θ` has Lebesgue density
`sphereMarginalPDFReal d`. -/
theorem map_sqrt_finrank_mul_inner_uniformSphereMeasure_eq_withDensity
    (hd : 2 ≤ Module.finrank ℝ E) {θ : E} (hθ : ‖θ‖ = 1) :
    (uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) =
      volume.withDensity fun s ↦
        ENNReal.ofReal (sphereMarginalPDFReal (Module.finrank ℝ E) s) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqd : 0 < √(d : ℝ) := sqrt_pos.mpr hd_pos
  have hv_norm : ‖√(d : ℝ) • θ‖ = √(d : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hsqd.le, hθ, mul_one]
  have hfun : (fun u : sphere (0 : E) 1 ↦ √(d : ℝ) * ⟪θ, (u : E)⟫) =
      fun u : sphere (0 : E) 1 ↦ ⟪√(d : ℝ) • θ, (u : E)⟫ := by
    ext u; rw [real_inner_smul_left]
  have haff : (fun x : ℝ ↦ √(d : ℝ) * (-1 + 2 * x)) = fun x ↦ -√(d : ℝ) + 2 * √(d : ℝ) * x := by
    ext x; ring
  rw [hfun, map_inner_uniformSphereMeasure hd (√(d : ℝ) • θ), hv_norm, haff, betaMeasure,
    map_affine_withDensity_volume _ (by positivity)]
  refine withDensity_congr_ae (.of_forall fun s ↦ ?_)
  exact affineDensity_betaPDF_eq_sphereMarginalPDFReal d s

/-- **Archimedes' hat-box theorem.** In dimension `3`, the scaled projection `√3 * ⟪θ, U⟫` of a
uniform unit vector along a unit direction `θ` is uniform on `(-√3, √3)`. -/
theorem map_sqrt_finrank_mul_inner_uniformSphereMeasure_of_finrank_eq_three
    (hd : Module.finrank ℝ E = 3) {θ : E} (hθ : ‖θ‖ = 1) :
    (uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) =
      uniformMeasure (-√3) √3 := by
  rw [map_sqrt_finrank_mul_inner_uniformSphereMeasure_eq_withDensity (by omega) hθ, hd,
    uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne √3] with s hs
  rw [uniformPDF_eq_ofReal_uniformPDFReal, sphereMarginalPDFReal_three]
  congr 1
  have hlen : √3 - -√3 = 2 * √3 := by ring
  by_cases hlt : |s| < √3
  · have hmem : s ∈ Ioc (-√3) √3 := ⟨(abs_lt.mp hlt).left, (abs_lt.mp hlt).right.le⟩
    rw [ite_eq_left hlt, uniformPDFReal_of_mem hmem, hlen]
  · have hnot : s ∉ Ioc (-√3) √3 := fun hmem ↦
      hlt (abs_lt.mpr ⟨hmem.left, lt_of_le_of_ne hmem.right hs⟩)
    rw [ite_eq_right hlt, uniformPDFReal_of_notMem hnot]

end Density

/-! ### Elementary pointwise comparison with the standard Gaussian density -/

/-- Gautschi's inequality gives the explicit lower bound
`(1 - 2 / d) / √(2π) ≤ Γ(d / 2) / (√(π * d) * Γ((d - 1) / 2))` for every `d ≠ 0`. -/
private theorem one_sub_two_div_mul_inv_sqrt_two_pi_le_const {d : ℕ} (hd : d ≠ 0) :
    (1 - 2 / (d : ℝ)) * (√(2 * π))⁻¹ ≤
      Gamma ((d : ℝ) / 2) / (√(π * d) * Gamma (((d : ℝ) - 1) / 2)) := by
  rcases d with _ | _ | d
  · exact (hd rfl).elim
  · norm_num [Gamma_zero]
  · set n : ℕ := d + 2
    have hd_pos : (0 : ℝ) < n := by positivity
    have hd2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hx : 0 ≤ ((n : ℝ) - 2) / 2 := by linarith
    have hg := (Real.gautschi hx (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).left
    rw [show ((n : ℝ) - 2) / 2 + 1 = (n : ℝ) / 2 by ring,
      show ((n : ℝ) - 2) / 2 + 1 / 2 = ((n : ℝ) - 1) / 2 by ring,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← sqrt_eq_rpow] at hg
    have hratio : 1 - 2 / (n : ℝ) ≤ √(1 - 2 / (n : ℝ)) := by
      have h0 : 0 ≤ 1 - 2 / (n : ℝ) := by rw [sub_nonneg, div_le_one hd_pos]; exact hd2
      have h1 : 1 - 2 / (n : ℝ) ≤ 1 := by linarith [div_pos two_pos hd_pos]
      rw [le_sqrt h0 h0]
      nlinarith
    have hsq_eq : √(1 - 2 / (n : ℝ)) * (√(2 * π))⁻¹ = √(((n : ℝ) - 2) / 2) / √(π * n) := by
      rw [← div_eq_mul_inv, ← sqrt_div (by rw [sub_nonneg, div_le_one hd_pos]; exact hd2),
        ← sqrt_div hx]
      congr 1
      field_simp
    calc (1 - 2 / (n : ℝ)) * (√(2 * π))⁻¹
        ≤ √(1 - 2 / (n : ℝ)) * (√(2 * π))⁻¹ := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = √(((n : ℝ) - 2) / 2) / √(π * n) := hsq_eq
      _ ≤ (Gamma ((n : ℝ) / 2) / Gamma (((n : ℝ) - 1) / 2)) / √(π * n) :=
          div_le_div_of_nonneg_right hg.le (sqrt_nonneg _)
      _ = Gamma ((n : ℝ) / 2) / (√(π * n) * Gamma (((n : ℝ) - 1) / 2)) := by
          rw [div_div, mul_comm (Gamma _)]

/-- For `s⁴ < d - 2` (which forces `3 ≤ d`),
`(1 - s⁴ / d) * exp (-s² / 2) ≤ (1 - s² / d) ^ ((d - 3) / 2)`. -/
private theorem one_sub_pow_four_mul_exp_le_rpow {d : ℕ} {s : ℝ}
    (hs4 : s ^ 4 < (d : ℝ) - 2) :
    (1 - s ^ 4 / d) * exp (-s ^ 2 / 2) ≤ (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2) := by
  have hd3_nat : 3 ≤ d := by
    have h2 : (2 : ℝ) < d := by linarith [show (0 : ℝ) ≤ s ^ 4 by positivity]
    have : 2 < d := by exact_mod_cast h2
    omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd3_nat
  have hu₁ : s ^ 2 / d ≤ 1 / 2 := by
    have hs2 : s ^ 2 ≤ (d : ℝ) / 2 := by
      have hsq : (s ^ 2) ^ 2 < ((d : ℝ) / 2) ^ 2 := by
        nlinarith [sq_nonneg ((d : ℝ) - 2), show (s ^ 2) ^ 2 = s ^ 4 by ring]
      exact ((sq_lt_sq₀ (sq_nonneg s) (by positivity)).mp hsq).le
    rw [div_le_div_iff₀ hd_pos two_pos]; linarith
  have hexp_one_sub : exp (-(s ^ 2 / d + 2 * (s ^ 2 / d) ^ 2)) ≤ 1 - s ^ 2 / d :=
    (le_log_iff_exp_le (by linarith)).mp (neg_le.mp (neg_log_one_sub_le_add_two_mul_sq hu₁))
  have hexp_rpow :
      exp (-(((d : ℝ) - 3) / 2) * (s ^ 2 / d + 2 * (s ^ 2 / d) ^ 2)) ≤
        (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2) := by
    have hpow := rpow_le_rpow (exp_pos _).le hexp_one_sub
      (by linarith : (0 : ℝ) ≤ ((d : ℝ) - 3) / 2)
    rw [← exp_mul] at hpow
    exact hpow.trans_eq' (by congr 1; ring)
  have hexp_cmp : -s ^ 2 / 2 + -(s ^ 4 / d) ≤
      -(((d : ℝ) - 3) / 2) * (s ^ 2 / d + 2 * (s ^ 2 / d) ^ 2) := by
    have hdiff : -(((d : ℝ) - 3) / 2) * (s ^ 2 / d + 2 * (s ^ 2 / d) ^ 2) -
        (-s ^ 2 / 2 + -(s ^ 4 / d)) =
        3 * s ^ 2 / (2 * d) + 3 * s ^ 4 / (d : ℝ) ^ 2 := by field_simp; ring
    linarith [show (0 : ℝ) ≤ 3 * s ^ 2 / (2 * d) + 3 * s ^ 4 / (d : ℝ) ^ 2 by positivity]
  have hlin : 1 - s ^ 4 / d ≤ exp (-(s ^ 4 / d)) := by linarith [add_one_le_exp (-(s ^ 4 / d))]
  calc (1 - s ^ 4 / d) * exp (-s ^ 2 / 2)
      ≤ exp (-(s ^ 4 / d)) * exp (-s ^ 2 / 2) := mul_le_mul_of_nonneg_right hlin (exp_pos _).le
    _ = exp (-s ^ 2 / 2 + -(s ^ 4 / d)) := by rw [← exp_add, add_comm]
    _ ≤ exp (-(((d : ℝ) - 3) / 2) * (s ^ 2 / d + 2 * (s ^ 2 / d) ^ 2)) :=
        exp_le_exp.mpr hexp_cmp
    _ ≤ (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2) := hexp_rpow

/-- **Global pointwise lower bound.** For `d ≠ 0` and every `s ∈ ℝ`,
`(1 - 2 / d - s⁴ / d) * φ(s) ≤ sphereMarginalPDFReal d s`. -/
private theorem one_sub_sub_pow_four_mul_gaussianPDFReal_le_sphereMarginalPDFReal
    {d : ℕ} (hd : d ≠ 0) (s : ℝ) :
    (1 - 2 / (d : ℝ) - s ^ 4 / d) * gaussianPDFReal 0 1 s ≤ sphereMarginalPDFReal d s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  by_cases hpos : 0 < 1 - 2 / (d : ℝ) - s ^ 4 / d
  · have hs4 : s ^ 4 < (d : ℝ) - 2 := by
      have : s ^ 4 / d < 1 - 2 / (d : ℝ) := by linarith
      rw [div_lt_iff₀ hd_pos] at this
      have hmul : (1 - 2 / (d : ℝ)) * d = d - 2 := by field_simp
      linarith
    have hs_abs : |s| < √(d : ℝ) := by
      have hs2 : s ^ 2 < (d : ℝ) := by
        have hsq : (s ^ 2) ^ 2 < (d : ℝ) ^ 2 := by
          have : (s ^ 2) ^ 2 = s ^ 4 := by ring
          nlinarith [show (0 : ℝ) ≤ s ^ 4 by positivity]
        exact (sq_lt_sq₀ (sq_nonneg s) hd_pos.le).mp hsq
      rw [← sq_abs] at hs2
      exact (sq_lt_sq₀ (abs_nonneg s) (sqrt_nonneg _)).mp (hs2.trans_eq (sq_sqrt hd_pos.le).symm)
    have hc := one_sub_two_div_mul_inv_sqrt_two_pi_le_const hd
    have h1 : 0 ≤ 1 - 2 / (d : ℝ) := by linarith [show (0 : ℝ) ≤ s ^ 4 / d by positivity]
    have h2 : 0 ≤ 1 - s ^ 4 / d := by linarith [div_pos two_pos hd_pos]
    have hc_nonneg : 0 ≤ Gamma ((d : ℝ) / 2) / (√(π * d) * Gamma (((d : ℝ) - 1) / 2)) :=
      (mul_nonneg h1 (by positivity)).trans hc
    have hfactor : 1 - 2 / (d : ℝ) - s ^ 4 / d ≤ (1 - 2 / (d : ℝ)) * (1 - s ^ 4 / d) := by
      have : 0 ≤ (2 / (d : ℝ)) * (s ^ 4 / d) := by positivity
      linarith
    rw [sphereMarginalPDFReal_of_abs_lt hs_abs]
    calc (1 - 2 / (d : ℝ) - s ^ 4 / d) * gaussianPDFReal 0 1 s
        ≤ (1 - 2 / (d : ℝ)) * (1 - s ^ 4 / d) * gaussianPDFReal 0 1 s :=
          mul_le_mul_of_nonneg_right hfactor (gaussianPDFReal_nonneg 0 1 s)
      _ = ((1 - 2 / (d : ℝ)) * (√(2 * π))⁻¹) * ((1 - s ^ 4 / d) * exp (-s ^ 2 / 2)) := by
          rw [gaussianPDFReal_zero_one, neg_div]; ring
      _ ≤ _ := mul_le_mul hc (one_sub_pow_four_mul_exp_le_rpow hs4)
          (mul_nonneg h2 (exp_pos _).le) hc_nonneg
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos)
      (gaussianPDFReal_nonneg 0 1 s)).trans (sphereMarginalPDFReal_nonneg d s)

/-- The overlap integral between `sphereMarginalPDFReal d` and `φ` is at least `1 - 5 / d`
for every `d ≠ 0`. -/
private theorem one_sub_five_div_le_integral_min_sphereMarginalPDFReal {d : ℕ} (hd : d ≠ 0) :
    1 - 5 / (d : ℝ) ≤ ∫ s, min (sphereMarginalPDFReal d s) (gaussianPDFReal 0 1 s) := by
  have hφ_int : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have h4_int : Integrable (fun s : ℝ ↦ s ^ 4 * gaussianPDFReal 0 1 s) volume := by
    have h := TauCeti.integrable_eval_mul_gaussianPDFReal 0 1 (Polynomial.X ^ 4)
    simp only [Polynomial.eval_X_pow] at h
    exact h
  have h4_val : ∫ s : ℝ, s ^ 4 * gaussianPDFReal 0 1 s = 3 := by
    have h := integral_sub_pow_four_gaussianReal 0 1
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    simpa [smul_eq_mul, mul_comm] using h
  have hmin_int : Integrable (fun s ↦ min (sphereMarginalPDFReal d s) (gaussianPDFReal 0 1 s)) :=
    hφ_int.mono' ((measurable_sphereMarginalPDFReal d).min
        (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (le_min (sphereMarginalPDFReal_nonneg d s)
            (gaussianPDFReal_nonneg 0 1 s))]
        exact min_le_right _ _)
  have hpt : ∀ s : ℝ, gaussianPDFReal 0 1 s -
      min (sphereMarginalPDFReal d s) (gaussianPDFReal 0 1 s) ≤
      2 / (d : ℝ) * gaussianPDFReal 0 1 s +
        (1 / (d : ℝ)) * (s ^ 4 * gaussianPDFReal 0 1 s) := fun s ↦ by
    have hlb := one_sub_sub_pow_four_mul_gaussianPDFReal_le_sphereMarginalPDFReal hd s
    have hφle : (1 - 2 / (d : ℝ) - s ^ 4 / d) * gaussianPDFReal 0 1 s ≤
        gaussianPDFReal 0 1 s := by
      have : 0 ≤ (2 / (d : ℝ) + s ^ 4 / d) * gaussianPDFReal 0 1 s :=
        mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 s)
      linarith
    have hlin : gaussianPDFReal 0 1 s - (1 - 2 / (d : ℝ) - s ^ 4 / d) * gaussianPDFReal 0 1 s =
        2 / (d : ℝ) * gaussianPDFReal 0 1 s +
          (1 / (d : ℝ)) * (s ^ 4 * gaussianPDFReal 0 1 s) := by ring
    linarith [le_min hlb hφle]
  have hint_le : ∫ s, (gaussianPDFReal 0 1 s -
      min (sphereMarginalPDFReal d s) (gaussianPDFReal 0 1 s)) ≤ 5 / (d : ℝ) := by
    calc ∫ s, (gaussianPDFReal 0 1 s -
            min (sphereMarginalPDFReal d s) (gaussianPDFReal 0 1 s))
        ≤ ∫ s, (2 / (d : ℝ) * gaussianPDFReal 0 1 s +
            (1 / (d : ℝ)) * (s ^ 4 * gaussianPDFReal 0 1 s)) :=
          integral_mono (hφ_int.sub hmin_int)
            ((hφ_int.const_mul _).add (h4_int.const_mul _)) hpt
      _ = 2 / (d : ℝ) * (∫ s, gaussianPDFReal 0 1 s) +
            1 / (d : ℝ) * (∫ s, s ^ 4 * gaussianPDFReal 0 1 s) := by
          rw [integral_add (hφ_int.const_mul _) (h4_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = 5 / (d : ℝ) := by rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero, h4_val]; ring
  rw [integral_sub hφ_int hmin_int, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hint_le
  linarith

/-- Whenever `sphereMarginalPDFReal d` defines a probability measure, its total variation distance
to `gaussianReal 0 1` is at most `10 / d`. -/
private theorem tvDist_withDensity_sphereMarginalPDFReal_le {d : ℕ}
    [IsProbabilityMeasure
      (volume.withDensity fun s ↦ ENNReal.ofReal (sphereMarginalPDFReal d s))] :
    tvDist (volume.withDensity fun s ↦ ENNReal.ofReal (sphereMarginalPDFReal d s))
        (gaussianReal 0 1) ≤ 10 / (d : ℝ) := by
  have hd : d ≠ 0 := by
    rintro rfl
    have h1 := measure_univ (μ := volume.withDensity fun s ↦
      ENNReal.ofReal (sphereMarginalPDFReal 0 s))
    simp at h1
  set P : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (sphereMarginalPDFReal d s)
  set Q : Measure ℝ := gaussianReal 0 1
  have hP_ac : P ≪ volume := withDensity_absolutelyContinuous _ _
  have hQ_ac : Q ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hPrn : (fun s ↦ (P.rnDeriv volume s).toReal) =ᵐ[volume] sphereMarginalPDFReal d := by
    filter_upwards [Measure.rnDeriv_withDensity volume
      (measurable_sphereMarginalPDFReal d).ennreal_ofReal] with s hs
    rw [hs, ENNReal.toReal_ofReal (sphereMarginalPDFReal_nonneg d s)]
  have hQrn : (fun s ↦ (Q.rnDeriv volume s).toReal) =ᵐ[volume] gaussianPDFReal 0 1 := by
    filter_upwards [rnDeriv_gaussianReal 0 1] with s hs
    rw [hs, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 s)]
  have hscheffe := integral_min_rnDeriv_eq_one_sub_tvDist_div_two hP_ac hQ_ac
  have hmin_eq : ∫ s, min (P.rnDeriv volume s).toReal (Q.rnDeriv volume s).toReal =
      ∫ s, min (sphereMarginalPDFReal d s) (gaussianPDFReal 0 1 s) :=
    integral_congr_ae (hPrn.mp (hQrn.mono fun s hq hp ↦ by
      dsimp only at hp hq ⊢; rw [hp, hq]))
  have hlb := one_sub_five_div_le_integral_min_sphereMarginalPDFReal hd
  rw [← hmin_eq, hscheffe] at hlb
  linarith [show (10 : ℝ) / (d : ℝ) = 2 * (5 / (d : ℝ)) by ring]

/-! ### Quantitative total variation and Kolmogorov distance bounds -/

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Maxwell–Borel total variation bound.** For every unit vector `θ` in a finite-dimensional
real inner product space `E` of dimension `d`, the scaled marginal `√d * ⟪θ, U⟫` of the uniform
sphere law is within total variation distance `10 / d` of the standard Gaussian law `N(0, 1)`.
No explicit positive-dimension hypothesis is needed because `‖θ‖ = 1` already forces `d ≥ 1`. -/
theorem tvDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le {θ : E} (hθ : ‖θ‖ = 1) :
    tvDist ((uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫)
      (gaussianReal 0 1) ≤ 10 / (Module.finrank ℝ E : ℝ) := by
  have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at hθ
  have : Nontrivial E := ⟨⟨θ, 0, hθ0⟩⟩
  have hdim_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦
      √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) := by fun_prop
  have hprob : IsProbabilityMeasure ((uniformSphereMeasure E).map
      fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  by_cases hd2 : 2 ≤ Module.finrank ℝ E
  · have hdens := map_sqrt_finrank_mul_inner_uniformSphereMeasure_eq_withDensity hd2 hθ
    rw [hdens] at hprob ⊢
    exact tvDist_withDensity_sphereMarginalPDFReal_le
  · have hd_le : (Module.finrank ℝ E : ℝ) ≤ 2 := by
      exact_mod_cast (by omega : Module.finrank ℝ E ≤ 2)
    have htv : tvDist ((uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫)
        (gaussianReal 0 1) ≤ 2 := by
      linarith [tvDist_div_two_le_one (μ := (uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫)
        (ν := gaussianReal 0 1)]
    have hd_pos_r : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hdim_pos
    exact htv.trans ((le_div_iff₀ hd_pos_r).mpr (by linarith))

/-- **Sharp `O(1 / d)` Kolmogorov distance bound for sphere marginals.** For every unit vector `θ`
in a finite-dimensional real inner product space `E` of dimension `d`, the Kolmogorov distance
between `√d * ⟪θ, U⟫` and `gaussianReal 0 1` is at most `5 / d`. -/
theorem kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div
    {θ : E} (hθ : ‖θ‖ = 1) :
    kolmogorovDist ((uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫)
      (gaussianReal 0 1) ≤ 5 / (Module.finrank ℝ E : ℝ) := by
  have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at hθ
  have : Nontrivial E := ⟨⟨θ, 0, hθ0⟩⟩
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦
      √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) := by fun_prop
  have : IsProbabilityMeasure ((uniformSphereMeasure E).map
      fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  calc kolmogorovDist _ (gaussianReal 0 1)
      ≤ tvDist _ (gaussianReal 0 1) / 2 := kolmogorovDist_le_tvDist_div_two _ _
    _ ≤ (10 / (Module.finrank ℝ E : ℝ)) / 2 :=
        div_le_div_of_nonneg_right
          (tvDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le hθ) zero_le_two
    _ = 5 / (Module.finrank ℝ E : ℝ) := by ring

/-- **Kolmogorov distance bound at rate `O(1 / √d)`.** For every unit vector `θ` in a
finite-dimensional real inner product space `E` of dimension `d`, the Kolmogorov distance between
`√d * ⟪θ, U⟫` and `gaussianReal 0 1` is at most `5 / √d`. -/
theorem kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le
    {θ : E} (hθ : ‖θ‖ = 1) :
    kolmogorovDist ((uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫)
      (gaussianReal 0 1) ≤ 5 / √(Module.finrank ℝ E : ℝ) := by
  have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at hθ
  have : Nontrivial E := ⟨⟨θ, 0, hθ0⟩⟩
  have hd1 : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.mpr Module.finrank_pos
  have hsqrt_le : √(Module.finrank ℝ E : ℝ) ≤ Module.finrank ℝ E := by
    rw [sqrt_le_left (by positivity)]
    nlinarith
  exact (kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div hθ).trans
    (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr (by positivity)) hsqrt_le)

/-- **Scale-invariant total variation bound for arbitrary linear observables.** In positive
dimension `d`, every linear observable `⟪v, U⟫` of a uniform unit vector is within total variation
distance `10 / d` of the centered Gaussian of matching variance `‖v‖² / d`, including `v = 0`. -/
theorem tvDist_map_inner_uniformSphereMeasure_le [Nontrivial E] (v : E) :
    tvDist ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫)
        (gaussianReal 0 (‖v‖ ^ 2 / Module.finrank ℝ E).toNNReal) ≤
      10 / (Module.finrank ℝ E : ℝ) := by
  by_cases hv : v = 0
  · subst hv
    simp only [inner_zero_left, Measure.map_const, measure_univ, one_smul, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, toNNReal_zero,
      gaussianReal_zero_var, tvDist_self]
    positivity
  · set d := Module.finrank ℝ E
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
    set θ : E := ‖v‖⁻¹ • v
    have hθ : ‖θ‖ = 1 := by
      simp [θ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    set c : ℝ := ‖v‖ / √(d : ℝ)
    have hc : 0 < c := div_pos (norm_pos_iff.mpr hv) (sqrt_pos.mpr hd_pos)
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
    have he : ∀ x : ℝ, e x = c * x := fun x ↦ by
      simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀]
    have hmap_sph : (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫) =
        ((uniformSphereMeasure E).map
          fun u : sphere (0 : E) 1 ↦ √(d : ℝ) * ⟪θ, (u : E)⟫).map e := by
      rw [Measure.map_map e.measurable (by fun_prop)]
      congr 1
      ext u
      simp only [Function.comp_apply, he, c, θ, real_inner_smul_left]
      field_simp [(norm_pos_iff.mpr hv).ne', (sqrt_pos.mpr hd_pos).ne']
    have hmap_gauss : gaussianReal 0 (‖v‖ ^ 2 / d).toNNReal = (gaussianReal 0 1).map e := by
      have hefun : (⇑e : ℝ → ℝ) = fun x ↦ c * x := funext he
      rw [hefun, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ ‖v‖ ^ 2 / d),
        mul_one, NNReal.coe_mk, c, div_pow, sq_sqrt hd_pos.le]
    rw [hmap_sph, hmap_gauss, e.tvDist_map]
    exact tvDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le hθ

/-- **Scale-invariant Kolmogorov distance bound for arbitrary linear observables.** For every linear
observable `⟪v, U⟫` of a uniform unit vector in dimension `d`, the Kolmogorov distance to the
centered Gaussian of matching variance `‖v‖² / d` is at most `5 / d`. This holds in every
dimension, including `d = 0` (where both cdfs are the Dirac cdf at `0`) and `v = 0`. -/
theorem kolmogorovDist_map_inner_uniformSphereMeasure_le (v : E) :
    kolmogorovDist ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫)
        (gaussianReal 0 (‖v‖ ^ 2 / Module.finrank ℝ E).toNNReal) ≤
      5 / (Module.finrank ℝ E : ℝ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hv : v = 0 := Subsingleton.elim v 0
    have hfin : Module.finrank ℝ E = 0 := Module.finrank_zero_iff.mpr hE
    rw [hv, hfin, uniformSphereMeasure_of_subsingleton, Measure.map_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_zero,
      div_zero, Real.toNNReal_zero, gaussianReal_zero_var]
    refine le_of_eq (kolmogorovDist_eq_zero_iff_cdf_eq.mpr ?_)
    exact StieltjesFunction.ext fun x ↦ by simp [cdf_zero, cdf_dirac]
  · have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫) := by fun_prop
    have : IsProbabilityMeasure ((uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    calc kolmogorovDist _ _
        ≤ tvDist _ _ / 2 := kolmogorovDist_le_tvDist_div_two _ _
      _ ≤ (10 / (Module.finrank ℝ E : ℝ)) / 2 :=
          div_le_div_of_nonneg_right (tvDist_map_inner_uniformSphereMeasure_le v) zero_le_two
      _ = 5 / (Module.finrank ℝ E : ℝ) := by ring

end Bounds

/-! ### Poincaré / Maxwell–Borel convergence as the dimension grows -/

/-- **Maxwell–Borel lemma in total variation.** For any sequence of unit directions `θ n` in
`ℝ^(n + 1)`, the law of `√(n + 1) * ⟪θ n, U⟫` converges to `gaussianReal 0 1` in total variation
as `n → ∞`. -/
theorem tendsto_tvDist_map_sqrt_mul_inner_uniformSphereMeasure
    (θ : ∀ n : ℕ, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Tendsto (fun n : ℕ ↦
        tvDist ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
            fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              √((n + 1 : ℕ) : ℝ) *
                ⟪(θ n : EuclideanSpace ℝ (Fin (n + 1))),
                  (u : EuclideanSpace ℝ (Fin (n + 1)))⟫)
          (gaussianReal 0 1))
      atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n : ℕ ↦ (10 : ℝ) / ((n + 1 : ℕ) : ℝ))
    (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  have hθ : ‖(θ n : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (θ n).prop
  simpa only [hfin] using tvDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le hθ

/-- **Maxwell–Borel lemma in Kolmogorov distance.** For any sequence of unit directions `θ n` in
`ℝ^(n + 1)`, the law of `√(n + 1) * ⟪θ n, U⟫` converges to `gaussianReal 0 1` in Kolmogorov
distance as `n → ∞`. -/
theorem tendsto_kolmogorovDist_map_sqrt_mul_inner_uniformSphereMeasure
    (θ : ∀ n : ℕ, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Tendsto (fun n : ℕ ↦
        kolmogorovDist ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
            fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              √((n + 1 : ℕ) : ℝ) *
                ⟪(θ n : EuclideanSpace ℝ (Fin (n + 1))),
                  (u : EuclideanSpace ℝ (Fin (n + 1)))⟫)
          (gaussianReal 0 1))
      atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n : ℕ ↦ (5 : ℝ) / ((n + 1 : ℕ) : ℝ))
    (fun _ ↦ kolmogorovDist_nonneg _ _) (fun n ↦ ?_)
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  have hθ : ‖(θ n : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (θ n).prop
  simpa only [hfin] using kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div hθ

end TauCeti.Probability

/-! ### Random-variable (`HasLaw`) corollaries -/

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
  {P : Measure Ω} {U : Ω → sphere (0 : E) 1}

private theorem map_sqrt_finrank_mul_inner_eq
    (hU : HasLaw U (uniformSphereMeasure E) P) (θ : E) :
    P.map (fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫) =
      (uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) := by
  rw [← hU.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hU.aemeasurable]
  simp only [Function.comp_def]

/-- In dimension `d ≥ 2`, the scaled linear projection `√d * ⟪θ, U⟫` of a uniform sphere-valued
random vector along any nonzero direction `θ` has a Lebesgue density. -/
theorem hasPDF_sqrt_finrank_mul_inner_uniformSphereMeasure
    (hU : HasLaw U (uniformSphereMeasure E) P) (hd : 2 ≤ Module.finrank ℝ E)
    {θ : E} (hθ : θ ≠ 0) :
    HasPDF (fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫) P := by
  set u : E := ‖θ‖⁻¹ • θ
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ)]
  have hlaw : HasLaw (fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪u, (U ω : E)⟫)
      (volume.withDensity fun s ↦
        ENNReal.ofReal (sphereMarginalPDFReal (Module.finrank ℝ E) s)) P := by
    rw [← map_sqrt_finrank_mul_inner_uniformSphereMeasure_eq_withDensity hd hu]
    exact ⟨by fun_prop, map_sqrt_finrank_mul_inner_eq hU u⟩
  have : HasPDF (fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪u, (U ω : E)⟫) P :=
    hlaw.hasPDF (measurable_sphereMarginalPDFReal _).ennreal_ofReal.aemeasurable
  have haff : HasPDF (fun ω ↦ 0 + ‖θ‖ * (√(Module.finrank ℝ E : ℝ) * ⟪u, (U ω : E)⟫)) P :=
    hasPDF_affine (a := 0) (norm_ne_zero_iff.mpr hθ)
  have hfun : (fun ω ↦ 0 + ‖θ‖ * (√(Module.finrank ℝ E : ℝ) * ⟪u, (U ω : E)⟫)) =
      fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫ := by
    ext ω
    simp only [zero_add, u, real_inner_smul_left]
    field_simp [(norm_pos_iff.mpr hθ).ne']
  rwa [hfun] at haff

/-- For every unit direction `θ`, the canonical Lebesgue Radon–Nikodym derivative `pdf` of
`√d * ⟪θ, U⟫` is `ENNReal.ofReal ∘ sphereMarginalPDFReal d` almost everywhere. For `d ≥ 2` this
is its probability density; for `d = 1` the marginal is the singular Rademacher law and both sides
vanish almost everywhere. -/
theorem pdf_sqrt_finrank_mul_inner_uniformSphereMeasure
    (hU : HasLaw U (uniformSphereMeasure E) P) {θ : E} (hθ : ‖θ‖ = 1) :
    pdf (fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫) P =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (sphereMarginalPDFReal (Module.finrank ℝ E) s) := by
  have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at hθ
  have : Nontrivial E := ⟨⟨θ, 0, hθ0⟩⟩
  have hdim_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  by_cases hd : 2 ≤ Module.finrank ℝ E
  · have hlaw : HasLaw (fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫)
        (volume.withDensity fun s ↦
          ENNReal.ofReal (sphereMarginalPDFReal (Module.finrank ℝ E) s)) P := by
      rw [← map_sqrt_finrank_mul_inner_uniformSphereMeasure_eq_withDensity hd hθ]
      exact ⟨by fun_prop, map_sqrt_finrank_mul_inner_eq hU θ⟩
    exact hlaw.pdf_eq (measurable_sphereMarginalPDFReal _).ennreal_ofReal.aemeasurable
  · have hd1 : Module.finrank ℝ E = 1 := by omega
    rw [pdf_def, map_sqrt_finrank_mul_inner_eq hU θ, hd1]
    have hfun : (fun u : sphere (0 : E) 1 ↦ √((1 : ℕ) : ℝ) * ⟪θ, (u : E)⟫) =
        fun u : sphere (0 : E) 1 ↦
          ⟪(⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩ : sphere (0 : E) 1).val, (u : E)⟫ := by
      ext u; simp
    rw [hfun, map_inner_uniformSphereMeasure_of_finrank_eq_one hd1
      ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩]
    have hmut : Measure.MutuallySingular rademacherMeasure (volume : Measure ℝ) := by
      refine ⟨({1, -1} : Set ℝ)ᶜ,
        ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl, ?_, ?_⟩
      · rw [rademacherMeasure_eq]
        simp
      · rw [compl_compl]
        exact (Set.toFinite ({1, -1} : Set ℝ)).measure_zero volume
    exact hmut.rnDeriv_ae_eq_zero.trans (.of_forall fun s ↦ by simp)

/-- For a uniform sphere-valued random vector `U` and a unit vector `θ`, the law of
`√d * ⟪θ, U⟫` is within total variation distance `10 / d` of `gaussianReal 0 1`. -/
theorem tvDist_sqrt_finrank_mul_inner_uniformSphereMeasure_le
    (hU : HasLaw U (uniformSphereMeasure E) P) {θ : E} (hθ : ‖θ‖ = 1) :
    tvDist (P.map fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫)
      (gaussianReal 0 1) ≤ 10 / (Module.finrank ℝ E : ℝ) := by
  rw [map_sqrt_finrank_mul_inner_eq hU θ]
  exact tvDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le hθ

/-- For a uniform sphere-valued random vector `U` and a unit vector `θ`, the law of
`√d * ⟪θ, U⟫` is within Kolmogorov distance `5 / d` of `gaussianReal 0 1`. -/
theorem kolmogorovDist_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div
    (hU : HasLaw U (uniformSphereMeasure E) P) {θ : E} (hθ : ‖θ‖ = 1) :
    kolmogorovDist (P.map fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫)
      (gaussianReal 0 1) ≤ 5 / (Module.finrank ℝ E : ℝ) := by
  rw [map_sqrt_finrank_mul_inner_eq hU θ]
  exact kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div hθ

/-- For a uniform sphere-valued random vector `U` and a unit vector `θ`, the law of
`√d * ⟪θ, U⟫` is within Kolmogorov distance `5 / √d` of `gaussianReal 0 1`. -/
theorem kolmogorovDist_sqrt_finrank_mul_inner_uniformSphereMeasure_le
    (hU : HasLaw U (uniformSphereMeasure E) P) {θ : E} (hθ : ‖θ‖ = 1) :
    kolmogorovDist (P.map fun ω ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (U ω : E)⟫)
      (gaussianReal 0 1) ≤ 5 / √(Module.finrank ℝ E : ℝ) := by
  rw [map_sqrt_finrank_mul_inner_eq hU θ]
  exact kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le hθ

end ProbabilityTheory.HasLaw

/-! ### Boundary checks and hypothesis sharpness -/

section Examples

open TauCeti.Probability

/-- Dimension `3` check: for `E = ℝ³` and `θ = e₀`, the scaled marginal `√3 * ⟪θ, U⟫` is uniform
on `(-√3, √3)` and satisfies the Kolmogorov distance bound `≤ 5 / 3`. -/
example :
    let E := EuclideanSpace ℝ (Fin 3)
    let θ : E := EuclideanSpace.single 0 1
    (uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫) =
      uniformMeasure (-√3) √3 ∧
    kolmogorovDist ((uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪θ, (u : E)⟫)
      (gaussianReal 0 1) ≤ 5 / 3 := by
  intro E θ
  have hθ : ‖θ‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [θ]
  have hfin : Module.finrank ℝ E = 3 := by simp [E]
  refine ⟨map_sqrt_finrank_mul_inner_uniformSphereMeasure_of_finrank_eq_three hfin hθ, ?_⟩
  simpa only [hfin, Nat.cast_ofNat] using
    kolmogorovDist_map_sqrt_finrank_mul_inner_uniformSphereMeasure_le_div (E := E) hθ

/-- Dimension `1` check (necessity of `2 ≤ Module.finrank ℝ E` in the density theorem): on `ℝ`,
the scaled marginal is the atomic Rademacher law, which has Kolmogorov distance at least `1 / 4`
from `gaussianReal 0 1` and does not match the vanishing density `sphereMarginalPDFReal 1`. -/
example :
    let μ := (uniformSphereMeasure ℝ).map
      (fun u : sphere (0 : ℝ) 1 ↦ √(Module.finrank ℝ ℝ : ℝ) * ⟪(1 : ℝ), (u : ℝ)⟫)
    (1 / 4 : ℝ) ≤ kolmogorovDist μ (gaussianReal 0 1) ∧
    μ ≠ volume.withDensity (fun s ↦ ENNReal.ofReal (sphereMarginalPDFReal 1 s)) := by
  intro μ
  have hμ : μ = rademacherMeasure := by
    have hfun : (fun u : sphere (0 : ℝ) 1 ↦ √(Module.finrank ℝ ℝ : ℝ) * ⟪(1 : ℝ), (u : ℝ)⟫) =
        fun u : sphere (0 : ℝ) 1 ↦ ⟪(⟨1, by simp⟩ : sphere (0 : ℝ) 1).val, (u : ℝ)⟫ := by
      ext u; simp
    dsimp only [μ]; rw [hfun]
    exact map_inner_uniformSphereMeasure_of_finrank_eq_one (by simp) ⟨1, by simp⟩
  have hjump := measureReal_singleton_div_two_le_kolmogorovDist rademacherMeasure
    (gaussianReal 0 1) (hasDerivAt_cdf_gaussianReal 0 one_ne_zero 1).continuousAt
  have hmass : rademacherMeasure.real {1} = 1 / 2 := by
    rw [Measure.real, rademacherMeasure_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (mem_singleton _),
      Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({1} : Set ℝ))]
    norm_num
  refine ⟨by rw [hμ]; linarith, fun heq ↦ ?_⟩
  rw [hμ] at heq
  have : (rademacherMeasure : Measure ℝ) Set.univ = 0 := by rw [heq]; simp
  simp at this

/-- Sharpness of `‖θ‖ = 1`: at `θ = 0` in dimension `400`, the scaled marginal is `dirac 0`,
whose Kolmogorov distance to `gaussianReal 0 1` is at least `1 / 2 > 5 / √400`. -/
example :
    let E := EuclideanSpace ℝ (Fin 400)
    5 / √(Module.finrank ℝ E : ℝ) <
      kolmogorovDist ((uniformSphereMeasure E).map
          fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪(0 : E), (u : E)⟫)
        (gaussianReal 0 1) := by
  intro E
  have hfin : Module.finrank ℝ E = 400 := by simp [E]
  have hmap : (uniformSphereMeasure E).map
      (fun u : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪(0 : E), (u : E)⟫) =
      Measure.dirac 0 := by simp [Measure.map_const]
  rw [hmap, hfin]
  have hjump := measureReal_singleton_div_two_le_kolmogorovDist (Measure.dirac (0 : ℝ))
    (gaussianReal 0 1) (hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt
  have hsq : √((400 : ℕ) : ℝ) = 20 := by
    rw [show ((400 : ℕ) : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  simp only [Measure.real, Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ)),
    ENNReal.toReal_one] at hjump
  rw [hsq]; linarith

/-- Sharpness of `[Nontrivial E]` in `tvDist_map_inner_uniformSphereMeasure_le`: in dimension `0`,
the uniform sphere measure vanishes, so at `v = 0` its total variation distance to
`gaussianReal 0 0 = dirac 0` is `1 > 0 = 10 / 0`. -/
example :
    let E := EuclideanSpace ℝ (Fin 0)
    10 / (Module.finrank ℝ E : ℝ) <
      tvDist ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ ⟪(0 : E), (u : E)⟫)
        (gaussianReal 0 (‖(0 : E)‖ ^ 2 / Module.finrank ℝ E).toNNReal) := by
  intro E
  have hfin : Module.finrank ℝ E = 0 := by simp [E]
  have hmap : (uniformSphereMeasure E).map
      (fun u : sphere (0 : E) 1 ↦ ⟪(0 : E), (u : E)⟫) = 0 := by
    simp [uniformSphereMeasure_of_subsingleton]
  rw [hmap, hfin]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_zero,
    div_zero, Real.toNNReal_zero, gaussianReal_zero_var]
  have hle := abs_measureReal_sub_le_tvDist (μ := (0 : Measure ℝ)) (ν := Measure.dirac 0)
    MeasurableSet.univ
  simp only [Measure.real, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero,
    measure_univ, ENNReal.toReal_one, zero_sub, abs_neg, abs_one] at hle
  linarith

end Examples
