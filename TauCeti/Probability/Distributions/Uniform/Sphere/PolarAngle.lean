/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# The polar-angle density of the uniform law on the sphere

Let `E` be a real inner product space of finite dimension `d ≥ 2`, let `σ` be the uniform law on
its unit sphere and let `η` be a unit vector. The coordinate `t = ⟪η, x⟫` of a point `x` of the
sphere (the cosine of its polar angle from `η`) has the density
`c_d (1 - t²)^{(d-3)/2}` on `(-1, 1)`, where

`c_d = Γ(d / 2) / (√π Γ((d - 1) / 2))`

(`TauCeti.Probability.polarConstant`). Consequently, for every `f : ℝ → F` that is almost
everywhere strongly measurable on `(-1, 1)`,

`∫ f(⟪η, x⟫) dσ(x) = c_d ∫_{-1}^{1} (1 - t²)^{(d-3)/2} f(t) dt`.

This reduces every spherical integral of a function of `⟪η, x⟫` (a zonal function about `η`) to a
weighted integral over `(-1, 1)`; it is the form in which the orthogonality of the zonal
polynomials and the Funk–Hecke formula become one-variable statements. For `d = 3` the density is
the constant `1 / 2` (Archimedes' hat-box theorem), and for `d = 2` it is the arcsine density
`1 / (π √(1 - t²))`.

The density is the law of `⟪η, x⟫` computed in
`TauCeti.Probability.map_inner_uniformSphereMeasure` (a symmetric Beta law of shape
`(d - 1) / 2` transported to `(-1, 1)`), with the Beta normalization `B(1 / 2, (d - 1) / 2)`
rewritten as `1 / c_d`.

## Main definitions

* `TauCeti.Probability.polarConstant n`: the constant `Γ(n / 2) / (√π Γ((n - 1) / 2))`.

## Main statements

* `TauCeti.Probability.map_inner_uniformSphereMeasure_eq_withDensity`: the law of `⟪η, x⟫` is
  `c_d (1 - t²)^{(d-3)/2} dt` on `(-1, 1)`.
* `TauCeti.Probability.integral_comp_inner_uniformSphereMeasure`: the polar-angle formula
  `∫ f(⟪η, x⟫) dσ(x) = c_d ∫_{-1}^{1} (1 - t²)^{(d-3)/2} f(t) dt`.
* `TauCeti.Probability.integrable_comp_inner_uniformSphereMeasure_iff`: `f(⟪η, ·⟫)` is
  integrable on the sphere exactly when `(1 - t²)^{(d-3)/2} f(t)` is integrable on `(-1, 1)`.
* `TauCeti.Probability.polarConstant_mul_integral_one_sub_sq_rpow`: the density has total mass
  one, `c_n ∫_{-1}^{1} (1 - t²)^{(n-3)/2} dt = 1` for `n ≥ 2`.
* `TauCeti.Probability.polarConstant_two`, `polarConstant_three`: `c_2 = 1 / π` and
  `c_3 = 1 / 2`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22 (the invariant measure of the sphere in spherical coordinates).
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Part II, Chapter 2, §2.4 (24), p. 179.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (9.1.3), p. 323.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Module Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The constant `c_n = Γ(n / 2) / (√π Γ((n - 1) / 2))` of the polar-angle density
`c_n (1 - t²)^{(n-3)/2}` of `⟪η, x⟫` for `x` uniform on the unit sphere of an `n`-dimensional
real inner product space and `η` a unit vector
(`TauCeti.Probability.map_inner_uniformSphereMeasure_eq_withDensity`). It is positive for
`n ≥ 2` (`TauCeti.Probability.polarConstant_pos`); for `n ≤ 1` it is the junk value `0`, since
`Γ(0) = 0` in Mathlib. -/
def polarConstant (n : ℕ) : ℝ :=
  Gamma ((n : ℝ) / 2) / (√π * Gamma (((n : ℝ) - 1) / 2))

/-- The defining formula for `polarConstant`. -/
theorem polarConstant_def (n : ℕ) :
    polarConstant n = Gamma ((n : ℝ) / 2) / (√π * Gamma (((n : ℝ) - 1) / 2)) := (rfl)

/-- The polar constant is the reciprocal of the Beta function `B(1 / 2, (n - 1) / 2)`, the
normalization of the symmetric Beta law of the coordinate `⟪η, x⟫`. This holds for every `n`,
the junk values included. -/
theorem polarConstant_eq_inv_beta (n : ℕ) :
    polarConstant n = (beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ := by
  rw [polarConstant_def, beta, inv_div, Gamma_one_half_eq,
    show (1 : ℝ) / 2 + ((n : ℝ) - 1) / 2 = n / 2 by ring]

/-- The polar constant is positive in dimension at least two. -/
theorem polarConstant_pos {n : ℕ} (hn : 2 ≤ n) : 0 < polarConstant n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [polarConstant_def]
  exact div_pos (Gamma_pos_of_pos (by linarith))
    (mul_pos (sqrt_pos.2 pi_pos) (Gamma_pos_of_pos (by linarith)))

/-- The value `c_2 = 1 / π`: on the circle, `⟪η, x⟫` has the arcsine density
`1 / (π √(1 - t²))`. -/
@[simp]
theorem polarConstant_two : polarConstant 2 = 1 / π := by
  have hπ : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  rw [polarConstant_def, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Gamma_one, Gamma_one_half_eq]
  field_simp
  rw [sq_sqrt pi_pos.le]

/-- The value `c_3 = 1 / 2`: on the two-sphere, `⟪η, x⟫` is uniform on `(-1, 1)` (Archimedes'
hat-box theorem). -/
@[simp]
theorem polarConstant_three : polarConstant 3 = 1 / 2 := by
  have hπ : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  rw [polarConstant_def, show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num,
    show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, Gamma_one, Real.Gamma_three_halves]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The polar-angle density.** In dimension `d ≥ 2`, for a unit vector `η`, the coordinate
`⟪η, x⟫` of a uniform point `x` of the unit sphere has the density `c_d (1 - t²)^{(d-3)/2}` on
`(-1, 1)`, with `c_d = polarConstant d`. -/
theorem map_inner_uniformSphereMeasure_eq_withDensity (hd : 2 ≤ finrank ℝ E) {η : E}
    (hη : ‖η‖ = 1) :
    (uniformSphereMeasure E).map (fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫) =
      (volume.restrict (Ioo (-1) 1)).withDensity fun t ↦
        ENNReal.ofReal (polarConstant (finrank ℝ E) *
          (1 - t ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2)) := by
  have hfun : (fun x : ℝ ↦ ‖η‖ * (-1 + 2 * x)) = fun x ↦ -1 + 2 * x := by
    simp only [hη, one_mul]
  rw [map_inner_uniformSphereMeasure hd η, hfun, betaMeasure_map_centered_eq_withDensity,
    ← withDensity_indicator measurableSet_Ioo, polarConstant_eq_inv_beta]
  congr 2
  funext t
  rw [div_eq_inv_mul, show ((finrank ℝ E : ℝ) - 1) / 2 - 1 = ((finrank ℝ E : ℝ) - 3) / 2 by ring]

/-- The polar-angle density `c_d (1 - t²)^{(d-3)/2}` is nonnegative on `(-1, 1)`. -/
private theorem ae_restrict_Ioo_polarDensity_nonneg {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦
      polarConstant d * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
  ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦
    mul_nonneg (polarConstant_pos hd).le (rpow_nonneg (by nlinarith [ht.1, ht.2]) _)

/-- **The polar-angle formula.** In dimension `d ≥ 2`, for a unit vector `η` and a function `f`
that is almost everywhere strongly measurable on `(-1, 1)`,
`∫ f(⟪η, x⟫) dσ(x) = c_d ∫_{-1}^{1} (1 - t²)^{(d-3)/2} f(t) dt`, with `σ` the uniform law on the
sphere and `c_d = polarConstant d`. No integrability is assumed: when `f(⟪η, ·⟫)` is not
integrable, both sides vanish
(`TauCeti.Probability.integrable_comp_inner_uniformSphereMeasure_iff`). -/
theorem integral_comp_inner_uniformSphereMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hd : 2 ≤ finrank ℝ E) {η : E} (hη : ‖η‖ = 1) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1) 1))) :
    ∫ x : sphere (0 : E) 1, f ⟪η, (x : E)⟫ ∂uniformSphereMeasure E =
      polarConstant (finrank ℝ E) •
        ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2) • f t := by
  have hmap := map_inner_uniformSphereMeasure_eq_withDensity hd hη
  rw [← integral_map (φ := fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫) (by fun_prop), hmap,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (ae_restrict_Ioo_polarDensity_nonneg hd), ← integral_smul]
  · simp only [smul_smul]
  · rw [hmap]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)

/-- **Integrability in the polar angle.** In dimension `d ≥ 2`, for a unit vector `η` and a
function `f` that is almost everywhere strongly measurable on `(-1, 1)`, the function
`x ↦ f(⟪η, x⟫)` is integrable for the uniform law on the sphere exactly when
`t ↦ (1 - t²)^{(d-3)/2} f(t)` is integrable on `(-1, 1)`. -/
theorem integrable_comp_inner_uniformSphereMeasure_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hd : 2 ≤ finrank ℝ E) {η : E} (hη : ‖η‖ = 1) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1) 1))) :
    Integrable (fun x : sphere (0 : E) 1 ↦ f ⟪η, (x : E)⟫) (uniformSphereMeasure E) ↔
      IntegrableOn (fun t ↦ (1 - t ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2) • f t)
        (Ioo (-1) 1) := by
  have hmap := map_inner_uniformSphereMeasure_eq_withDensity hd hη
  have hf' : AEStronglyMeasurable f
      ((uniformSphereMeasure E).map fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫) := by
    rw [hmap]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← Function.comp_def f, ← integrable_map_measure hf' (by fun_prop), hmap,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
      (ae_restrict_Ioo_polarDensity_nonneg hd), IntegrableOn]
  simp only [← smul_smul]
  exact integrable_smul_iff (polarConstant_pos hd).ne' _

/-- **The polar-angle density has total mass one.** For `n ≥ 2`,
`c_n ∫_{-1}^{1} (1 - t²)^{(n-3)/2} dt = 1`, with `c_n = polarConstant n`. -/
theorem polarConstant_mul_integral_one_sub_sq_rpow {n : ℕ} (hn : 2 ≤ n) :
    polarConstant n * ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have h := integral_comp_inner_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin n))
    (by simpa using hn) (η := EuclideanSpace.single ⟨0, by omega⟩ 1) (by simp)
    (f := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
  simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, mul_one, integral_const,
    probReal_univ] using h.symm

end TauCeti.Probability
