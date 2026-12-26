/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm

/-!
# The mean absolute value of a linear observable on the unit sphere

Let `E` be a real inner product space of finite dimension `d` and let `σ` be the uniform law on
its unit sphere. For every `v : E`,

`∫ |⟪v, u⟫| dσ(u) = m_d ‖v‖`, where `m_d = Γ(d / 2) / (√π Γ((d + 1) / 2))`

(`TauCeti.Probability.sphereAbsMean`). Thus `m_d` is the average of `|⟪e, u⟫|` over the sphere
for a unit vector `e`. The values are `m_1 = 1`, `m_2 = 2 / π` and `m_3 = 1 / 2`
(`TauCeti.Probability.sphereAbsMean_one`, `sphereAbsMean_two`, `sphereAbsMean_three`). In
dimension zero the sphere is empty, `σ = 0`, and `m_0 = 0` since `Γ(0) = 0` in Mathlib
(`TauCeti.Probability.sphereAbsMean_zero`).

The proof uses the polar factorization of the standard Gaussian law
(`TauCeti.Probability.integral_uniformSphereMeasure_of_posHomog`): the spherical average of the
positively homogeneous function `|⟪v, ·⟫|` is its Gaussian mean `√(2 / π) ‖v‖` divided by the
chi mean `√2 Γ((d + 1) / 2) / Γ(d / 2)`.

## Main definitions

* `TauCeti.Probability.sphereAbsMean n`: the constant `Γ(n / 2) / (√π Γ((n + 1) / 2))`.

## Main statements

* `TauCeti.Probability.integral_abs_inner_uniformSphereMeasure`:
  `∫ |⟪v, u⟫| dσ(u) = sphereAbsMean d * ‖v‖`.
* `TauCeti.Probability.lintegral_lintegral_enorm_inner_uniformSphereMeasure`: the average over `u`
  of `∫⁻ ‖⟪g, u⟫‖ₑ dμ` is `sphereAbsMean d` times `∫⁻ ‖g‖ₑ dμ`, for a vector field `g`.
* `TauCeti.Probability.integral_sum_mul_abs_inner_uniformSphereMeasure`:
  `∫ ∑ i ∈ s, c i |⟪v i, u⟫| dσ(u) = sphereAbsMean d * ∑ i ∈ s, c i ‖v i‖`.
* `TauCeti.Probability.sphereAbsMean_zero`, `sphereAbsMean_one`, `sphereAbsMean_two`,
  `sphereAbsMean_three`: the values `m_0 = 0`, `m_1 = 1`, `m_2 = 2 / π` and `m_3 = 1 / 2`.
* `TauCeti.Probability.sphereAbsMean_nonneg`, `sphereAbsMean_pos`: `0 ≤ m_n`, and `0 < m_n`
  for `0 < n`.

-/

public section

noncomputable section

open MeasureTheory Metric Module ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The constant `m_n = Γ(n / 2) / (√π Γ((n + 1) / 2))`. It is the average of `|⟪e, u⟫|` over the
unit sphere of an `n`-dimensional real inner product space, for a unit vector `e`
(`TauCeti.Probability.integral_abs_inner_uniformSphereMeasure`). Since `Γ(0) = 0` in Mathlib,
`m_0 = 0` (`TauCeti.Probability.sphereAbsMean_zero`). -/
def sphereAbsMean (n : ℕ) : ℝ :=
  Gamma (n / 2) / (√π * Gamma ((n + 1) / 2))

/-- The defining formula for `sphereAbsMean`. -/
theorem sphereAbsMean_def (n : ℕ) :
    sphereAbsMean n = Gamma (n / 2) / (√π * Gamma ((n + 1) / 2)) := (rfl)

/-- The constant `m_n` is nonnegative. -/
theorem sphereAbsMean_nonneg (n : ℕ) : 0 ≤ sphereAbsMean n := by
  rw [sphereAbsMean_def]
  positivity

/-- The constant `m_n` is positive in positive dimension. -/
theorem sphereAbsMean_pos {n : ℕ} (hn : 0 < n) : 0 < sphereAbsMean n := by
  rw [sphereAbsMean_def]
  exact div_pos (Gamma_pos_of_pos (half_pos (Nat.cast_pos.2 hn)))
    (mul_pos (sqrt_pos.2 pi_pos) (Gamma_pos_of_pos (by positivity)))

/-- The value `m_0 = 0`, since `Γ(0) = 0` in Mathlib. -/
@[simp] theorem sphereAbsMean_zero : sphereAbsMean 0 = 0 := by
  simp [sphereAbsMean_def, Gamma_zero]

/-- The value `m_1 = 1`. -/
@[simp] theorem sphereAbsMean_one : sphereAbsMean 1 = 1 := by
  have h : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  rw [sphereAbsMean_def, h, Gamma_one, mul_one, Nat.cast_one, Gamma_one_half_eq]
  exact div_self (sqrt_pos.2 pi_pos).ne'

/-- The value `m_2 = 2 / π`. -/
@[simp] theorem sphereAbsMean_two : sphereAbsMean 2 = 2 / π := by
  have hπ : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h₁ : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h₂ : (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
  rw [sphereAbsMean_def, h₁, h₂, Gamma_one, Gamma_three_halves]
  field_simp
  rw [sq_sqrt pi_pos.le]

/-- The value `m_3 = 1 / 2`. -/
@[simp] theorem sphereAbsMean_three : sphereAbsMean 3 = 1 / 2 := by
  have hπ : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h₁ : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
  have h₂ : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  rw [sphereAbsMean_def, h₁, h₂, Gamma_two, Gamma_three_halves]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The average of `|⟪v, u⟫|` over the unit sphere for the uniform law is `m_d ‖v‖`, where
`d = finrank ℝ E` and `m_d = sphereAbsMean d`. This includes dimension zero, where both sides
vanish. -/
theorem integral_abs_inner_uniformSphereMeasure (v : E) :
    ∫ u : sphere (0 : E) 1, |⟪v, (u : E)⟫| ∂uniformSphereMeasure E =
      sphereAbsMean (finrank ℝ E) * ‖v‖ := by
  have hhom {r : ℝ} (hr : 0 < r) (x : E) : |⟪v, r • x⟫| = r • |⟪v, x⟫| := by
    rw [inner_smul_right, abs_mul, abs_of_pos hr, smul_eq_mul]
  have hchi : ∫ r, r ∂chiMeasure (finrank ℝ E) 1 =
      √2 * Gamma ((finrank ℝ E + 1) / 2) / Gamma (finrank ℝ E / 2) := by
    rw [integral_id_chiMeasure (Nat.cast_nonneg _) one_pos, one_mul]
  have hgauss : ∫ x, |⟪v, x⟫| ∂stdGaussian E = √2 / √π * ‖v‖ := by
    rw [integral_abs_inner_stdGaussian, sqrt_div' _ pi_pos.le]
  calc ∫ u : sphere (0 : E) 1, |⟪v, (u : E)⟫| ∂uniformSphereMeasure E
      = (∫ r, r ∂chiMeasure (finrank ℝ E) 1)⁻¹ * ∫ x, |⟪v, x⟫| ∂stdGaussian E := by
        rw [integral_uniformSphereMeasure_of_posHomog (f := fun x : E ↦ |⟪v, x⟫|) hhom,
          smul_eq_mul]
    _ = sphereAbsMean (finrank ℝ E) * ‖v‖ := by
        rw [hchi, hgauss, sphereAbsMean_def]
        field_simp

/-- The average of `|⟪v, u⟫|` over the unit sphere for the uniform law, as a lower integral. -/
theorem lintegral_enorm_inner_uniformSphereMeasure (v : E) :
    ∫⁻ u : sphere (0 : E) 1, ‖⟪v, (u : E)⟫‖ₑ ∂uniformSphereMeasure E =
      ENNReal.ofReal (sphereAbsMean (finrank ℝ E)) * ‖v‖ₑ := by
  have hint : Integrable (fun u : sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫|) (uniformSphereMeasure E) :=
    Continuous.integrable_uniformSphereMeasure (g := fun u : E ↦ |⟪v, u⟫|) (by fun_prop)
  simp only [← ofReal_norm, norm_eq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _),
    integral_abs_inner_uniformSphereMeasure, ENNReal.ofReal_mul (sphereAbsMean_nonneg _)]

/-- The average over the directions `u` of the `L¹` seminorm of the projection `⟪g, u⟫` of a vector
field `g` is `m_d` times the `L¹` seminorm of `g`, where `d = finrank ℝ E` and
`m_d = sphereAbsMean d`. Both sides may be infinite. -/
theorem lintegral_lintegral_enorm_inner_uniformSphereMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {g : α → E} (hg : AEMeasurable g μ) :
    ∫⁻ u : sphere (0 : E) 1, ∫⁻ t, ‖⟪g t, (u : E)⟫‖ₑ ∂μ ∂uniformSphereMeasure E =
      ENNReal.ofReal (sphereAbsMean (finrank ℝ E)) * ∫⁻ t, ‖g t‖ₑ ∂μ := by
  have hmeas : AEMeasurable (fun q : sphere (0 : E) 1 × α ↦ ‖⟪g q.2, (q.1 : E)⟫‖ₑ)
      ((uniformSphereMeasure E).prod μ) :=
    (AEMeasurable.inner hg.comp_snd (measurable_subtypeVal.comp measurable_fst).aemeasurable).eNorm
  rw [lintegral_lintegral_swap hmeas]
  simp only [lintegral_enorm_inner_uniformSphereMeasure]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The average of `u ↦ ∑ i ∈ s, c i |⟪v i, u⟫|` over the unit sphere for the uniform law is
`m_d ∑ i ∈ s, c i ‖v i‖`, where `d = finrank ℝ E` and `m_d = sphereAbsMean d`. -/
theorem integral_sum_mul_abs_inner_uniformSphereMeasure {ι : Type*} (s : Finset ι) (v : ι → E)
    (c : ι → ℝ) :
    ∫ u : sphere (0 : E) 1, ∑ i ∈ s, c i * |⟪v i, (u : E)⟫| ∂uniformSphereMeasure E =
      sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, c i * ‖v i‖ := by
  rw [integral_finsetSum (f := fun i (u : sphere (0 : E) 1) ↦ c i * |⟪v i, (u : E)⟫|) _
    fun i _ ↦ Continuous.integrable_uniformSphereMeasure (g := fun u : E ↦ c i * |⟪v i, u⟫|)
      (by fun_prop)]
  simp only [integral_const_mul, integral_abs_inner_uniformSphereMeasure, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The spherical weight `⟪v, u⟫ / sphereAbsMean d` has total variation `‖v‖`.
In particular, unit vectors give weights of total variation one. This includes dimension zero,
where both the weight and the norm of `v` vanish. -/
theorem integral_abs_inner_div_sphereAbsMean (v : E) :
    (∫ u : sphere (0 : E) 1,
      |⟪v, (u : E)⟫ / sphereAbsMean (finrank ℝ E)| ∂uniformSphereMeasure E) = ‖v‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain rfl := Subsingleton.elim v 0
    simp
  have hm := sphereAbsMean_pos (Module.finrank_pos (R := ℝ) (M := E))
  simp_rw [abs_div, abs_of_pos hm]
  rw [integral_div, integral_abs_inner_uniformSphereMeasure, mul_div_cancel_left₀ _ hm.ne']

end TauCeti.Probability
