/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Tilted

/-!
# Gaussian constructions of chi laws

The norm of a standard Gaussian vector in a finite-dimensional real inner product space has
the chi law with degrees of freedom equal to the dimension. Multiplying that norm by a positive
scale gives the corresponding scaled chi law. Dimension zero is included and gives a point mass
at zero.

The squared radius has the corresponding chi-squared law, also in dimension zero, so the second
moment of a standard Gaussian vector is the dimension; in lower Lebesgue integral form,
`lintegral_ofReal_add_mul_norm_sq_stdGaussian` averages `C + K * ‖x‖ ^ 2` for `C, K ≥ 0`. The mean
radius of a standard Gaussian vector is at most the square root of the dimension.

In positive dimension `n`, the real power `‖x‖ₑ ^ q` of a standard Gaussian vector has finite
expectation exactly when `-n < q`
(`TauCeti.Probability.lintegral_enorm_rpow_stdGaussian_lt_top_iff`); negative powers of this kind
bound the expected energy of Gaussian images of measures.

The mean norm is the chi mean, which in dimension `k ≥ 1` lies strictly between
`√(k - 1)` and `√k` (`TauCeti.Probability.integral_norm_stdGaussian_mem_Ioo`). In every
dimension, including `0`, it is at least `√k - 1`
(`TauCeti.Probability.sqrt_sub_one_le_integral_norm_stdGaussian`). The gap between `√k` and the
mean norm does not increase with the dimension `k ≥ 1`, so for dimensions `1 ≤ dim F ≤ dim E` the
mean norms differ by at least `√(dim E) - √(dim F)`
(`TauCeti.Probability.sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub`).

For independent centered real Gaussians with common positive variance, the Euclidean norm has
scale equal to the square root of that variance. Dimensions one, two, and three give the
half-normal, Rayleigh, and Maxwell–Boltzmann constructions, respectively. The scalar
absolute-value identity is also provided directly. These identifications allow the density,
moments, and quantiles of chi laws to be used for Gaussian radii. The half-normal
moment-generating function `E[exp (u * |Z|)] = 2 * exp (u ^ 2 / 2) * Φ(u)`, for a standard
Gaussian `Z` and `Φ = cdf (gaussianReal 0 1)`, is computed from the Gaussian tilting identity
`gaussianPDFReal_mul_exp_div_mgf`.

The proofs reuse `map_sum_sq_pi_gaussianReal` and Mathlib's orthonormal-basis representation
`stdGaussian_eq_map_pi_orthonormalBasis`.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  second edition, Wiley, 1994, chapter 18.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Proposition 8.1, (8.1) and (8.2), p. 202 (the strict bounds on the mean norm).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti.Probability

section InnerProductSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The radius of a standard Gaussian vector has the unit-scale chi law, including in
dimension zero. -/
@[simp]
theorem stdGaussian_map_norm :
    (stdGaussian E).map (fun x ↦ ‖x‖) = chiMeasure (Module.finrank ℝ E) 1 := by
  let b := stdOrthonormalBasis ℝ E
  have hsq : (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1).map
      (fun x ↦ ∑ i, x i ^ 2) = chiSquaredMeasure (Module.finrank ℝ E) := by
    simpa using map_sum_sq_pi_gaussianReal (ι := Fin (Module.finrank ℝ E)) 1
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (by fun_prop) (by fun_prop), chiMeasure_of_scale_pos zero_lt_one,
    ← hsq, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, one_mul]
  rw [b.sum_repr_symm (WithLp.toLp 2 x), b.repr.symm.norm_map,
    ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x), Real.sqrt_sq (norm_nonneg _)]

/-- A positive multiple of a standard Gaussian radius has the chi law with that scale. -/
@[simp]
theorem stdGaussian_map_const_mul_norm {s : ℝ} (hs : 0 < s) :
    (stdGaussian E).map (fun x ↦ s * ‖x‖) = chiMeasure (Module.finrank ℝ E) s := by
  have h := congrArg (fun μ : Measure ℝ ↦ μ.map (fun x ↦ s * x)) (stdGaussian_map_norm E)
  rw [Measure.map_map (by fun_prop) (by fun_prop), chiMeasure_map_const_mul hs, mul_one] at h
  exact h

/-- In positive dimension `n`, the real power `‖x‖ₑ ^ q` of a standard Gaussian vector has finite
expectation exactly when `-n < q`. For `q < 0` the integrand is `∞` at the origin, which is a null
point. In dimension zero the standard Gaussian is the unit mass at `0`, and the expectation is
finite exactly when `q ≥ 0`. -/
theorem lintegral_enorm_rpow_stdGaussian_lt_top_iff (hE : 0 < Module.finrank ℝ E) (q : ℝ) :
    ∫⁻ x, ‖x‖ₑ ^ q ∂stdGaussian E < ∞ ↔ -(Module.finrank ℝ E : ℝ) < q := by
  have hk : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  have hmap : ∫⁻ x, ‖x‖ₑ ^ q ∂stdGaussian E =
      ∫⁻ r, ENNReal.ofReal (r ^ q) ∂chiMeasure (Module.finrank ℝ E) 1 := by
    calc ∫⁻ x, ‖x‖ₑ ^ q ∂stdGaussian E = ∫⁻ x, ENNReal.ofReal ‖x‖ ^ q ∂stdGaussian E := by
          simp only [ofReal_norm]
      _ = ∫⁻ r, ENNReal.ofReal r ^ q ∂chiMeasure (Module.finrank ℝ E) 1 := by
          rw [← stdGaussian_map_norm E, lintegral_map (by fun_prop) (by fun_prop)]
      _ = _ := lintegral_congr_ae <| by
          filter_upwards [ae_pos_chiMeasure hk] with r hr using ENNReal.ofReal_rpow_of_pos hr
  rw [hmap, ← hasFiniteIntegral_iff_ofReal, ← integrable_rpow_chiMeasure_iff hk one_pos q]
  · exact ⟨fun h ↦ ⟨by fun_prop, h⟩, fun h ↦ h.2⟩
  · filter_upwards [ae_pos_chiMeasure hk] with r hr using Real.rpow_nonneg hr.le q

variable {E} in
/-- For `σ ≠ 0`, the norm of `σ Z` has the chi law with `finrank ℝ E` degrees of freedom and
scale `|σ|`, including in dimension zero. -/
theorem map_norm_smul_stdGaussian {σ : ℝ} (hσ : σ ≠ 0) :
    ((stdGaussian E).map (σ • ·)).map (fun x ↦ ‖x‖) = chiMeasure (Module.finrank ℝ E) |σ| := by
  rw [Measure.map_map measurable_norm (by fun_prop)]
  simpa only [Function.comp_def, norm_smul, Real.norm_eq_abs] using
    stdGaussian_map_const_mul_norm E (abs_pos.mpr hσ)

end InnerProductSpace

/-- The squared norm of a standard Gaussian has chi-squared law with one degree of freedom
per dimension, including dimension zero. -/
@[simp]
theorem stdGaussian_map_norm_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).map (fun x ↦ ‖x‖ ^ 2) = chiSquaredMeasure (Module.finrank ℝ E) := by
  have h := congrArg (fun μ : Measure ℝ ↦ μ.map (fun x ↦ x ^ 2)) (stdGaussian_map_norm E)
  rw [Measure.map_map (by fun_prop) (by fun_prop), chiMeasure_map_sq zero_lt_one] at h
  simpa only [one_pow, one_mul, Measure.map_id', Function.comp_def] using h

/-- The second moment of a standard Gaussian vector is the dimension. -/
@[simp]
theorem integral_norm_sq_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫ x, ‖x‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := by
  rw [← integral_id_chiSquaredMeasure (Nat.cast_nonneg _), ← stdGaussian_map_norm_sq,
    integral_map (by fun_prop) (f := fun x ↦ x) aestronglyMeasurable_id]

/-- The average over a standard Gaussian vector `x` of `C + K * ‖x‖ ^ 2`, for `C, K ≥ 0`, is
`C + K * d`, where `d` is the dimension, as a lower Lebesgue integral. -/
theorem lintegral_ofReal_add_mul_norm_sq_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∫⁻ x, ENNReal.ofReal (C + K * ‖x‖ ^ 2) ∂stdGaussian E =
      ENNReal.ofReal (C + K * Module.finrank ℝ E) := by
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow two_ne_zero
  have hf : Integrable (fun x : E ↦ C + K * ‖x‖ ^ 2) (stdGaussian E) :=
    (integrable_const C).add (hint.const_mul K)
  rw [← ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun x ↦ by positivity), integral_add (integrable_const C)
    (hint.const_mul K), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_norm_sq_stdGaussian]

/-- The mean norm of a standard Gaussian vector is the mean of the chi law with `dim E` degrees
of freedom. -/
theorem integral_norm_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫ x, ‖x‖ ∂stdGaussian E = ∫ x, x ∂chiMeasure (Module.finrank ℝ E) 1 := by
  rw [← stdGaussian_map_norm E, integral_map (by fun_prop) (by fun_prop)]

/-- The mean radius of a standard Gaussian vector is at most the square root of the dimension. -/
theorem integral_norm_stdGaussian_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫ x, ‖x‖ ∂stdGaussian E ≤ √(Module.finrank ℝ E) := by
  rw [integral_norm_stdGaussian]
  simpa using integral_id_chiMeasure_le (k := Module.finrank ℝ E) zero_le_one

/-- **Chi means.** The mean norm `a(k)` of a standard Gaussian vector in dimension `k ≥ 1` lies
strictly between `√(k - 1)` and `√k`. -/
theorem integral_norm_stdGaussian_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : 1 ≤ Module.finrank ℝ E) :
    √((Module.finrank ℝ E : ℝ) - 1) < ∫ x, ‖x‖ ∂stdGaussian E ∧
      ∫ x, ‖x‖ ∂stdGaussian E < √(Module.finrank ℝ E : ℝ) := by
  have hk : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  rw [integral_norm_stdGaussian]
  simpa using And.intro (mul_sqrt_sub_one_lt_integral_id_chiMeasure hk one_pos)
    (integral_id_chiMeasure_lt hk one_pos)

/-- In every dimension `k`, including `0`, the mean norm of a standard Gaussian vector is at least
`√k - 1`. -/
theorem sqrt_sub_one_le_integral_norm_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    √(Module.finrank ℝ E : ℝ) - 1 ≤ ∫ x, ‖x‖ ∂stdGaussian E := by
  rw [integral_norm_stdGaussian]
  simpa using mul_sqrt_sub_le_integral_id_chiMeasure (k := Module.finrank ℝ E) zero_le_one

/-- For dimensions `1 ≤ dim F ≤ dim E`, the mean norms of standard Gaussian vectors in `E` and `F`
differ by at least `√(dim E) - √(dim F)`: the gap `√k - a(k)` between the square root of the
dimension and the mean norm `a(k)` does not increase with `k ≥ 1`. -/
theorem sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (hF : 1 ≤ Module.finrank ℝ F)
    (hFE : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    √(Module.finrank ℝ E : ℝ) - √(Module.finrank ℝ F : ℝ) ≤
      ∫ x, ‖x‖ ∂stdGaussian E - ∫ y, ‖y‖ ∂stdGaussian F := by
  have h := monotoneOn_integral_id_chiMeasure_sub_mul_sqrt 1 (a := Module.finrank ℝ F)
    (b := Module.finrank ℝ E) hF (hF.trans hFE) hFE
  simp only [one_mul] at h
  rw [integral_norm_stdGaussian, integral_norm_stdGaussian]
  linarith

/-- The second moment of a standard Gaussian vector is the dimension, as a lower integral. -/
@[simp]
theorem lintegral_enorm_sq_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := by
  have h := ofReal_integral_eq_lintegral_ofReal
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow'
    (ae_of_all _ fun x ↦ by positivity)
  simp only [id, integral_norm_sq_stdGaussian, ENNReal.ofReal_natCast] at h
  rw [h]
  exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {ι : Type*} [Fintype ι] {v : ℝ≥0}

/-- The Euclidean norm of independent centered Gaussians with common positive variance has
the chi law with one degree per coordinate and scale equal to the standard deviation.
In dimensions two and three this is the Rayleigh and Maxwell–Boltzmann construction. -/
@[simp]
theorem map_norm_pi_gaussianReal (hv : v ≠ 0) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 v).map
        (fun x ↦ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) =
      chiMeasure (Fintype.card ι) (Real.sqrt v) := by
  have hs : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  rw [chiMeasure_of_scale_pos hs]
  have h := congrArg (fun μ : Measure ℝ ↦ μ.map Real.sqrt)
    (map_sum_sq_pi_gaussianReal (ι := ι) v)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  simp only [Function.comp_def, Real.sqrt_mul v.coe_nonneg] at h
  convert h using 2
  funext x
  simpa using EuclideanSpace.norm_eq (WithLp.toLp 2 x : EuclideanSpace ℝ ι)

/-- The absolute value of a centered Gaussian with positive variance is half-normal:
it has the one-degree chi law with scale equal to the standard deviation. -/
@[simp]
theorem gaussianReal_map_abs (hv : v ≠ 0) :
    (gaussianReal 0 v).map (fun x ↦ |x|) = chiMeasure 1 (Real.sqrt v) := by
  have hnorm : (fun x : Unit → ℝ ↦ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ Unit)‖) =
      fun x ↦ |x ()| := by
    funext x
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have h := map_norm_pi_gaussianReal (ι := Unit) hv
  rw [hnorm] at h
  have hmap := Measure.map_map (μ := Measure.pi fun _ : Unit ↦ gaussianReal 0 v)
    (g := fun x : ℝ ↦ |x|) (f := fun x : Unit → ℝ ↦ x ()) (by fun_prop) (by fun_prop)
  rw [(measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 v) ()).map_eq] at hmap
  simpa only [Fintype.card_unit, Nat.cast_one] using hmap.trans h

/-- **The moment-generating function of the half-normal law.** For a standard Gaussian `Z`,
`E[exp (u * |Z|)] = 2 * exp (u ^ 2 / 2) * Φ(u)`. -/
theorem integral_exp_mul_abs_gaussianReal (u : ℝ) :
    ∫ x, Real.exp (u * |x|) ∂gaussianReal 0 1 =
      2 * Real.exp (u ^ 2 / 2) * cdf (gaussianReal 0 1) u := by
  -- Gaussian tilting: `φ(x) * exp (u * x) = exp (u ^ 2 / 2) * N(u, 1)(x)`.
  have htilt (x : ℝ) :
      gaussianPDFReal 0 1 x * Real.exp (u * x) =
        Real.exp (u ^ 2 / 2) * gaussianPDFReal u 1 x := by
    have h := gaussianPDFReal_mul_exp_div_mgf 0 1 u x
    simp only [NNReal.coe_one, zero_mul, zero_add, one_mul] at h
    rw [← h]
    field_simp
  have heven : (fun x => gaussianPDFReal 0 1 x * Real.exp (u * |x|)) =
      fun x => (fun y => gaussianPDFReal 0 1 y * Real.exp (u * y)) |x| := by
    funext x
    simp [gaussianPDFReal, sq_abs]
  simp_rw [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  rw [heven, integral_comp_abs (f := fun y => gaussianPDFReal 0 1 y * Real.exp (u * y))]
  simp_rw [htilt]
  rw [integral_const_mul, integral_Ioi_gaussianPDFReal_eq_cdf _ one_ne_zero]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
  ring

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : Ω → E}

/-- The norm of a standard Gaussian random vector has the unit-scale chi law. -/
theorem HasLaw.norm_stdGaussian (hX : HasLaw X (stdGaussian E) P) :
    HasLaw (fun ω ↦ ‖X ω‖) (chiMeasure (Module.finrank ℝ E) 1) P :=
  (HasLaw.mk (by fun_prop) (stdGaussian_map_norm E)).fun_comp hX

/-- The squared norm of a standard Gaussian random vector has chi-squared law. -/
theorem HasLaw.norm_sq_stdGaussian (hX : HasLaw X (stdGaussian E) P) :
    HasLaw (fun ω ↦ ‖X ω‖ ^ 2) (chiSquaredMeasure (Module.finrank ℝ E)) P :=
  (HasLaw.mk (by fun_prop) (stdGaussian_map_norm_sq E)).fun_comp hX

/-- A positive multiple of the norm of a standard Gaussian random vector has a scaled chi law. -/
theorem HasLaw.const_mul_norm_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    {s : ℝ} (hs : 0 < s) :
    HasLaw (fun ω ↦ s * ‖X ω‖) (chiMeasure (Module.finrank ℝ E) s) P :=
  (HasLaw.mk (by fun_prop) (stdGaussian_map_const_mul_norm E hs)).fun_comp hX

/-- Independent centered Gaussian coordinates of a common positive variance have a chi radius. -/
theorem iIndepFun.hasLaw_norm_gaussianReal {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (hindep : iIndepFun Y P) {v : ℝ≥0} (hv : v ≠ 0)
    (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ ‖(WithLp.toLp 2 (fun i ↦ Y i ω) : EuclideanSpace ℝ ι)‖)
      (chiMeasure (Fintype.card ι) (Real.sqrt v)) P :=
  (HasLaw.mk (by fun_prop) (map_norm_pi_gaussianReal hv)).fun_comp (hindep.hasLaw_pi hlaw)

/-- Taking the absolute value of a centered positive-variance Gaussian gives a half-normal law. -/
theorem HasLaw.abs_gaussianReal {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (hv : v ≠ 0) :
    HasLaw (fun ω ↦ |Y ω|) (chiMeasure 1 (Real.sqrt v)) P :=
  (HasLaw.mk (by fun_prop) (gaussianReal_map_abs hv)).fun_comp hY

end ProbabilityTheory
