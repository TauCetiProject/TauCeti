/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Matern
public import TauCeti.Probability.Distributions.MultivariateT.Basic
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Distributions.MultivariateT.GaussianLimit
import TauCeti.Probability.Distributions.MultivariateT.PDF

/-!
# The spectral measure of the Matérn correlation

For a smoothness `ν > 0` and a scale `θ > 0`, the Matérn spectral measure on `ℝ^d` has the density
`Γ(ν + d/2) / (Γ(ν) π^{d/2}) θ^d (1 + θ² ‖ω‖²)^{-ν - d/2}` with respect to Lebesgue measure. It is a
probability measure, and its characteristic function is the Matérn correlation
`h ↦ φ_{ν,θ}(‖h‖)`, in every dimension `d`.

The Matérn spectral measure is the centred multivariate t law with `2 ν` degrees of freedom and
scale matrix `(2 ν θ²)⁻¹ • 1`. Both facts above follow from this: the t law is a mixture of
centred Gaussian laws over a gamma-distributed precision, so its characteristic function is the
same mixture of Gaussian functions, and this mixture is the Macdonald integral for `K_ν`,
`φ_{ν,θ}(t) = E exp (-t² / (4 θ² V))` with `V` of law `Γ(ν, 1)`. The convergence of t laws to a
Gaussian law for large degrees of freedom gives the Gaussian limit
`φ_{ν,1/(2√ν)}(t) → exp (-t²)` as `ν → ∞`.

## Main definitions

* `TauCeti.maternSpectralDensity`, `TauCeti.maternSpectralMeasure`: the Matérn spectral density
  and the Matérn spectral measure on `EuclideanSpace ℝ (Fin d)`.

## Main results

* `TauCeti.maternCorrelation_eq_integral_gammaMeasure`: the Matérn correlation is a gamma mixture
  of Gaussian functions.
* `TauCeti.maternSpectralMeasure_eq_multivariateTMeasure`: the Matérn spectral measure is a
  multivariate t law.
* `TauCeti.isProbabilityMeasure_maternSpectralMeasure`, `TauCeti.charFun_maternSpectralMeasure`:
  the Matérn spectral measure is a probability measure with characteristic function
  `φ_{ν,θ}(‖h‖)`.
* `TauCeti.tendsto_maternCorrelation_gaussian`: the Gaussian limit.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, (14),
  p. 31, (32), p. 49, and p. 50.
* T. Gneiting and P. Guttorp, Continuous parameter stochastic process theory, in *Handbook of
  Spatial Statistics* (A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp, eds.), CRC Press,
  2010, (2.13) and p. 24.

The statements, and the route through the gamma mixture, are adapted from
`maternCorrelation_eq_integral_gammaMeasure`, `charFun_maternSpectralMeasure` and
`tendsto_maternCorrelation_gaussian` of B. Braams, `lean-MSSS`, file
`MSSS/RandomFields/Matern/Basic.lean` (<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped Topology

namespace TauCeti

/-! ### The gamma mixture -/

/-- **The Matérn correlation is a gamma mixture of Gaussian functions**: for `ν, θ > 0`,
`φ_{ν,θ}(t) = E exp (-t² / (4 θ² V))`, where `V` has the gamma law of shape `ν` and rate `1`. -/
theorem maternCorrelation_eq_integral_gammaMeasure {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (t : ℝ) :
    maternCorrelation ν θ t =
      ∫ u, Real.exp (-(t ^ 2 / (4 * θ ^ 2 * u))) ∂gammaMeasure ν 1 := by
  have := isProbabilityMeasure_gammaMeasure hν one_pos
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hx : 0 < |t| / θ := div_pos (abs_pos.2 ht) hθ
  have hpow : 2 ^ (1 - ν) * (|t| / θ) ^ ν * ((|t| / θ / 2) ^ (-ν) / 2) = 1 := by
    simp only [Real.rpow_sub two_pos, Real.rpow_one,
      Real.rpow_neg (by positivity : 0 ≤ |t| / θ / 2),
      Real.div_rpow hx.le zero_le_two]
    field_simp
  rw [maternCorrelation_of_ne_zero ν θ ht, Complex.re_positiveAxisBesselK_ofReal_eq_integral ν hx,
    integral_gammaMeasure_eq_integral_Ioi hν one_pos]
  have hexp (s : ℝ) : Real.exp (-(s + (|t| / θ) ^ 2 / 4 / s)) =
      Real.exp (-(1 * s)) * Real.exp (-(t ^ 2 / (4 * θ ^ 2 * s))) := by
    rw [← Real.exp_add, div_pow, sq_abs]
    congr 1
    ring
  simp only [hexp, Real.one_rpow, smul_eq_mul, mul_assoc, one_div, integral_const_mul]
  generalize integral (volume.restrict (Ioi (0 : ℝ))) (_ : ℝ → ℝ) = I
  linear_combination (Real.Gamma ν)⁻¹ * I * hpow

/-! ### The spectral measure -/

/-- The **Matérn spectral density** on `ℝ^d`,
`Γ(ν + d/2) / (Γ(ν) π^{d/2}) θ^d (1 + θ² ‖ω‖²)^{-ν - d/2}`. It is used for `ν, θ > 0`. -/
def maternSpectralDensity (ν θ : ℝ) (d : ℕ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.Gamma (ν + d / 2) / (Real.Gamma ν * Real.pi ^ ((d : ℝ) / 2)) * θ ^ d *
    (1 + θ ^ 2 * ‖ω‖ ^ 2) ^ (-ν - d / 2)

/-- The defining formula of the Matérn spectral density. -/
theorem maternSpectralDensity_def (ν θ : ℝ) (d : ℕ) (ω : EuclideanSpace ℝ (Fin d)) :
    maternSpectralDensity ν θ d ω =
      Real.Gamma (ν + d / 2) / (Real.Gamma ν * Real.pi ^ ((d : ℝ) / 2)) * θ ^ d *
        (1 + θ ^ 2 * ‖ω‖ ^ 2) ^ (-ν - d / 2) :=
  (rfl)

/-- The Matérn spectral density is positive for `ν, θ > 0`. -/
theorem maternSpectralDensity_pos {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (d : ℕ)
    (ω : EuclideanSpace ℝ (Fin d)) : 0 < maternSpectralDensity ν θ d ω := by
  rw [maternSpectralDensity_def]
  positivity

/-- The Matérn spectral density is continuous. -/
@[fun_prop]
theorem continuous_maternSpectralDensity (ν θ : ℝ) (d : ℕ) :
    Continuous (maternSpectralDensity ν θ d) := by
  simp only [funext (maternSpectralDensity_def ν θ d)]
  have h (ω : EuclideanSpace ℝ (Fin d)) : 1 + θ ^ 2 * ‖ω‖ ^ 2 ≠ 0 := by positivity
  exact continuous_const.mul <|
    Continuous.rpow_const (by fun_prop) fun ω ↦ Or.inl (h ω)

/-- The **Matérn spectral measure** on `ℝ^d`: the measure with density `maternSpectralDensity ν θ d`
with respect to Lebesgue measure. -/
def maternSpectralMeasure (ν θ : ℝ) (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun ω ↦ ENNReal.ofReal (maternSpectralDensity ν θ d ω)

/-- The defining formula of the Matérn spectral measure. -/
theorem maternSpectralMeasure_def (ν θ : ℝ) (d : ℕ) :
    maternSpectralMeasure ν θ d =
      volume.withDensity fun ω ↦ ENNReal.ofReal (maternSpectralDensity ν θ d ω) :=
  (rfl)

/-- **The Matérn spectral measure is a multivariate t law**: for `ν, θ > 0` it is the centred
multivariate t law with `2 ν` degrees of freedom and scale matrix `(2 ν θ²)⁻¹ • 1`. -/
theorem maternSpectralMeasure_eq_multivariateTMeasure {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ)
    (d : ℕ) :
    maternSpectralMeasure ν θ d = multivariateTMeasure 0 ((2 * ν * θ ^ 2)⁻¹ • 1) (2 * ν) := by
  set s : ℝ := (2 * ν * θ ^ 2)⁻¹ with hsdef
  have hs : 0 < s := by positivity
  have hS : (s • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hs
  have hn : 0 < 2 * ν := by positivity
  rw [maternSpectralMeasure_def, multivariateTMeasure_eq_withDensity _ hn hS]
  congr 1
  funext ω
  rw [multivariateTPDF_eq_ofReal, multivariateTPDFReal_of_posDef _ hn hS,
    maternSpectralDensity_def, Fintype.card_fin, sub_zero]
  -- The quadratic form of the t density is `θ² ‖ω‖²`.
  have hinv : (s • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = s⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_left_inv <| by
      rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hs.ne', one_smul]
  have hquad : inner ℝ ω ((s • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin ω) / (2 * ν) =
      θ ^ 2 * ‖ω‖ ^ 2 := by
    rw [hinv]
    simp only [hsdef, mul_inv_rev, inv_inv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, real_inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_real_eq_id]
    field_simp
  -- The determinant of the scale matrix contributes the factor `θ ^ d`.
  have hdet : (2 * ν * Real.pi) ^ ((d : ℝ) / 2) * √(s • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
      Real.pi ^ ((d : ℝ) / 2) / θ ^ d := by
    have hθd : (θ ^ 2) ^ ((d : ℝ) / 2) = θ ^ d := by
      simp [← Real.rpow_natCast_mul hθ.le, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul hs.le, mul_one_div]
    rw [← Real.mul_rpow (by positivity) hs.le, ← hθd,
      ← Real.div_rpow Real.pi_pos.le (by positivity), hsdef]
    congr 1
    field_simp
  rw [hquad, mul_assoc (Real.Gamma _), hdet]
  have hhalf : (2 * ν + d) / 2 = ν + d / 2 := by ring
  rw [hhalf, mul_div_cancel_left₀ _ two_ne_zero, neg_add']
  congr 2
  field_simp

/-- The Matérn spectral measure is a probability measure for `ν, θ > 0`. -/
theorem isProbabilityMeasure_maternSpectralMeasure {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (d : ℕ) :
    IsProbabilityMeasure (maternSpectralMeasure ν θ d) := by
  rw [maternSpectralMeasure_eq_multivariateTMeasure hν hθ]
  exact isProbabilityMeasure_multivariateTMeasure _ (by positivity)
    (Matrix.PosSemidef.one.smul (by positivity))

/-- **The characteristic function of the Matérn spectral measure is the Matérn correlation**: for
`ν, θ > 0` and every dimension `d` it is `h ↦ φ_{ν,θ}(‖h‖)`. -/
theorem charFun_maternSpectralMeasure {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (d : ℕ)
    (h : EuclideanSpace ℝ (Fin d)) :
    charFun (maternSpectralMeasure ν θ d) h = (maternCorrelation ν θ ‖h‖ : ℂ) := by
  have := isProbabilityMeasure_maternSpectralMeasure hν hθ d
  have hS : ((2 * θ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  -- The spectral measure is a mixture of centred Gaussian laws over a gamma precision.
  have hmix : maternSpectralMeasure ν θ d = (gammaMeasure ν 1).bind fun u ↦
      multivariateGaussian 0 (u⁻¹ • (2 * θ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have h := multivariateTMeasure_smul_eq_bind_gammaMeasure (0 : EuclideanSpace ℝ (Fin d)) hS
      (mul_pos two_pos hν) two_pos
    rw [mul_div_cancel_left₀ _ two_ne_zero, div_self two_ne_zero, smul_smul] at h
    rw [maternSpectralMeasure_eq_multivariateTMeasure hν hθ, ← h]
    congr 2
    field_simp
  have hmeas := (measurable_multivariateGaussian_inv_smul (0 : EuclideanSpace ℝ (Fin d))
    ((2 * θ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).aemeasurable (μ := gammaMeasure ν 1)
  rw [hmix] at this ⊢
  rw [Measure.charFun_bind _ hmeas, maternCorrelation_eq_integral_gammaMeasure hν hθ,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_gammaMeasure ν 1] with u hu
  rw [smul_smul, charFun_multivariateGaussian_smul_one _ (by positivity)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring

/-! ### The Gaussian limit -/

/-- **The Gaussian limit of the Matérn correlation**: for the scale `θ = 1 / (2 √ν)`,
`φ_{ν,θ}(t) → exp (-t²)` as `ν → ∞`. -/
theorem tendsto_maternCorrelation_gaussian (t : ℝ) :
    Tendsto (fun ν ↦ maternCorrelation ν (1 / (2 * √ν)) t) atTop (𝓝 (Real.exp (-t ^ 2))) := by
  have hS : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul zero_le_two
  let h : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
  have hh : ‖h‖ ^ 2 = t ^ 2 := by simp [h]
  -- Weak convergence of the t laws with scale `2 • 1` gives convergence of `φ_{ν/2,1/√(2ν)}`.
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1
    (tendsto_multivariateTMeasure_atTop (0 : EuclideanSpace ℝ (Fin 1)) hS)
    (BoundedContinuousFunction.innerProbChar h)
  simp only [← charFun_eq_integral_innerProbChar] at hlim
  have hlim' := (tendsto_comp_val_Ioi_atTop (f := fun n ↦
    charFun (multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 1)) ((2 : ℝ) • 1) n) h)).1 hlim
  have hval : charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) ((2 : ℝ) • 1)) h =
      (Real.exp (-t ^ 2) : ℂ) := by
    rw [charFun_multivariateGaussian_smul_one _ zero_le_two, ← Complex.ofReal_pow, hh]
    simp
  have hre := ((Complex.continuous_re.tendsto _).comp hlim').comp
    (tendsto_id.const_mul_atTop two_pos)
  rw [Measure.coe_toProbabilityMeasure, hval, Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ν hν
  have hθ : 0 < 1 / (2 * √ν) := by positivity
  have hscale : (2 * ν * (1 / (2 * √ν)) ^ 2)⁻¹ = 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hν.le]
    field_simp
  have hchar := charFun_maternSpectralMeasure hν hθ 1 h
  rw [maternSpectralMeasure_eq_multivariateTMeasure hν hθ, hscale] at hchar
  have hnorm : ‖h‖ = |t| := by simp [h]
  rw [hnorm, maternCorrelation_abs] at hchar
  simp [hchar]

end TauCeti
