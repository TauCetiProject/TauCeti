/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Entropy
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Truncation
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Bounds
import TauCeti.Analysis.ODE.DiracSystem.RealAxis
import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The Szegő condition for a square-integrable Dirac potential

Let `q` be square-integrable on `[0, ∞)`, let `w` be the density of its Neumann spectral measure
with respect to Lebesgue measure, and let `dΠ = dx / (1 + x²)`. Then `w > 0` almost everywhere,
`log w` is `Π`-integrable, and `∫ log w dΠ ≥ -2π log 2 - π ∫₀^∞ |q|²`. The same holds for the
Dirichlet spectral measure, which is the Neumann spectral measure of `-q`.

For the potential cut off to `[0, T]` the density is `|E(T, x)|⁻²`. There
`|E(T, x)| ≤ 2 |a(T, x)|`, and the non-linear Plancherel identity
`∫ log |a(T, x)| dx = (π/2) ∫₀ᵀ |q|²` gives the bound. In terms of the finite measures
`ν_T = C_*(dμ_T / (π (1 + x²)))` on the circle, `C` being the boundary Cayley map, and of
normalised arc length `σ`, it says that `klDiv σ ν_T ≤ ν_T(X) - 1 + 2 log 2 + ∫₀ᵀ |q|²`. As
`T → ∞` the measures `ν_T` converge weakly, so the lower semicontinuity of the relative entropy
bounds the divergence of `σ` from the limit, and the entropy formula
(`TauCeti.klDiv_normalizedCircleArcLength_toCircle`) turns this into the statement on `w`.

## Main results

* `TauCeti.integral_upperHalfPlanePoissonMeasure_log_norm_diracHermiteBiehler_le`:
  `∫ log |E(t, x)| dΠ ≤ π log 2 + (π/2) ∫₀ᵗ |q|²`.
* `TauCeti.klDiv_normalizedCircleArcLength_toCircle_diracSpectralMeasure_le`: the entropy bound
  for the Neumann spectral measure.
* `TauCeti.ae_pos_rnDeriv_diracSpectralMeasure`,
  `TauCeti.integrable_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure`,
  `TauCeti.le_integral_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure`: the Szegő
  condition for the Neumann spectral measure.
* `TauCeti.ae_pos_rnDeriv_diracDirichletSpectralMeasure`,
  `TauCeti.integrable_upperHalfPlanePoissonMeasure_log_rnDeriv_diracDirichletSpectralMeasure`,
  `TauCeti.le_integral_upperHalfPlanePoissonMeasure_log_rnDeriv_diracDirichletSpectralMeasure`: the
  Szegő condition for the Dirichlet spectral measure.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022), Theorem 3.
-/

public section

open Complex Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Real Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ}

/-! ### The truncated potential -/

/-- For `q` integrable on the interval between `0` and `t`, `log |E(t, ·)|` on the real axis is
integrable against `dx / (1 + x²)`. -/
theorem integrable_upperHalfPlanePoissonMeasure_log_norm_diracHermiteBiehler
    (hq : IntegrableOn q (uIcc 0 t)) :
    Integrable (fun x : ℝ ↦ Real.log ‖diracHermiteBiehler q t x‖) upperHalfPlanePoissonMeasure := by
  have h1 := exp_neg_le_norm_diracHermiteBiehler_ofReal hq
  have h0 (x : ℝ) : 0 < ‖diracHermiteBiehler q t x‖ := (Real.exp_pos _).trans_le (h1 x)
  have hc : Continuous fun x : ℝ ↦ ‖diracHermiteBiehler q t x‖ :=
    ((differentiable_diracHermiteBiehler hq).continuous.comp continuous_ofReal).norm
  refine .of_bound (hc.log fun x ↦ (h0 x).ne').aestronglyMeasurable
    |∫ s in (0 : ℝ)..t, ‖q s‖| (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.le_log_iff_exp_le (h0 x)).2 (h1 x),
    (Real.log_le_iff_le_exp (h0 x)).2 (norm_diracHermiteBiehler_ofReal_le hq x)⟩

/-- **The logarithmic integral of `E(t, ·)`.** For `q` square-integrable on `[0, t]`,
`∫ log |E(t, x)| dx / (1 + x²) ≤ π log 2 + (π/2) ∫₀ᵗ |q|²`. -/
theorem integral_upperHalfPlanePoissonMeasure_log_norm_diracHermiteBiehler_le
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    ∫ x : ℝ, Real.log ‖diracHermiteBiehler q t x‖ ∂upperHalfPlanePoissonMeasure ≤
      π * Real.log 2 + π / 2 * ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2 := by
  have hqI : IntegrableOn q (Icc 0 t) := hq.integrable one_le_two
  have hqI' : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hqI
  have ha (x : ℝ) : 1 ≤ ‖diracScatteringA q t x‖ := one_le_norm_diracScatteringA hqI ht (by simp)
  have haI := integrable_log_norm_diracScatteringA hq ht
  have haI' := integrable_upperHalfPlanePoissonMeasure_of_integrable haI
  calc ∫ x : ℝ, Real.log ‖diracHermiteBiehler q t x‖ ∂upperHalfPlanePoissonMeasure
      ≤ ∫ x : ℝ, (Real.log 2 + Real.log ‖diracScatteringA q t x‖)
          ∂upperHalfPlanePoissonMeasure := by
        refine integral_mono
          (integrable_upperHalfPlanePoissonMeasure_log_norm_diracHermiteBiehler hqI')
          ((integrable_const _).add haI') fun x ↦ ?_
        have h := norm_diracHermiteBiehler_le_two_mul (z := x) hqI ht (by simp)
        rw [ofReal_im, mul_zero, Real.exp_zero, mul_one] at h
        dsimp only
        rw [← Real.log_mul two_ne_zero (zero_lt_one.trans_le (ha x)).ne']
        exact Real.log_le_log ((Real.exp_pos _).trans_le
          (exp_neg_le_norm_diracHermiteBiehler_ofReal hqI' x)) h
    _ = π * Real.log 2 +
          ∫ x : ℝ, Real.log ‖diracScatteringA q t x‖ ∂upperHalfPlanePoissonMeasure := by
        rw [integral_add (integrable_const _) haI', integral_const, measureReal_def,
          upperHalfPlanePoissonMeasure_univ, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
    _ ≤ π * Real.log 2 + ∫ x : ℝ, Real.log ‖diracScatteringA q t x‖ := by
        exact add_le_add_right (integral_mono_measure upperHalfPlanePoissonMeasure_le_volume
          (.of_forall fun x ↦ Real.log_nonneg (ha x)) haI) _
    _ = _ := by rw [integral_log_norm_diracScatteringA hq ht]

/-- **The entropy bound for a truncated potential.** For `q` square-integrable on `[0, t]`, the
divergence of normalised arc length from the circle measure `ν_t` of the Neumann spectral measure of
the potential cut off to `[0, t]` is at most `ν_t(X) - 1 + 2 log 2 + ∫₀ᵗ |q|²`. -/
theorem klDiv_normalizedCircleArcLength_toCircle_diracSpectralMeasure_indicator_Icc_le
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    klDiv normalizedCircleArcLength ((isPoissonFinite_diracSpectralMeasure_indicator_Icc
        (hq.integrable one_le_two)).toCircle 0 : Measure Circle) ≤
      ENNReal.ofReal (((isPoissonFinite_diracSpectralMeasure_indicator_Icc
        (hq.integrable one_le_two)).toCircle 0).mass - 1 + 2 * Real.log 2 +
          ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2) := by
  have hqI : IntegrableOn q (Icc 0 t) := hq.integrable one_le_two
  have hqI' : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hqI
  have h0 (x : ℝ) : 0 < ‖diracHermiteBiehler q t x‖ :=
    (Real.exp_pos _).trans_le (exp_neg_le_norm_diracHermiteBiehler_ofReal hqI' x)
  have hw := rnDeriv_diracSpectralMeasure_indicator_Icc hqI ht
  -- The logarithm of the density is `-2 log |E(t, ·)|`.
  have hlog : (fun x ↦ Real.log
      ((diracSpectralMeasure ((Icc 0 t).indicator q)).rnDeriv volume x).toReal)
      =ᵐ[upperHalfPlanePoissonMeasure] fun x : ℝ ↦ -2 * Real.log ‖diracHermiteBiehler q t x‖ := by
    refine upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le (hw.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, ENNReal.toReal_ofReal (by positivity), Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hint := integrable_upperHalfPlanePoissonMeasure_log_norm_diracHermiteBiehler hqI'
  rw [klDiv_normalizedCircleArcLength_toCircle _ _
    (hw.mono fun x hx ↦ by
      rw [hx, ENNReal.toReal_ofReal (by positivity)]
      have := h0 x
      positivity)
    ((integrable_congr hlog).2 (hint.const_mul _)), integral_congr_ae hlog, integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_left
    (integral_upperHalfPlanePoissonMeasure_log_norm_diracHermiteBiehler_le hq ht)
    (inv_nonneg.2 Real.pi_pos.le)
  have hπ : π⁻¹ * (π * Real.log 2 + π / 2 * ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2) =
      Real.log 2 + (∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2) / 2 := by
    field_simp
  rw [hπ] at h
  linarith

/-! ### The Szegő condition -/

/-- **The entropy bound.** Let `q` be square-integrable on `[0, ∞)` with Weyl function `m`, and let
`Im m = β Im z + P[μ]` with `μ` the Neumann spectral measure. The divergence of normalised arc
length from the circle measure `C_*(dμ / (π (1 + x²))) + β δ₁` is at most
`Im m(i) - 1 + 2 log 2 + ∫₀^∞ |q|²`. By `TauCeti.coe_mass_toCircle_diracSpectralMeasure`,
`Im m(i)` is the total mass of that measure. -/
theorem klDiv_normalizedCircleArcLength_toCircle_diracSpectralMeasure_le
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {β : ℝ≥0}
    (hβ : ∀ z ∈ upperHalfPlaneSet, (diracWeylFunction q z).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z) :
    klDiv normalizedCircleArcLength ((isPoissonFinite_diracSpectralMeasure
        (hq.locallyIntegrableOn one_le_two)).toCircle β : Measure Circle) ≤
      ENNReal.ofReal ((diracWeylFunction q I).im - 1 + 2 * Real.log 2 +
        ∫ s in Ioi 0, ‖q s‖ ^ 2) := by
  have hqL := hq.locallyIntegrableOn one_le_two
  have hsq : IntegrableOn (fun s ↦ ‖q s‖ ^ 2) (Ioi 0) :=
    IntegrableOn.mono_set (hq.integrable_norm_pow two_ne_zero) Ioi_subset_Ici_self
  -- The bounds for the truncated potentials converge.
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
    ((((tendsto_coe_mass_toCircle_diracSpectralMeasure_indicator_Icc hqL).sub_const 1).add_const
      (2 * Real.log 2)).add (intervalIntegral_tendsto_integral_Ioi 0 hsq tendsto_id))
  let σ : FiniteMeasure Circle := ⟨normalizedCircleArcLength, inferInstance⟩
  have hν := (tendsto_const_nhds (x := σ)).prodMk_nhds
    (tendsto_toCircle_diracSpectralMeasure_indicator_Icc hqL hβ)
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ge_of_tendsto hlim ?_
  filter_upwards [hν.eventually (lowerSemicontinuous_klDiv_finiteMeasure _ y hy),
    eventually_ge_atTop 0] with T hT hT0
  exact hT.le.trans
    (klDiv_normalizedCircleArcLength_toCircle_diracSpectralMeasure_indicator_Icc_le
      (hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) hT0)

/-- The three parts of the Szegő condition for the Neumann spectral measure. -/
private theorem szego_diracSpectralMeasure (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    ((∀ᵐ x, 0 < ((diracSpectralMeasure q).rnDeriv volume x).toReal) ∧
      Integrable (fun x ↦ Real.log ((diracSpectralMeasure q).rnDeriv volume x).toReal)
        upperHalfPlanePoissonMeasure) ∧
      -(2 * π * Real.log 2) - π * ∫ s in Ioi 0, ‖q s‖ ^ 2 ≤
        ∫ x, Real.log ((diracSpectralMeasure q).rnDeriv volume x).toReal
          ∂upperHalfPlanePoissonMeasure := by
  have hqL := hq.locallyIntegrableOn one_le_two
  obtain ⟨β, hβ⟩ := exists_im_diracWeylFunction_eq hqL
  have hle := klDiv_normalizedCircleArcLength_toCircle_diracSpectralMeasure_le hq hβ
  have hfin := not_not.1 (mt (klDiv_normalizedCircleArcLength_toCircle_eq_top_iff _ _).2
    (hle.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hfin, ?_⟩
  have hm : 0 < (diracWeylFunction q I).im := im_diracWeylFunction_pos hqL (by simp)
  have hK : 0 ≤ ∫ s in Ioi 0, ‖q s‖ ^ 2 := by positivity
  rw [klDiv_normalizedCircleArcLength_toCircle _ _ hfin.1 hfin.2,
    coe_mass_toCircle_diracSpectralMeasure hqL hβ,
    ENNReal.ofReal_le_ofReal_iff (by linarith [Real.log_two_gt_d9])] at hle
  set J := ∫ x, Real.log ((diracSpectralMeasure q).rnDeriv volume x).toReal
    ∂upperHalfPlanePoissonMeasure
  have h := mul_le_mul_of_nonneg_left
    (show -(2 * Real.log 2) - ∫ s in Ioi 0, ‖q s‖ ^ 2 ≤ π⁻¹ * J by linarith) Real.pi_pos.le
  rw [mul_inv_cancel_left₀ Real.pi_ne_zero] at h
  linarith

/-- For a square-integrable potential the density of the Neumann spectral measure is positive almost
everywhere. -/
theorem ae_pos_rnDeriv_diracSpectralMeasure (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    ∀ᵐ x, 0 < ((diracSpectralMeasure q).rnDeriv volume x).toReal :=
  (szego_diracSpectralMeasure hq).1.1

/-- **The Szegő condition for the Neumann spectral measure**: for a square-integrable potential, the
logarithm of the density of the Neumann spectral measure is integrable against `dx / (1 + x²)`. -/
theorem integrable_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Integrable (fun x ↦ Real.log ((diracSpectralMeasure q).rnDeriv volume x).toReal)
      upperHalfPlanePoissonMeasure :=
  (szego_diracSpectralMeasure hq).1.2

/-- **The quantitative Szegő condition for the Neumann spectral measure**: for a square-integrable
potential, with `w` the density of the Neumann spectral measure,
`∫ log w dx / (1 + x²) ≥ -2π log 2 - π ∫₀^∞ |q|²`. -/
theorem le_integral_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    -(2 * π * Real.log 2) - π * ∫ s in Ioi 0, ‖q s‖ ^ 2 ≤
      ∫ x, Real.log ((diracSpectralMeasure q).rnDeriv volume x).toReal
        ∂upperHalfPlanePoissonMeasure :=
  (szego_diracSpectralMeasure hq).2

/-- For a square-integrable potential the density of the Dirichlet spectral measure is positive
almost everywhere. -/
theorem ae_pos_rnDeriv_diracDirichletSpectralMeasure
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    ∀ᵐ x, 0 < ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal := by
  rw [← diracSpectralMeasure_neg_potential (hq.locallyIntegrableOn one_le_two)]
  exact ae_pos_rnDeriv_diracSpectralMeasure hq.neg

/-- **The Szegő condition for the Dirichlet spectral measure**: for a square-integrable potential,
the logarithm of the density of the Dirichlet spectral measure is integrable against
`dx / (1 + x²)`. -/
theorem integrable_upperHalfPlanePoissonMeasure_log_rnDeriv_diracDirichletSpectralMeasure
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Integrable (fun x ↦ Real.log ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal)
      upperHalfPlanePoissonMeasure := by
  rw [← diracSpectralMeasure_neg_potential (hq.locallyIntegrableOn one_le_two)]
  exact integrable_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure hq.neg

/-- **The quantitative Szegő condition for the Dirichlet spectral measure**: for a
square-integrable potential, with `w~` the density of the Dirichlet spectral measure,
`∫ log w~ dx / (1 + x²) ≥ -2π log 2 - π ∫₀^∞ |q|²`. -/
theorem le_integral_upperHalfPlanePoissonMeasure_log_rnDeriv_diracDirichletSpectralMeasure
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    -(2 * π * Real.log 2) - π * ∫ s in Ioi 0, ‖q s‖ ^ 2 ≤
      ∫ x, Real.log ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal
        ∂upperHalfPlanePoissonMeasure := by
  rw [← diracSpectralMeasure_neg_potential (hq.locallyIntegrableOn one_le_two)]
  simpa only [Pi.neg_apply, norm_neg] using
    le_integral_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure hq.neg

end TauCeti
