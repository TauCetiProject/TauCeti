/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.VonMisesFisher.Normalizer
import TauCeti.Probability.Moments.ComplexMGF

/-!
# The zonal Bessel functions as sphere means

On a real inner product space `E` of finite dimension `n ≥ 1`, the zonal Bessel function
`Ω_n(λ, |a|)` (`TauCeti.besselZonal`) is the mean of the plane wave `e^{iλ⟨a, ξ⟩}` over the unit
sphere, against the uniform probability `Probability.uniformSphereMeasure E`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §9.3.2 (8)–(10),
p. 48). In dimension `0` the sphere is empty, so the integral is `0`, and so is `Ω_0`, because
`Γ(0) = 0` in Mathlib's totalized Gamma function; the identity therefore holds for every `n`.

## Main results

* `TauCeti.besselZonal_finrank_eq_integral_uniformSphereMeasure`: `Ω_n(λ, |a|)` is the mean of
  `e^{iλ⟨a, ξ⟩}` against the uniform sphere probability, for every complex `λ`.
* `TauCeti.besselZonal_eq_integral_sphere`: the same for `ℝⁿ`, against the surface measure
  divided by its total mass.
* `TauCeti.integral_toSphere_exp_inner`: the surface integral of `e^{iλ⟨a, ξ⟩}` over the unit
  sphere is `|S^{n-1}| Ω_n(λ, |a|)`.
* `TauCeti.charFun_map_smul_uniformSphereMeasure` identifies the characteristic function
  of a scaled uniform unit vector.
* `TauCeti.norm_besselZonal_le_exp` gives `|Ω_n(λ, r)| ≤ e^{|Im λ| |r|}`.
* `TauCeti.norm_besselZonal_le_one` gives `|Ω_n(λ, r)| ≤ 1` for real `λ`.

## Implementation notes

Both sides are entire functions of `z = iλ`. On the real axis the mean of `exp (t ⟨a, ξ⟩)` is the
von Mises–Fisher normalizer
`TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_eq_regularizedHGFun`, and the moment
generating function of `⟨a, ξ⟩` extends to the complex plane by
`TauCeti.eqOn_complexMGF_of_eqOn_mgf`.

The proof is adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/MotionGroups/Spherical.lean` (`besselZonal_eq_integral_sphere`). The real-frequency bound
also follows `norm_besselZonal_le_one` from that file.

The growth estimates are adapted from the Tau Ceti contributors,
<https://github.com/TauCetiProject/TauCeti/pull/54071>.
-/

public section

open Complex MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integral over the sphere**: on a real inner product space `E` of dimension `n`,
`Ω_n(λ, |a|)` is the mean of `e^{iλ⟨a, ξ⟩}` against the uniform sphere probability, for every
complex `λ`. For `n ≥ 1` this is a probability mean; for `n = 0` both sides are `0` (the sphere
is empty, and `Γ(0) = 0` in Mathlib's totalized Gamma function). -/
theorem besselZonal_finrank_eq_integral_uniformSphereMeasure (lam : ℂ) (a : E) :
    besselZonal (Module.finrank ℝ E) lam ‖a‖ =
      ∫ ξ : Metric.sphere (0 : E) 1, cexp (I * lam * (⟪a, (ξ : E)⟫_ℝ : ℝ))
        ∂Probability.uniformSphereMeasure E := by
  set n := Module.finrank ℝ E
  set X : Metric.sphere (0 : E) 1 → ℝ := fun ξ ↦ ⟪a, (ξ : E)⟫_ℝ
  -- the entire function of `z` that agrees with the moment generating function of `X`
  set G : ℂ → ℂ := fun z ↦ Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} ((z * ‖a‖) ^ 2 / 4)
  have hG : AnalyticOnNhd ℂ G {z : ℂ | z.re ∈ univ} := fun z _ ↦
    analyticAt_const.mul ((analyticAt_regularizedHGFun_zero _).comp (by fun_prop))
  have hsub : univ ⊆ integrableExpSet X (Probability.uniformSphereMeasure E) := fun t _ ↦ by
    simpa only [X, integrableExpSet, mem_ofPred_eq, real_inner_smul_left] using
      Probability.integrable_exp_inner_uniformSphereMeasure (t • a)
  have hmgf : ∀ t ∈ (univ : Set ℝ), G t = mgf X (Probability.uniformSphereMeasure E) t := by
    intro t _
    have him := regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) / 2) (‖t • a‖ ^ 2 / 4)
    -- the hypergeometric value at a real point is real
    have hre : (((regularizedHGFun 0 {(((n : ℝ) / 2 : ℝ) : ℂ)} ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ)).re :
        ℝ) : ℂ) = regularizedHGFun 0 {(((n : ℝ) / 2 : ℝ) : ℂ)} ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ) := by
      conv_rhs => rw [← re_add_im (regularizedHGFun _ _ _), him, ofReal_zero, zero_mul, add_zero]
    have hnorm : ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ) = ((t : ℂ) * ‖a‖) ^ 2 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      ring
    simp only [mgf, X, ← real_inner_smul_left]
    rw [Probability.integral_exp_inner_uniformSphereMeasure_eq_regularizedHGFun, ofReal_mul,
      ← Gamma_ofReal, hre, hnorm]
    simp only [G, n]
    -- the real half-dimension `((finrank : ℝ) / 2 : ℂ)` is the complex `(finrank : ℂ) / 2`
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have h := eqOn_complexMGF_of_eqOn_mgf isOpen_univ convex_univ hsub hG hmgf
    (x := I * lam) (mem_univ _)
  rw [complexMGF] at h
  refine Eq.trans ?_ h.symm
  rw [besselZonal_eq_gamma_mul_regularizedHGFun_mul_I]
  simp only [G]
  rw [mul_comm I lam, mul_right_comm lam I]

/-- **Integral over the sphere**: `Ω_n(λ, |a|)` is the mean of `e^{iλ⟨a, ξ⟩}` over the unit
sphere of `ℝⁿ`, for every complex `λ`: the surface integral divided by the total mass. For
`n = 0` both sides are `0` (the sphere is empty, and `Γ(0) = 0` in Mathlib's totalized Gamma
function). -/
theorem besselZonal_eq_integral_sphere {n : ℕ} (lam : ℂ) (a : EuclideanSpace ℝ (Fin n)) :
    besselZonal n lam ‖a‖ =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal⁻¹ *
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Complex.exp (I * lam * (⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have h := besselZonal_finrank_eq_integral_uniformSphereMeasure lam a
  rw [finrank_euclideanSpace_fin] at h
  rw [h, Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    real_smul]

/-- **Plane waves over the sphere.** On a real inner product space `E` of dimension `n`, the
integral of `e^{iλ⟨a, ξ⟩}` over the unit sphere against the surface measure is
`|S^{n-1}| Ω_n(λ, |a|)`, for every complex `λ`. In dimension `0` both sides are `0`. -/
theorem integral_toSphere_exp_inner (lam : ℂ) (a : E) :
    ∫ ξ : Metric.sphere (0 : E) 1, cexp (I * lam * (⟪a, (ξ : E)⟫_ℝ : ℝ))
        ∂(volume : Measure E).toSphere =
      ((volume : Measure E).toSphere univ).toReal * besselZonal (Module.finrank ℝ E) lam ‖a‖ := by
  rcases eq_or_ne ((volume : Measure E).toSphere univ) 0 with h | h
  · simp [Measure.measure_univ_eq_zero.mp h]
  have hσ : (((volume : Measure E).toSphere univ).toReal : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top _ univ⟩)
  rw [besselZonal_finrank_eq_integral_uniformSphereMeasure, Probability.uniformSphereMeasure_def,
    integral_smul_measure]
  simp only [ENNReal.toReal_inv, real_smul, ofReal_inv]
  field_simp

/-- The characteristic function of the image of the uniform sphere measure under scaling
by a real number `s` is the zonal Bessel function of frequency `s`. -/
theorem charFun_map_smul_uniformSphereMeasure (s : ℝ) (x : E) :
    charFun ((Probability.uniformSphereMeasure E).map
      (fun ξ : Metric.sphere (0 : E) 1 => s • (ξ : E))) x =
      besselZonal (Module.finrank ℝ E) s ‖x‖ := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    besselZonal_finrank_eq_integral_uniformSphereMeasure]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [real_inner_smul_left, real_inner_comm, ofReal_mul]
  ring_nf

/-- `|Ω_n(λ, r)| ≤ e^{|Im λ| |r|}`, for every `n`, `λ` and `r`. -/
theorem norm_besselZonal_le_exp (n : ℕ) (lam : ℂ) (r : ℝ) :
    ‖besselZonal n lam r‖ ≤ Real.exp (|lam.im| * |r|) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (Real.exp_pos _).le
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  obtain ⟨a, ha⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (abs_nonneg r)
  have h := besselZonal_finrank_eq_integral_uniformSphereMeasure lam a
  rw [finrank_euclideanSpace_fin, ha, besselZonal_abs] at h
  rw [h]
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (|lam.im| * |r|))
    (Filter.Eventually.of_forall fun ξ => ?_)).trans_eq (by simp)
  have hξ : |⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ |r| := by
    simpa [ha] using abs_real_inner_le_norm a (ξ : EuclideanSpace ℝ (Fin n))
  rw [mul_comm I lam, mul_right_comm lam I, Complex.norm_exp_mul_I,
    Complex.im_mul_ofReal, Real.exp_le_exp]
  calc -(lam.im * ⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
      ≤ |lam.im| * |⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ| := by
        rw [← abs_mul]
        exact neg_le_abs _
    _ ≤ |lam.im| * |r| := mul_le_mul_of_nonneg_left hξ (abs_nonneg _)

/-- For real `λ`, the zonal Bessel function has norm at most one in every dimension. -/
theorem norm_besselZonal_le_one (n : ℕ) {lam : ℂ} (hlam : lam.im = 0) (r : ℝ) :
    ‖besselZonal n lam r‖ ≤ 1 := by
  simpa [hlam] using norm_besselZonal_le_exp n lam r

end TauCeti
