/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Function.AreaFormula.Parametric
import TauCeti.Probability.Distributions.Gaussian.Tilted

/-!
# The Kac–Rice formula at an independent random level

Let `F · x` be a family of self-maps of a finite-dimensional real inner product space `E`, indexed
by `x` in a measurable space, let `X` be a random index and let the level `ξ` be independent of `X`
with density `p`. The expected number of solutions `t` of `F t X = ξ` in a Borel set `B` is

`∫_B E[|det DF(t, X)| p(F t X)] dt`.

This is the Kac–Rice formula for the zeros of the random field `F t X - ξ`. The independence of the
level makes it a consequence of the area formula for a measurable family of maps
(`TauCeti.setLIntegral_lintegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul`): for each value
of `X`, averaging the number of solutions over the level is the area formula. So, unlike the
Kac–Rice formula at a fixed level, it needs only that almost every map `F · x` is differentiable at
the points of `B`. There is no hypothesis on the critical points, on the boundary of `B` or on the
modulus of continuity of the derivative, and both sides may be infinite.

Marks are allowed: the solutions may be restricted to those at which the derivative `DF(t, X)` and a
further mark `g t X` lie in a given measurable set, and the integrand is restricted accordingly. No
condition on the boundary of that set is needed. Taking the derivatives with positive determinant
or, for a gradient field, with a given number of negative eigenvalues counts solutions by type.

On the line, let `η` be centred Gaussian with nonzero variance and independent of `X`, and let the
value and derivative of `G · X` be jointly Gaussian and centred at almost every point. Then the
zeros of `t ↦ η + G t X` have intensity `π⁻¹ (A C - D²)^(1/2) / A`, where `A = Var (η + G t X)`,
`C = Var G'(t, X)` and `D = cov(G t X, G'(t, X))`, and the zeros with positive derivative have half
that intensity. This covers a random linear combination of functions, or a random power series,
whose coefficient of the constant function `1` is independent of the others.

If the independent summand is `p(t) η` instead, with `p` differentiable and without zeros, one
divides by `p`. This changes neither the zeros nor the expression for the intensity.

## Main results

* `TauCeti.lintegral_encard_levelSet_eq_of_indepFun`: the Kac–Rice formula at an independent
  random level.
* `TauCeti.lintegral_encard_levelSet_fderiv_mem_eq_of_indepFun`: the same for the solutions whose
  derivative and mark lie in a measurable set.
* `TauCeti.lintegral_encard_levelSet_mem_eq_of_indepFun`: the same for the solutions `t` such that
  `(t, X)` lies in a null-measurable set.
* `TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`: the zeros of a Gaussian function
  on the line with an independent Gaussian summand that does not depend on the point.
* `TauCeti.zeroIntensity_mul`: the Edelman–Kostlan expression, formed from the covariances of the
  value and the derivative of a random function, does not change when the function is multiplied by
  a deterministic one.
* `TauCeti.lintegral_encard_zeros_add_deriv_pos_eq_of_hasLaw_gaussianReal`: its zeros with positive
  derivative.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 3.1, for the intensity on the line.
* J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley,
  2009, Chapters 3 and 6, for Kac–Rice formulas at a fixed level.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, §11.2, for marks.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

section Level

variable {Ω 𝓧 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {ξ : Ω → E} {p : E → ℝ≥0∞}
  {F : E → 𝓧 → E} {B : Set E}

/-- **The Kac–Rice formula at an independent random level, for solutions in a random set.** Let `F`
be a jointly measurable family of self-maps of a finite-dimensional real inner product space, let
the random index `X` and the level `ξ` be independent, and let `ξ` have density `p`. If for almost
every value `x` of `X` the map `F · x` is differentiable at every point of the Borel set `B`, then
the expected number of `t ∈ B` with `F t X = ξ` and `(t, X) ∈ A` is
`∫_B E[|det DF(t, X)| p(F t X) 1_A(t, X)] dt`. The set `A` need only be null-measurable. -/
theorem lintegral_encard_levelSet_mem_eq_of_indepFun (hX : AEMeasurable X P)
    (hp : AEMeasurable p volume) (hξ : HasLaw ξ (volume.withDensity p) P) (hind : IndepFun X ξ P)
    (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) {A : Set (E × 𝓧)}
    (hA : NullMeasurableSet A ((volume.restrict B).prod (P.map X))) :
    ∫⁻ ω, ({t ∈ B | F t (X ω) = ξ ω ∧ (t, X ω) ∈ A}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s (X ω)) t).det| * p (F t (X ω)) *
        A.indicator 1 (t, X ω) ∂P := by
  have hm := aemeasurable_encard_fiber_prod hF hB hd hA
  have hp' : AEMeasurable (fun z : 𝓧 × E ↦ p z.2) ((P.map X).prod volume) := hp.comp_snd
  have hlaw := hind.hasLaw_prod ⟨hX, rfl⟩ hξ
  rw [prod_withDensity_right₀ hp] at hlaw
  rw [hlaw.lintegral_comp (hm.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hp' hm]
  simp only [Pi.mul_apply, mul_comm (p _)]
  rw [← setLIntegral_lintegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul hF hB hd hA hp']
  have hH := aemeasurable_abs_det_fderiv_mul_comp_mul_indicator hF hB hd hA hp'
  refine lintegral_congr_ae (hH.aestronglyMeasurable.prodMk_left.mono fun t ht ↦ ?_)
  exact lintegral_map' ht.aemeasurable hX

/-- **The Kac–Rice formula with marks at an independent random level.** In the setting of
`TauCeti.lintegral_encard_levelSet_mem_eq_of_indepFun`, let `g t X` be a mark at the point `t`. For
a measurable set `C`, the expected number of `t ∈ B` with `F t X = ξ` whose derivative and mark
satisfy `(DF(t, X), g t X) ∈ C` is `∫_B E[|det DF(t, X)| p(F t X) 1_C(DF(t, X), g t X)] dt`. There
is no hypothesis on the boundary of `C`, and the mark may be a function of the derivative. -/
theorem lintegral_encard_levelSet_fderiv_mem_eq_of_indepFun {G : Type*} [MeasurableSpace G]
    (hX : AEMeasurable X P) (hp : AEMeasurable p volume) (hξ : HasLaw ξ (volume.withDensity p) P)
    (hind : IndepFun X ξ P) (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) {g : E → 𝓧 → G}
    (hg : AEMeasurable (uncurry g) ((volume.restrict B).prod (P.map X))) {C : Set ((E →L[ℝ] E) × G)}
    (hC : MeasurableSet C) :
    ∫⁻ ω, ({t ∈ B | F t (X ω) = ξ ω ∧
        (fderiv ℝ (fun s ↦ F s (X ω)) t, g t (X ω)) ∈ C}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s (X ω)) t).det| * p (F t (X ω)) *
        C.indicator 1 (fderiv ℝ (fun s ↦ F s (X ω)) t, g t (X ω)) ∂P := by
  have hD := (aestronglyMeasurable_fderiv_left_of_ae_differentiableAt hF.stronglyMeasurable
    (ae_prod_differentiableAt_left (μ := volume) hB.nullMeasurableSet hd)).aemeasurable
  have h := lintegral_encard_levelSet_mem_eq_of_indepFun hX hp hξ hind hF hB hd
    ((hD.prodMk hg).nullMeasurableSet_preimage hC)
  -- The indicator of the preimage of `C` is the indicator of `C` at the derivative and the mark.
  simp_rw [← Pi.one_comp (fun q : E × 𝓧 ↦ (fderiv ℝ (fun s ↦ F s q.2) q.1, uncurry g q)),
    indicator_comp_right] at h
  simpa only [mem_preimage, uncurry_apply_pair] using h

/-- **The Kac–Rice formula at an independent random level.** Let `F` be a jointly measurable family
of self-maps of a finite-dimensional real inner product space, let the random index `X` and the
level `ξ` be independent, and let `ξ` have density `p`. If for almost every value `x` of `X` the map
`F · x` is differentiable at every point of the Borel set `B`, then the expected number of `t ∈ B`
with `F t X = ξ` is `∫_B E[|det DF(t, X)| p(F t X)] dt`. Both sides may be infinite. -/
theorem lintegral_encard_levelSet_eq_of_indepFun (hX : AEMeasurable X P)
    (hp : AEMeasurable p volume) (hξ : HasLaw ξ (volume.withDensity p) P) (hind : IndepFun X ξ P)
    (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) :
    ∫⁻ ω, ({t ∈ B | F t (X ω) = ξ ω}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ∫⁻ ω,
        ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s (X ω)) t).det| * p (F t (X ω)) ∂P := by
  simpa only [mem_univ, and_true, indicator_univ, Pi.one_apply, mul_one] using
    lintegral_encard_levelSet_mem_eq_of_indepFun hX hp hξ hind hF hB hd nullMeasurableSet_univ

end Level

section Gaussian

variable {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] {P : Measure Ω} {X : Ω → 𝓧}
  {η : Ω → ℝ} {v : ℝ≥0} {G : ℝ → 𝓧 → ℝ} {B : Set ℝ}

/-- The mean number of zeros of `t ↦ η + G t X` at which the derivative belongs to `C`, for an
independent `η` of law `N(0, v)`, in terms of the density of `-η`. -/
private theorem lintegral_encard_zeros_add_deriv_mem_eq (hv : v ≠ 0)
    (hη : HasLaw η (gaussianReal 0 v) P) (hX : AEMeasurable X P) (hind : IndepFun X η P)
    (hG : Measurable (uncurry G)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ G s x) t) {C : Set ℝ}
    (hC : MeasurableSet C) :
    ∫⁻ ω, ({t ∈ B | η ω + G t (X ω) = 0 ∧ deriv (fun s ↦ G s (X ω)) t ∈ C}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ∫⁻ ω, ENNReal.ofReal |deriv (fun s ↦ G s (X ω)) t| * gaussianPDF 0 v (G t (X ω)) *
        C.indicator 1 (deriv (fun s ↦ G s (X ω)) t) ∂P := by
  have := hη.isProbabilityMeasure
  -- A zero of `η + G t X` is a point where `G t X` attains the independent level `-η`.
  have hξ : HasLaw (fun ω ↦ -η ω) (volume.withDensity (gaussianPDF 0 v)) P := by
    rw [← gaussianReal_of_var_ne_zero 0 hv]
    simpa [Pi.neg_def] using gaussianReal_neg hη
  have h := lintegral_encard_levelSet_fderiv_mem_eq_of_indepFun hX
    (measurable_gaussianPDF 0 v).aemeasurable hξ (hind.comp measurable_id measurable_neg) hG hB hd
    (g := fun _ _ ↦ ()) aemeasurable_const (C := (fun q ↦ q.1 1) ⁻¹' C) (hC.preimage (by fun_prop))
  have hone (L : ℝ →L[ℝ] ℝ) : ((fun q : (ℝ →L[ℝ] ℝ) × Unit ↦ q.1 1) ⁻¹' C).indicator
      (1 : (ℝ →L[ℝ] ℝ) × Unit → ℝ≥0∞) (L, ()) = C.indicator 1 (L 1) := by
    rw [← Pi.one_comp fun q : (ℝ →L[ℝ] ℝ) × Unit ↦ q.1 1, indicator_comp_right]
  simp only [hone, mem_preimage, fderiv_apply_one_eq_deriv] at h
  simpa [← toSpanSingleton_deriv, add_eq_zero_iff_eq_neg'] using h

/-- **The zeros of a Gaussian function with an independent constant Gaussian summand.** Let `η` have
law `N(0, v)` with `v ≠ 0` and be independent of the random index `X`, and let `G` be a jointly
measurable family of functions on `ℝ` such that for almost every value `x` of `X` the function
`G · x` is differentiable at every point of the Borel set `B`. If at almost every `t ∈ B` the value
and derivative of `G · X` are jointly Gaussian and centred, then the mean number of zeros in `B` of
`t ↦ η + G t X` is the integral over `B` of
`π⁻¹ (A Var G'(t, X) - cov(G t X, G'(t, X))²)^(1/2) / A` with `A = v + Var (G t X)`, the variance of
`η + G t X`. -/
theorem lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal (hv : v ≠ 0)
    (hη : HasLaw η (gaussianReal 0 v) P) (hX : AEMeasurable X P) (hind : IndepFun X η P)
    (hG : Measurable (uncurry G)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ G s x) t)
    (hgauss : ∀ᵐ t ∂volume.restrict B, HasGaussianLaw
      (fun ω ↦ (G t (X ω), deriv (fun s ↦ G s (X ω)) t)) P)
    (hG0 : ∀ᵐ t ∂volume.restrict B, ∫ ω, G t (X ω) ∂P = 0)
    (hG1 : ∀ᵐ t ∂volume.restrict B, ∫ ω, deriv (fun s ↦ G s (X ω)) t ∂P = 0) :
    ∫⁻ ω, ({t ∈ B | η ω + G t (X ω) = 0}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√((v + Var[fun ω ↦ G t (X ω); P]) * Var[fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] -
            cov[fun ω ↦ G t (X ω), fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] ^ 2) /
          (Real.pi * (v + Var[fun ω ↦ G t (X ω); P]))) := by
  have h := lintegral_encard_zeros_add_deriv_mem_eq hv hη hX hind hG hB hd .univ
  simp only [mem_univ, and_true, indicator_univ, Pi.one_apply, mul_one] at h
  rw [h]
  refine lintegral_congr_ae ?_
  filter_upwards [hgauss, hG0, hG1] with t ht h0 h1
  exact ht.lintegral_abs_mul_gaussianPDF h0 h1 hv

/-- **The zeros with positive derivative of a Gaussian function with an independent constant
Gaussian summand.** In the setting of
`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`, the zeros in `B` of
`t ↦ η + G t X` at which the derivative is positive have half the intensity of all the zeros. -/
theorem lintegral_encard_zeros_add_deriv_pos_eq_of_hasLaw_gaussianReal (hv : v ≠ 0)
    (hη : HasLaw η (gaussianReal 0 v) P) (hX : AEMeasurable X P) (hind : IndepFun X η P)
    (hG : Measurable (uncurry G)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ G s x) t)
    (hgauss : ∀ᵐ t ∂volume.restrict B, HasGaussianLaw
      (fun ω ↦ (G t (X ω), deriv (fun s ↦ G s (X ω)) t)) P)
    (hG0 : ∀ᵐ t ∂volume.restrict B, ∫ ω, G t (X ω) ∂P = 0)
    (hG1 : ∀ᵐ t ∂volume.restrict B, ∫ ω, deriv (fun s ↦ G s (X ω)) t ∂P = 0) :
    ∫⁻ ω, ({t ∈ B | η ω + G t (X ω) = 0 ∧ 0 < deriv (fun s ↦ G s (X ω)) t}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√((v + Var[fun ω ↦ G t (X ω); P]) * Var[fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] -
            cov[fun ω ↦ G t (X ω), fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] ^ 2) /
          (2 * Real.pi * (v + Var[fun ω ↦ G t (X ω); P]))) := by
  refine (lintegral_encard_zeros_add_deriv_mem_eq hv hη hX hind hG hB hd measurableSet_Ioi).trans
    (lintegral_congr_ae ?_)
  filter_upwards [hgauss, hG0, hG1] with t ht h0 h1
  rw [← ht.lintegral_ofReal_mul_gaussianPDF h0 h1 hv]
  refine lintegral_congr fun ω ↦ ?_
  rcases lt_or_ge 0 (deriv (fun s ↦ G s (X ω)) t) with h | h
  · simp [h, abs_of_pos h]
  · simp [h.not_gt, ENNReal.ofReal_of_nonpos h]

end Gaussian

/-! ### Multiplying by a function -/

/-- **The Edelman–Kostlan expression is unchanged by multiplying by a function.** Let `X` and `Y` be
square-integrable, for instance the value and the derivative at a point of a random function, and
let `p ≠ 0` and `q` be the value and the derivative there of a deterministic function. Then `p X`
and `q X + p Y` are the value and the derivative of the product, and the expression
`(Var X Var Y - cov(X, Y)²) ^ (1/2) / (π Var X)` is the same for both pairs.

This is an identity between covariances. The expression is the intensity of the zeros under further
hypotheses, such as those of `lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`, where the value
and the derivative are jointly Gaussian and centred. -/
theorem zeroIntensity_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    √(cov[fun ω ↦ p * X ω, fun ω ↦ p * X ω; P] *
            cov[fun ω ↦ q * X ω + p * Y ω, fun ω ↦ q * X ω + p * Y ω; P] -
          cov[fun ω ↦ p * X ω, fun ω ↦ q * X ω + p * Y ω; P] ^ 2) /
        (Real.pi * cov[fun ω ↦ p * X ω, fun ω ↦ p * X ω; P]) =
      √(cov[X, X; P] * cov[Y, Y; P] - cov[X, Y; P] ^ 2) / (Real.pi * cov[X, X; P]) := by
  have hpX := hX.const_mul p
  have hqX := hX.const_mul q
  have hpY := hY.const_mul p
  have hadd : (fun ω ↦ q * X ω + p * Y ω) = (fun ω ↦ q * X ω) + fun ω ↦ p * Y ω := rfl
  rw [hadd, covariance_add_left hqX hpY (hqX.add hpY), covariance_add_right hqX hqX hpY,
    covariance_add_right hpY hqX hpY, covariance_add_right hpX hqX hpY]
  simp only [covariance_const_mul_left, covariance_const_mul_right, covariance_comm Y X]
  set α := cov[X, X; P]
  set β := cov[X, Y; P]
  set γ := cov[Y, Y; P]
  rw [show p * (p * α) * (q * (q * α) + p * (q * β) + (q * (p * β) + p * (p * γ))) -
      (q * (p * α) + p * (p * β)) ^ 2 = (p ^ 2) ^ 2 * (α * γ - β ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg p),
    show Real.pi * (p * (p * α)) = p ^ 2 * (Real.pi * α) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hp)]

end TauCeti
