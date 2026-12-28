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
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Probability.Distributions.Gaussian.Tilted

/-!
# The Kac–Rice formula at an independent random level

Let `F · x` be a family of self-maps of a finite-dimensional real inner product space `E`, indexed
by `x` in a measurable space, let `X` be a random index and let the level `ξ` be independent of `X`
with density `p`. The expected number of solutions `t` of `F t X = ξ` in a Borel set `B` is

`∫_B E[|det DF(t, X)| p(F t X)] dt`.

This is the Kac–Rice formula for the zeros of the random field `F t X - ξ`. The independence of the
level makes it a consequence of Tonelli's theorem and the area formula with multiplicity: for each
value of `X`, averaging the number of solutions over the level is the area formula. So, unlike the
Kac–Rice formula at a fixed level, it needs only that almost every map `F · x` is differentiable at
the points of `B`. There is no hypothesis on the critical points, on the boundary of `B` or on the
modulus of continuity of the derivative, and both sides may be infinite.

On the line, let `η` be centred Gaussian with nonzero variance and independent of `X`, and let the
value and derivative of `G · X` be jointly Gaussian and centred at each point. Then the zeros of
`t ↦ η + G t X` have intensity `π⁻¹ (A C - D²)^(1/2) / A`, where `A = Var (η + G t X)`,
`C = Var G'(t, X)` and `D = cov(G t X, G'(t, X))`. This covers a random linear combination of
functions, or a random power series, whose coefficient of the constant function `1` is independent
of the others.

If the independent summand is `p(t) η` instead, with `p` differentiable and without zeros, one
divides by `p`. This changes neither the zeros nor the expression for the intensity.

## Main results

* `TauCeti.lintegral_encard_levelSet_eq_of_indepFun`: the Kac–Rice formula at an independent
  random level.
* `TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`: the zeros of a Gaussian function
  on the line with an independent Gaussian summand that does not depend on the point.
* `TauCeti.zeroIntensity_mul`: the Edelman–Kostlan expression, formed from the covariances of the
  value and the derivative of a random function, does not change when the function is multiplied by
  a deterministic one.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 3.1, for the intensity on the line.
* J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley,
  2009, Chapters 3 and 6, for Kac–Rice formulas at a fixed level.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

section Level

variable {Ω 𝓧 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The set of triples `(t, x, y)` with `t ∈ B` and `F t x = y` is measurable. -/
private theorem measurableSet_solutions {F : E → 𝓧 → E} (hF : Measurable (uncurry F)) {B : Set E}
    (hB : MeasurableSet B) :
    MeasurableSet {q : E × (𝓧 × E) | q.1 ∈ B ∧ F q.1 q.2.1 = q.2.2} :=
  (measurable_fst hB).inter (measurableSet_eq_fun
    (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd))

/-- The Kac–Rice formula at an independent level, for the product of the law `ν` of the index and
the law of the level. -/
private theorem lintegral_encard_prod {ν : Measure 𝓧} [SFinite ν] {p : E → ℝ≥0∞}
    (hp : Measurable p) {F : E → 𝓧 → E} (hF : Measurable (uncurry F)) {B : Set E}
    (hB : MeasurableSet B) (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) :
    ∫⁻ z, ({t ∈ B | F t z.1 = z.2}.encard : ℝ≥0∞) ∂ν.prod (volume.withDensity p) =
      ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * p (F t x) ∂ν := by
  -- The count is almost everywhere measurable in `(x, y)`, so Tonelli's theorem applies to it.
  have hs := measurableSet_solutions hF hB
  have hsm : StronglyMeasurable (uncurry fun x t ↦ F t x) :=
    (hF.comp measurable_swap).stronglyMeasurable
  have hdiff : ∀ᵐ q ∂ν.prod (volume.restrict B), DifferentiableAt ℝ (fun s ↦ F s q.1) q.2 := by
    have h₁ : ∀ᵐ q ∂ν.prod (volume.restrict B), ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s q.1) t :=
      Measure.quasiMeasurePreserving_fst.ae hd
    have h₂ : ∀ᵐ q ∂ν.prod (volume.restrict B), q.2 ∈ B :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hB)
    filter_upwards [h₁, h₂] with q h₁ h₂ using h₁ _ h₂
  have hD := (ContinuousLinearMap.continuous_det.comp_aestronglyMeasurable
    (aestronglyMeasurable_uncurry_fderiv_of_ae_differentiableAt hsm hdiff)).aemeasurable
  calc
    _ = ∫⁻ x, ∫⁻ y, ({t ∈ B | F t x = y}.encard : ℝ≥0∞) ∂volume.withDensity p ∂ν :=
      lintegral_prod _ hs.aemeasurable_encard_section
    _ = ∫⁻ x, (∫⁻ t in B, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * p (F t x)) ∂ν := by
      refine lintegral_congr_ae (hd.mono fun x hx ↦ ?_)
      dsimp only
      rw [setLIntegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul hB.nullMeasurableSet hx
        hp.aemeasurable, lintegral_withDensity_eq_lintegral_mul₀ hp.aemeasurable]
      · exact lintegral_congr fun y ↦ mul_comm _ _
      · refine MeasurableSet.aemeasurable_encard_section
          (s := {q : E × E | q.1 ∈ B ∧ F q.1 x = q.2})
          ((measurable_fst hB).inter (measurableSet_eq_fun ?_ measurable_snd))
        exact hF.comp (measurable_fst.prodMk measurable_const)
    _ = _ := lintegral_lintegral_swap
      ((continuous_abs.measurable.comp_aemeasurable hD).ennreal_ofReal.mul
        (hp.comp (hF.comp measurable_swap)).aemeasurable)

/-- **The Kac–Rice formula at an independent random level.** Let `F` be a jointly measurable family
of self-maps of a finite-dimensional real inner product space, let the random index `X` and the
level `ξ` be independent, and let `ξ` have density `p`. If for almost every value `x` of `X` the map
`F · x` is differentiable at every point of the Borel set `B`, then the expected number of `t ∈ B`
with `F t X = ξ` is `∫_B E[|det DF(t, X)| p(F t X)] dt`. Both sides may be infinite. -/
theorem lintegral_encard_levelSet_eq_of_indepFun {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧}
    {ξ : Ω → E} (hX : AEMeasurable X P) {p : E → ℝ≥0∞} (hp : Measurable p)
    (hξ : HasLaw ξ (volume.withDensity p) P) (hind : IndepFun X ξ P) {F : E → 𝓧 → E}
    (hF : Measurable (uncurry F)) {B : Set E} (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) :
    ∫⁻ ω, ({t ∈ B | F t (X ω) = ξ ω}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ∫⁻ ω,
        ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s (X ω)) t).det| * p (F t (X ω)) ∂P := by
  have hL := hind.hasLaw_prod ⟨hX, rfl⟩ hξ
  rw [hL.lintegral_comp (f := fun z ↦ ({t ∈ B | F t z.1 = z.2}.encard : ℝ≥0∞))
    (measurableSet_solutions hF hB).aemeasurable_encard_section, lintegral_encard_prod hp hF hB hd]
  refine setLIntegral_congr_fun hB fun t ht ↦ ?_
  have hFx (s : E) : Measurable (F s) := hF.comp measurable_prodMk_left
  have hD := (ContinuousLinearMap.continuous_det.comp_aestronglyMeasurable
    (aestronglyMeasurable_fderiv_of_ae_differentiableAt (μ := P.map X)
      (f := fun x s ↦ F s x) (fun s ↦ (hFx s).aestronglyMeasurable)
      (hd.mono fun x hx ↦ hx t ht))).aemeasurable
  exact lintegral_map' ((continuous_abs.measurable.comp_aemeasurable hD).ennreal_ofReal.mul
    (hp.comp (hFx t)).aemeasurable) hX

end Level

section Gaussian

variable {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]

/-- **The zeros of a Gaussian function with an independent constant Gaussian summand.** Let `η` have
law `N(0, v)` with `v ≠ 0` and be independent of the random index `X`, and let `G` be a jointly
measurable family of functions on `ℝ` such that for almost every value `x` of `X` the function
`G · x` is differentiable at every point of the Borel set `B`. If at every `t ∈ B` the value and
derivative of `G · X` are jointly Gaussian and centred, then the mean number of zeros in `B` of
`t ↦ η + G t X` is the integral over `B` of
`π⁻¹ (A Var G'(t, X) - cov(G t X, G'(t, X))²)^(1/2) / A` with `A = v + Var (G t X)`, the variance of
`η + G t X`. -/
theorem lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal {P : Measure Ω} {X : Ω → 𝓧}
    {η : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hη : HasLaw η (gaussianReal 0 v) P)
    (hX : AEMeasurable X P) (hind : IndepFun X η P) {G : ℝ → 𝓧 → ℝ}
    (hG : Measurable (uncurry G)) {B : Set ℝ} (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ G s x) t)
    (hgauss : ∀ t ∈ B, HasGaussianLaw
      (fun ω ↦ (G t (X ω), deriv (fun s ↦ G s (X ω)) t)) P)
    (hG0 : ∀ t ∈ B, ∫ ω, G t (X ω) ∂P = 0)
    (hG1 : ∀ t ∈ B, ∫ ω, deriv (fun s ↦ G s (X ω)) t ∂P = 0) :
    ∫⁻ ω, ({t ∈ B | η ω + G t (X ω) = 0}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√((v + Var[fun ω ↦ G t (X ω); P]) * Var[fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] -
            cov[fun ω ↦ G t (X ω), fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] ^ 2) /
          (Real.pi * (v + Var[fun ω ↦ G t (X ω); P]))) := by
  have := hη.isProbabilityMeasure
  -- A zero of `η + G t X` is a point where `G t X` attains the independent level `-η`.
  have hξ : HasLaw (fun ω ↦ -η ω) (volume.withDensity (gaussianPDF 0 v)) P := by
    rw [← gaussianReal_of_var_ne_zero 0 hv]
    simpa [Pi.neg_def] using gaussianReal_neg hη
  have hset (ω : Ω) : {t ∈ B | η ω + G t (X ω) = 0} = {t ∈ B | G t (X ω) = -η ω} := by
    ext t
    simp [add_eq_zero_iff_eq_neg']
  simp_rw [hset]
  rw [lintegral_encard_levelSet_eq_of_indepFun hX (measurable_gaussianPDF 0 v) hξ
    (hind.comp measurable_id measurable_neg) hG hB hd]
  refine setLIntegral_congr_fun hB fun t ht ↦ ?_
  rw [← (hgauss t ht).lintegral_abs_mul_gaussianPDF (hG0 t ht) (hG1 t ht) hv]
  simp [← toSpanSingleton_deriv]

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
