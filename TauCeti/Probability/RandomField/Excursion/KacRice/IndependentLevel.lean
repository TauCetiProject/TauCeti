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

Marks are allowed: the solutions may be restricted to those at which the derivative `DF(t, X)` and a
further mark `g t X` lie in a given measurable set, and the integrand is restricted accordingly. No
condition on the boundary of that set is needed. Taking the derivatives with positive determinant
or, for a gradient field, with a given number of negative eigenvalues counts solutions by type.

On the line, let `η` be centred Gaussian with nonzero variance and independent of `X`, and let the
value and derivative of `G · X` be jointly Gaussian and centred at each point. Then the zeros of
`t ↦ η + G t X` have intensity `π⁻¹ (A C - D²)^(1/2) / A`, where `A = Var (η + G t X)`,
`C = Var G'(t, X)` and `D = cov(G t X, G'(t, X))`, and the zeros with positive derivative have half
that intensity. This covers a random linear combination of functions, or a random power series,
whose coefficient of the constant function `1` is independent of the others.

## Main results

* `TauCeti.lintegral_encard_levelSet_eq_of_indepFun`: the Kac–Rice formula at an independent
  random level.
* `TauCeti.lintegral_encard_levelSet_fderiv_mem_eq_of_indepFun`: the same for the solutions whose
  derivative and mark lie in a measurable set.
* `TauCeti.lintegral_encard_levelSet_mem_eq_of_indepFun`: the same for the solutions `t` such that
  `(t, X)` lies in a null-measurable set.
* `TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`: the zeros of a Gaussian function
  on the line with an independent Gaussian summand that does not depend on the point.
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

/-- The set of triples `(t, x, y)` with `t ∈ B`, `F t x = y` and `(t, x) ∈ A` is measurable. -/
private theorem measurableSet_solutions {F : E → 𝓧 → E} (hF : Measurable (uncurry F)) {B : Set E}
    (hB : MeasurableSet B) {A : Set (E × 𝓧)} (hA : MeasurableSet A) :
    MeasurableSet {q : E × (𝓧 × E) | q.1 ∈ B ∧ F q.1 q.2.1 = q.2.2 ∧ (q.1, q.2.1) ∈ A} :=
  (measurable_fst hB).inter <| (measurableSet_eq_fun
    (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)).inter
      (hA.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- The derivative `DF(t, x)` is almost everywhere measurable in `(t, x)`. -/
private theorem aemeasurable_uncurry_fderiv {ν : Measure 𝓧} {F : E → 𝓧 → E}
    (hF : Measurable (uncurry F)) {B : Set E} (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) :
    AEMeasurable (fun q : E × 𝓧 ↦ fderiv ℝ (fun s ↦ F s q.2) q.1) ((volume.restrict B).prod ν) := by
  have hdiff : ∀ᵐ q ∂ν.prod (volume.restrict B), DifferentiableAt ℝ (fun s ↦ F s q.1) q.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hB)] with q h₁ h₂ using h₁ _ h₂
  exact (aestronglyMeasurable_uncurry_fderiv_of_ae_differentiableAt (f := fun x t ↦ F t x)
    (hF.comp measurable_swap).stronglyMeasurable hdiff).prod_swap.aemeasurable

/-- The integrand `|det DF(t, x)| p(F t x)` is almost everywhere measurable in `(t, x)`. -/
private theorem aemeasurable_abs_det_fderiv_mul {ν : Measure 𝓧} {p : E → ℝ≥0∞}
    (hp : Measurable p) {F : E → 𝓧 → E} (hF : Measurable (uncurry F)) {B : Set E}
    (hB : MeasurableSet B) (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) :
    AEMeasurable (fun q : E × 𝓧 ↦
      ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s q.2) q.1).det| * p (F q.1 q.2))
      ((volume.restrict B).prod ν) := by
  have hD := aemeasurable_uncurry_fderiv hF hB hd
  exact ((continuous_abs.comp ContinuousLinearMap.continuous_det).measurable.comp_aemeasurable
    hD).ennreal_ofReal.mul (hp.comp hF).aemeasurable

/-- The Kac–Rice formula at an independent level, for the product of the law `ν` of the index and
the law of the level, and for a measurable set `A` of pairs of a point and an index. -/
private theorem lintegral_encard_prod_of_measurableSet {ν : Measure 𝓧} [SFinite ν] {p : E → ℝ≥0∞}
    (hp : Measurable p) {F : E → 𝓧 → E} (hF : Measurable (uncurry F)) {B : Set E}
    (hB : MeasurableSet B) (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t)
    {A : Set (E × 𝓧)} (hA : MeasurableSet A) :
    ∫⁻ z, ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞) ∂ν.prod (volume.withDensity p) =
      ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * p (F t x) *
        A.indicator 1 (t, x) ∂ν := by
  -- The count is almost everywhere measurable in `(x, y)`, so Tonelli's theorem applies to it.
  have hs := measurableSet_solutions hF hB hA
  have hAx (x : 𝓧) : MeasurableSet {t | (t, x) ∈ A} := hA.preimage measurable_prodMk_right
  calc
    _ = ∫⁻ x, ∫⁻ y, ({t ∈ B | F t x = y ∧ (t, x) ∈ A}.encard : ℝ≥0∞) ∂volume.withDensity p ∂ν :=
      lintegral_prod _ hs.aemeasurable_encard_section
    _ = ∫⁻ x, (∫⁻ t in B, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * p (F t x) *
          A.indicator 1 (t, x)) ∂ν := by
      refine lintegral_congr_ae (hd.mono fun x hx ↦ ?_)
      have hind (t : E) : ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * p (F t x) *
          A.indicator 1 (t, x) = {t | (t, x) ∈ A}.indicator (fun t ↦
            ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * p (F t x)) t := by
        by_cases ht : (t, x) ∈ A <;> simp [ht]
      have hset (y : E) : {t ∈ B | F t x = y ∧ (t, x) ∈ A} =
          ({t | (t, x) ∈ A} ∩ B) ∩ (fun t ↦ F t x) ⁻¹' {y} := by
        ext t
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
        tauto
      dsimp only
      simp_rw [hind, hset]
      rw [setLIntegral_indicator (hAx x),
        setLIntegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul
          ((hAx x).inter hB).nullMeasurableSet (fun t ht ↦ hx t ht.2) hp.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀ hp.aemeasurable]
      · exact lintegral_congr fun y ↦ mul_comm _ _
      · refine MeasurableSet.aemeasurable_encard_section (s := {q : E × E |
          q.1 ∈ {t | (t, x) ∈ A} ∩ B ∧ F q.1 x = q.2})
          ((measurable_fst ((hAx x).inter hB)).inter (measurableSet_eq_fun ?_ measurable_snd))
        exact hF.comp (measurable_fst.prodMk measurable_const)
    _ = _ := (lintegral_lintegral_swap ((aemeasurable_abs_det_fderiv_mul hp hF hB hd).mul
        ((measurable_one.indicator hA).aemeasurable))).symm

/-- The Kac–Rice formula at an independent level, for the product of the law `ν` of the index and
the law of the level, and for a null-measurable set `A` of pairs of a point and an index. -/
private theorem aemeasurable_and_lintegral_encard_prod {ν : Measure 𝓧} [SFinite ν] {p : E → ℝ≥0∞}
    (hp : Measurable p) {F : E → 𝓧 → E} (hF : Measurable (uncurry F)) {B : Set E}
    (hB : MeasurableSet B) (hd : ∀ᵐ x ∂ν, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t)
    {A : Set (E × 𝓧)} (hA : NullMeasurableSet A ((volume.restrict B).prod ν)) :
    AEMeasurable (fun z : 𝓧 × E ↦ ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞))
      (ν.prod (volume.withDensity p)) ∧
    ∫⁻ z, ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞) ∂ν.prod (volume.withDensity p) =
      ∫⁻ t in B, ∫⁻ x, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s x) t).det| * p (F t x) *
        A.indicator 1 (t, x) ∂ν := by
  obtain ⟨A', hA', hAA'⟩ := hA
  -- Outside a measurable null set `N` of pairs, membership in `A` and in `A'` agree.
  obtain ⟨N, hNsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAA'.mem_iff)
  have hN1 : ∀ᵐ t ∂volume.restrict B, ∀ᵐ x ∂ν, (t, x) ∉ N :=
    Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hN0)
  -- Almost surely no solution belongs to `N`, by the formula for `N`.
  have hzero : ∀ᵐ z ∂ν.prod (volume.withDensity p), {t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ N} = ∅ := by
    have h : ∫⁻ z, ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ N}.encard : ℝ≥0∞)
        ∂ν.prod (volume.withDensity p) = 0 := by
      rw [lintegral_encard_prod_of_measurableSet hp hF hB hd hN]
      refine lintegral_eq_zero_of_ae_eq_zero (hN1.mono fun t ht ↦ ?_)
      exact lintegral_eq_zero_of_ae_eq_zero (ht.mono fun x hx ↦ by simp [hx])
    filter_upwards [(lintegral_eq_zero_iff'
      (measurableSet_solutions hF hB hN).aemeasurable_encard_section).1 h] with z hz
    simpa using hz
  have hcount : (fun z : 𝓧 × E ↦ ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A'}.encard : ℝ≥0∞))
      =ᵐ[ν.prod (volume.withDensity p)]
        fun z ↦ ({t ∈ B | F t z.1 = z.2 ∧ (t, z.1) ∈ A}.encard : ℝ≥0∞) := by
    filter_upwards [hzero] with z hz
    congr 2
    ext t
    refine and_congr_right fun htB ↦ and_congr_right fun htF ↦ ?_
    have htN : (t, z.1) ∉ N := fun h ↦ (hz ▸ ⟨htB, htF, h⟩ : t ∈ (∅ : Set E))
    exact (not_not.1 fun h ↦ htN (hNsub h)).symm
  refine ⟨(measurableSet_solutions hF hB hA').aemeasurable_encard_section.congr hcount, ?_⟩
  rw [← lintegral_congr_ae hcount, lintegral_encard_prod_of_measurableSet hp hF hB hd hA']
  refine lintegral_congr_ae (hN1.mono fun t ht ↦ lintegral_congr_ae (ht.mono fun x hx ↦ ?_))
  have : (t, x) ∈ A ↔ (t, x) ∈ A' := not_not.1 fun h ↦ hx (hNsub h)
  by_cases h : (t, x) ∈ A' <;> simp [h, this]

variable {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {ξ : Ω → E} {p : E → ℝ≥0∞}
  {F : E → 𝓧 → E} {B : Set E}

/-- **The Kac–Rice formula at an independent random level, for solutions in a random set.** Let `F`
be a jointly measurable family of self-maps of a finite-dimensional real inner product space, let
the random index `X` and the level `ξ` be independent, and let `ξ` have density `p`. If for almost
every value `x` of `X` the map `F · x` is differentiable at every point of the Borel set `B`, then
the expected number of `t ∈ B` with `F t X = ξ` and `(t, X) ∈ A` is
`∫_B E[|det DF(t, X)| p(F t X) 1_A(t, X)] dt`. The set `A` need only be null-measurable. -/
theorem lintegral_encard_levelSet_mem_eq_of_indepFun (hX : AEMeasurable X P) (hp : Measurable p)
    (hξ : HasLaw ξ (volume.withDensity p) P) (hind : IndepFun X ξ P)
    (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) {A : Set (E × 𝓧)}
    (hA : NullMeasurableSet A ((volume.restrict B).prod (P.map X))) :
    ∫⁻ ω, ({t ∈ B | F t (X ω) = ξ ω ∧ (t, X ω) ∈ A}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s (X ω)) t).det| * p (F t (X ω)) *
        A.indicator 1 (t, X ω) ∂P := by
  obtain ⟨hm, h⟩ := aemeasurable_and_lintegral_encard_prod hp hF hB hd hA
  rw [(hind.hasLaw_prod ⟨hX, rfl⟩ hξ).lintegral_comp hm, h]
  have hH := (aemeasurable_abs_det_fderiv_mul hp hF hB hd).mul (aemeasurable_one.indicator₀ hA)
  refine lintegral_congr_ae (hH.aestronglyMeasurable.prodMk_left.mono fun t ht ↦ ?_)
  exact lintegral_map' ht.aemeasurable hX

/-- **The Kac–Rice formula with marks at an independent random level.** In the setting of
`TauCeti.lintegral_encard_levelSet_mem_eq_of_indepFun`, let `g t X` be a mark at the point `t`. For
a measurable set `C`, the expected number of `t ∈ B` with `F t X = ξ` whose derivative and mark
satisfy `(DF(t, X), g t X) ∈ C` is `∫_B E[|det DF(t, X)| p(F t X) 1_C(DF(t, X), g t X)] dt`. There
is no hypothesis on the boundary of `C`, and the mark may be a function of the derivative. -/
theorem lintegral_encard_levelSet_fderiv_mem_eq_of_indepFun {G : Type*} [MeasurableSpace G]
    (hX : AEMeasurable X P) (hp : Measurable p) (hξ : HasLaw ξ (volume.withDensity p) P)
    (hind : IndepFun X ξ P) (hF : Measurable (uncurry F)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ F s x) t) {g : E → 𝓧 → G}
    (hg : AEMeasurable (uncurry g) ((volume.restrict B).prod (P.map X))) {C : Set ((E →L[ℝ] E) × G)}
    (hC : MeasurableSet C) :
    ∫⁻ ω, ({t ∈ B | F t (X ω) = ξ ω ∧
        (fderiv ℝ (fun s ↦ F s (X ω)) t, g t (X ω)) ∈ C}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s (X ω)) t).det| * p (F t (X ω)) *
        C.indicator 1 (fderiv ℝ (fun s ↦ F s (X ω)) t, g t (X ω)) ∂P :=
  lintegral_encard_levelSet_mem_eq_of_indepFun hX hp hξ hind hF hB hd
    (A := (fun q : E × 𝓧 ↦ (fderiv ℝ (fun s ↦ F s q.2) q.1, g q.1 q.2)) ⁻¹' C)
    (((aemeasurable_uncurry_fderiv hF hB hd).prodMk hg).nullMeasurableSet_preimage hC)

/-- **The Kac–Rice formula at an independent random level.** Let `F` be a jointly measurable family
of self-maps of a finite-dimensional real inner product space, let the random index `X` and the
level `ξ` be independent, and let `ξ` have density `p`. If for almost every value `x` of `X` the map
`F · x` is differentiable at every point of the Borel set `B`, then the expected number of `t ∈ B`
with `F t X = ξ` is `∫_B E[|det DF(t, X)| p(F t X)] dt`. Both sides may be infinite. -/
theorem lintegral_encard_levelSet_eq_of_indepFun (hX : AEMeasurable X P) (hp : Measurable p)
    (hξ : HasLaw ξ (volume.withDensity p) P) (hind : IndepFun X ξ P)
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
  have h := lintegral_encard_levelSet_fderiv_mem_eq_of_indepFun hX (measurable_gaussianPDF 0 v) hξ
    (hind.comp measurable_id measurable_neg) hG hB hd (g := fun _ _ ↦ ()) aemeasurable_const
    (C := {q | q.1 1 ∈ C}) (hC.preimage (by fun_prop))
  have hone (L : ℝ →L[ℝ] ℝ) : {q : (ℝ →L[ℝ] ℝ) × Unit | q.1 1 ∈ C}.indicator
      (1 : (ℝ →L[ℝ] ℝ) × Unit → ℝ≥0∞) (L, ()) = C.indicator 1 (L 1) := by
    by_cases hL : L 1 ∈ C <;> simp [hL]
  simp only [hone, mem_ofPred_eq, fderiv_apply_one_eq_deriv] at h
  simpa [← toSpanSingleton_deriv, add_eq_zero_iff_eq_neg'] using h

/-- **The zeros of a Gaussian function with an independent constant Gaussian summand.** Let `η` have
law `N(0, v)` with `v ≠ 0` and be independent of the random index `X`, and let `G` be a jointly
measurable family of functions on `ℝ` such that for almost every value `x` of `X` the function
`G · x` is differentiable at every point of the Borel set `B`. If at every `t ∈ B` the value and
derivative of `G · X` are jointly Gaussian and centred, then the mean number of zeros in `B` of
`t ↦ η + G t X` is the integral over `B` of
`π⁻¹ (A Var G'(t, X) - cov(G t X, G'(t, X))²)^(1/2) / A` with `A = v + Var (G t X)`, the variance of
`η + G t X`. -/
theorem lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal (hv : v ≠ 0)
    (hη : HasLaw η (gaussianReal 0 v) P) (hX : AEMeasurable X P) (hind : IndepFun X η P)
    (hG : Measurable (uncurry G)) (hB : MeasurableSet B)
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
  have h := lintegral_encard_zeros_add_deriv_mem_eq hv hη hX hind hG hB hd .univ
  simp only [mem_univ, and_true, indicator_univ, Pi.one_apply, mul_one] at h
  rw [h]
  exact setLIntegral_congr_fun hB fun t ht ↦
    (hgauss t ht).lintegral_abs_mul_gaussianPDF (hG0 t ht) (hG1 t ht) hv

/-- **The zeros with positive derivative of a Gaussian function with an independent constant
Gaussian summand.** In the setting of
`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`, the zeros in `B` of
`t ↦ η + G t X` at which the derivative is positive have half the intensity of all the zeros. -/
theorem lintegral_encard_zeros_add_deriv_pos_eq_of_hasLaw_gaussianReal (hv : v ≠ 0)
    (hη : HasLaw η (gaussianReal 0 v) P) (hX : AEMeasurable X P) (hind : IndepFun X η P)
    (hG : Measurable (uncurry G)) (hB : MeasurableSet B)
    (hd : ∀ᵐ x ∂P.map X, ∀ t ∈ B, DifferentiableAt ℝ (fun s ↦ G s x) t)
    (hgauss : ∀ t ∈ B, HasGaussianLaw
      (fun ω ↦ (G t (X ω), deriv (fun s ↦ G s (X ω)) t)) P)
    (hG0 : ∀ t ∈ B, ∫ ω, G t (X ω) ∂P = 0)
    (hG1 : ∀ t ∈ B, ∫ ω, deriv (fun s ↦ G s (X ω)) t ∂P = 0) :
    ∫⁻ ω, ({t ∈ B | η ω + G t (X ω) = 0 ∧ 0 < deriv (fun s ↦ G s (X ω)) t}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√((v + Var[fun ω ↦ G t (X ω); P]) * Var[fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] -
            cov[fun ω ↦ G t (X ω), fun ω ↦ deriv (fun s ↦ G s (X ω)) t; P] ^ 2) /
          (2 * Real.pi * (v + Var[fun ω ↦ G t (X ω); P]))) := by
  refine (lintegral_encard_zeros_add_deriv_mem_eq hv hη hX hind hG hB hd measurableSet_Ioi).trans
    (setLIntegral_congr_fun hB fun t ht ↦ ?_)
  rw [← (hgauss t ht).lintegral_ofReal_mul_gaussianPDF (hG0 t ht) (hG1 t ht) hv]
  refine lintegral_congr fun ω ↦ ?_
  rcases lt_or_ge 0 (deriv (fun s ↦ G s (X ω)) t) with h | h
  · simp [h, abs_of_pos h]
  · simp [h.not_gt, ENNReal.ofReal_of_nonpos h]

end Gaussian

end TauCeti
