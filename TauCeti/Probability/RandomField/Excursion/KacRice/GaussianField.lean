/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.MeasureTheory.Measure.Glue
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PathDerivative
import TauCeti.Probability.Process.Version
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel
import TauCeti.Probability.RandomField.GaussianField.LocalRegression

/-!
# The Kac–Rice formula for a Gaussian field

Let `X` be a Gaussian field on `ℝⁿ` with values in `ℝⁿ` whose paths are almost surely continuously
differentiable, and let `X t` have the nondegenerate law `N(m t, S t)` at every point `t` of a Borel
set `B`. The mean number of points `t ∈ B` with `X t = u` is

`∫_B p_t(u) E[|det (DX(t) - R t (X t) + R t u)|] dt`,

where `p_t` is the density of `N(m t, S t)` and `R t` is the regression of the derivative `DX(t)` on
the value `X t`: a linear map for which `DX(t) - R t (X t)` is independent of `X t`. The random
operator `DX(t) - R t (X t) + R t u` has the conditional law of `DX(t)` given `X t = u`, so the
integrand is `p_t(u) E[|det DX(t)| | X t = u]`.

The formula holds for every level `u`, not only for almost every one, for every Borel set `B`, and
both sides may be infinite. There is no hypothesis on the boundary of `B` or on the modulus of
continuity of the derivative, and the joint law of `X t` and `DX(t)` may be degenerate.

## Method

Near a point `t₀` where `X t₀` is nondegenerate, the points with `X t = u` are the points where a
field `F t`, independent of `X t₀`, takes the random level `X t₀`
(`ProbabilityTheory.IsGaussianProcess.exists_isOpen_measurable_eq_iff`). By the Kac–Rice formula at
an independent level (`TauCeti.lintegral_encard_levelSet_eq_of_indepFun`) the mean number of these
points has near `t₀` the density `t ↦ E[|det DF(t)| p(F t)]`, with `p` the density of `X t₀`. This
density depends on the choice of `t₀`, but it is continuous in `t`, so its value at `t` does not.
At `t = t₀` it is evaluated without a computation, because there `F t₀ = u` is not random and
`DF(t₀)` is `DX(t₀) - R t₀ (X t₀) + R t₀ u` up to the sign.

## Main results

* `ProbabilityTheory.IsGaussianProcess.lintegral_encard_levelSet_eq`: the Kac–Rice formula.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, §11.2, Corollary 11.2.2. The proof there is different, and needs a logarithmic modulus of
  continuity for the derivative.
* J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley,
  2009, Theorem 6.2. There it is a hypothesis that almost surely no solution of `X t = u` has a
  singular derivative.
-/

public section

open Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {X : EuclideanSpace ℝ ι → Ω → EuclideanSpace ℝ ι}

/-- The function `|det L| p(y)` of the value `y` and the derivative `L` of a field, with `p` a
nondegenerate Gaussian density, has polynomial growth. -/
private theorem exists_abs_det_mul_multivariateGaussianPDFReal_le (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      ‖|x.2.det| * multivariateGaussianPDFReal m S x.1‖ ≤
        C * (1 + ‖x‖) ^ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
  let K : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Real.rpow_nonneg hS.det_pos.le _)
  have hp (x : EuclideanSpace ℝ ι) : multivariateGaussianPDFReal m S x ≤ K := by
    rw [multivariateGaussianPDFReal_def]
    refine mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 ?_)
    have h : 0 ≤ inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) :=
      (Matrix.isPositive_toEuclideanLin_iff.2 hS.inv.posSemidef).inner_nonneg_right _
    linarith
  refine ⟨K, fun x ↦ ?_⟩
  rw [norm_mul, Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _), Real.norm_eq_abs,
    abs_abs, mul_comm]
  have hdet : |x.2.det| ≤ (1 + ‖x‖) ^ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    refine (x.2.norm_det_le_opNorm_pow).trans ?_
    gcongr
    linarith [norm_snd_le x]
  exact mul_le_mul (hp _) hdet (abs_nonneg _) hK

/-- The Kac–Rice formula at the independent level `X t₀`, near a point `t₀` where the field is
nondegenerate. The field `t ↦ A t u + (X t₀ - A t (X t))` is independent of `X t₀`, and near `t₀` it
takes the value `X t₀` where `X` takes the value `u`. -/
private theorem exists_isOpen_lintegral_encard_levelSet_eq (hX : IsGaussianProcess X P)
    (hXm : ∀ t, Measurable (X t)) {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (hd : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) {t₀ : EuclideanSpace ℝ ι} (ht₀ : t₀ ∈ U)
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hlaw : HasLaw (X t₀) (multivariateGaussian m S) P) (hcov : HasCrossCov P (X t₀) (X t₀) S)
    (u : EuclideanSpace ℝ ι) :
    ∃ V ⊆ U, IsOpen V ∧ t₀ ∈ V ∧
      ∃ A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι, A t₀ = 1 ∧
        ContDiffOn ℝ 1 A V ∧ (∀ t ∈ V, IndepFun (fun ω ↦ A t (X t ω) - X t₀ ω) (X t₀) P) ∧
        ∀ B ⊆ V, MeasurableSet B → ∫⁻ ω, ({t ∈ B | X t ω = u}.encard : ℝ≥0∞) ∂P =
          ∫⁻ t in B, ∫⁻ ω,
            ENNReal.ofReal |(fderiv ℝ (fun s ↦ A s u + (X t₀ ω - A s (X s ω))) t).det| *
              multivariateGaussianPDF m S (A t u + (X t₀ ω - A t (X t ω))) ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨W, hWo, htW, A, hA₀, -, -, m', hm', hind, hF⟩ :=
    hX.exists_isOpen_measurable_eq_iff hXm hcov hS.isUnit <|
      Filter.mem_of_superset (hU.mem_nhds ht₀)
        fun t ht ω ↦ ((hd ω).contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  obtain ⟨F, hFm, hFd, hFeq, hFiff⟩ := hF u
  have hFZ {t : EuclideanSpace ℝ ι} (ht : t ∈ W) (ω : Ω) :
      F t ω = A t u + (X t₀ ω - A t (X t ω)) := by
    rw [hFeq t ht ω]
    abel
  have hYind (t : EuclideanSpace ℝ ι) (ht : t ∈ W) :
      IndepFun (fun ω ↦ A t (X t ω) - X t₀ ω) (X t₀) P := by
    have hYm : Measurable[m'] fun ω ↦ A t (X t ω) - X t₀ ω := by
      have h : Measurable[m'] fun ω ↦ A t u - F t ω :=
        (hFm.comp measurable_prodMk_left).const_sub _
      simpa only [hFeq t ht, sub_sub_cancel] using h
    exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind hYm.comap_le)
  have hVo : IsOpen (W ∩ U) := hWo.inter hU
  refine ⟨W ∩ U, inter_subset_right, hVo, ⟨htW, ht₀⟩, A, hA₀,
    hX.contDiffOn_of_indepFun_apply_sub hcov hS.isUnit hVo
      (.of_forall fun ω ↦ (hd ω).mono inter_subset_right) fun t ht ↦ hYind t ht.1,
    fun t ht ↦ hYind t ht.1, fun B hBV hB ↦ ?_⟩
  have hset (ω : Ω) : {t ∈ B | X t ω = u} = {t ∈ B | F t ω = X t₀ ω} := by
    ext t
    exact and_congr_right fun ht ↦ (hFiff t (hBV ht).1 ω).symm
  simp_rw [hset]
  have hid : @IndepFun Ω Ω _ mΩ m' _ id (X t₀) P :=
    (@IndepFun_iff_Indep Ω Ω _ mΩ m' _ id (X t₀) P).2 (by rwa [MeasurableSpace.comap_id])
  have h := @lintegral_encard_levelSet_eq_of_indepFun Ω Ω _ mΩ m' _ _ _ _ _ P _ id (X t₀)
    (measurable_id'' hm').aemeasurable _ (measurable_multivariateGaussianPDF m S)
    (by rwa [← multivariateGaussian_eq_withDensity hS]) hid F hFm B hB
    (.of_forall fun ω t ht ↦ (hFd ω).differentiableAt (hWo.mem_nhds (hBV ht).1))
  refine h.trans (setLIntegral_congr_fun hB fun t ht ↦ lintegral_congr fun ω ↦ ?_)
  have hev : (F · ω) =ᶠ[𝓝 t] fun s ↦ A s u + (X t₀ ω - A s (X s ω)) :=
    Filter.mem_of_superset (hWo.mem_nhds (hBV ht).1) fun s hs ↦ hFZ hs ω
  simp only [id_eq]
  rw [hev.fderiv_eq, hFZ (hBV ht).1]

/-- The local density of the mean number of solutions, which is given by
`exists_isOpen_lintegral_encard_levelSet_eq`, is continuous. -/
private theorem continuousOn_lintegral_abs_det_fderiv_mul (hX : IsGaussianProcess X P)
    {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V) (hd : ∀ ω, ContDiffOn ℝ 1 (X · ω) V)
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : ContDiffOn ℝ 1 A V) (t₀ u m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ContinuousOn (fun t ↦ ∫⁻ ω,
      ENNReal.ofReal |(fderiv ℝ (fun s ↦ A s u + (X t₀ ω - A s (X s ω))) t).det| *
        multivariateGaussianPDF m S (A t u + (X t₀ ω - A t (X t ω))) ∂P) V := by
  let Z (t : EuclideanSpace ℝ ι) (ω : Ω) : EuclideanSpace ℝ ι := X t₀ ω - A t (X t ω)
  have hc : ContDiffOn ℝ 1 (fun t ↦ A t u) V := hA.clm_apply contDiffOn_const
  have hZ : IsGaussianProcess Z P := by
    classical
    exact hX.of_isGaussianProcess fun t ↦ ⟨{t, t₀},
      .proj ⟨t₀, by simp⟩ - (A t).comp (.proj ⟨t, by simp⟩), fun ω ↦ rfl⟩
  have hZd (ω : Ω) : ContDiffOn ℝ 1 (Z · ω) V := contDiffOn_const.sub (hA.clm_apply (hd ω))
  have hdiff {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : ContDiffOn ℝ 1 f V)
      {t : EuclideanSpace ℝ ι} (ht : t ∈ V) : DifferentiableAt ℝ f t :=
    (hf.contDiffAt (hV.mem_nhds ht)).differentiableAt one_ne_zero
  let G (x : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) : ℝ :=
    |x.2.det| * multivariateGaussianPDFReal m S x.1
  have hG : Continuous G := (ContinuousLinearMap.continuous_det.comp continuous_snd).abs.mul
    ((continuous_multivariateGaussianPDFReal m S).comp continuous_fst)
  have hG0 (x) : 0 ≤ G x := mul_nonneg (abs_nonneg _) (multivariateGaussianPDFReal_nonneg _ _ _)
  obtain ⟨C, hC⟩ := exists_abs_det_mul_multivariateGaussianPDFReal_le m hS
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (hZ.continuousOn_integral_comp_fderiv hV (.of_forall hZd) hc hG hC)).congr fun t ht ↦ ?_
  have hlawZ := (hZ.hasGaussianLaw_prodMk_fderiv (.of_forall fun ω ↦ hdiff (hZd ω) ht)).add_const
    (A t u, fderiv ℝ (fun s ↦ A s u) t)
  simp only [Prod.mk_add_mk, add_comm _ (A t u), add_comm _ (fderiv ℝ (fun s ↦ A s u) t)] at hlawZ
  have hint := memLp_one_iff_integrable.1 (hlawZ.memLp_comp_of_norm_le
    (hG.measurable.comp_aemeasurable hlawZ.aemeasurable).aestronglyMeasurable hC ENNReal.one_ne_top)
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ hG0 _)).symm
  refine lintegral_congr fun ω ↦ ?_
  rw [((hdiff hc ht).hasFDerivAt.fun_add (hdiff (hZd ω) ht).hasFDerivAt).fderiv,
    Function.comp_apply, ENNReal.ofReal_mul (abs_nonneg _), multivariateGaussianPDF_def]

/-- The value at `t₀` of the local density of the mean number of solutions is the Kac–Rice
integrand. -/
private theorem lintegral_abs_det_fderiv_mul_eq (hX : IsGaussianProcess X P)
    {t₀ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hcov : HasCrossCov P (X t₀) (X t₀) S)
    (hSu : IsUnit S) (hd : ∀ ω, DifferentiableAt ℝ (X · ω) t₀)
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA₀ : A t₀ = 1)
    (hA : DifferentiableAt ℝ A t₀)
    (hind : ∀ᶠ t in 𝓝 t₀, IndepFun (fun ω ↦ A t (X t ω) - X t₀ ω) (X t₀) P)
    {R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hR : IndepFun (fun ω ↦ fderiv ℝ (X · ω) t₀ - R (X t₀ ω)) (X t₀) P)
    (u m : EuclideanSpace ℝ ι) :
    ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ A s u + (X t₀ ω - A s (X s ω))) t₀).det| *
        multivariateGaussianPDF m S (A t₀ u + (X t₀ ω - A t₀ (X t₀ ω))) ∂P =
      multivariateGaussianPDF m S u *
        ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (X · ω) t₀ - R (X t₀ ω) + R u).det| ∂P := by
  have hflip := hX.fderiv_flip_eq_neg_of_indepFun hcov hSu (.of_forall hd) hA₀ hA hind hR
  have hval (ω : Ω) : A t₀ u + (X t₀ ω - A t₀ (X t₀ ω)) = u := by simp [hA₀]
  have hder (ω : Ω) : fderiv ℝ (fun s ↦ A s u + (X t₀ ω - A s (X s ω))) t₀ =
      -(fderiv ℝ (X · ω) t₀ - R (X t₀ ω) + R u) := by
    rw [((hA.hasFDerivAt.clm_apply (hasFDerivAt_const u t₀)).fun_add
      ((hA.hasFDerivAt.clm_apply (hd ω).hasFDerivAt).const_sub (X t₀ ω))).fderiv, hflip, hA₀]
    ext v
    simp
    abel
  have hdet (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : |(-L).det| = |L.det| := by
    simpa only [LinearMap.normDet_eq_abs_det, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_neg] using LinearMap.normDet_neg L.toLinearMap
  simp only [hval, hder, hdet]
  rw [lintegral_mul_const' _ _ (multivariateGaussianPDF_ne_top _ _ _), mul_comm]

/-- The Kac–Rice formula for a Gaussian field all of whose paths are continuously differentiable. -/
private theorem lintegral_encard_levelSet_eq_of_forall (hX : IsGaussianProcess X P)
    (hXm : ∀ t, Measurable (X t)) {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (hd : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {B : Set (EuclideanSpace ℝ ι)} (hB : MeasurableSet B) (hBU : B ⊆ U)
    {m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hS : ∀ t ∈ B, (S t).PosDef) (hlaw : ∀ t ∈ B, HasLaw (X t) (multivariateGaussian (m t) (S t)) P)
    {R : EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hR : ∀ t ∈ B, IndepFun (fun ω ↦ fderiv ℝ (X · ω) t - R t (X t ω)) (X t) P)
    (u : EuclideanSpace ℝ ι) :
    ∫⁻ ω, ({t ∈ B | X t ω = u}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, multivariateGaussianPDF (m t) (S t) u *
        ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (X · ω) t - R t (X t ω) + R t u).det| ∂P := by
  have := hX.isProbabilityMeasure
  -- The mean number of solutions is a measure `ν` on the subsets of `U`.
  have hs : MeasurableSet {q : EuclideanSpace ℝ ι × Ω | q.1 ∈ U ∧ X q.1 q.2 = u} := by
    have h := measurable_indicator_uncurry_of_continuousOn hU.measurableSet
      (fun ω ↦ (hd ω).continuousOn) fun t _ ↦ hXm t
    convert (measurable_fst hU.measurableSet).inter (h (measurableSet_singleton u)) using 1
    ext q
    refine and_congr_right fun hq ↦ ?_
    simp [indicator_of_mem (s := U ×ˢ (univ : Set Ω)) (mk_mem_prod hq (mem_univ q.2)), uncurry]
  obtain ⟨ν, hν⟩ := hs.exists_measure_eq_lintegral_encard_section P
  have hνU {B' : Set (EuclideanSpace ℝ ι)} (hB' : MeasurableSet B') (hBU' : B' ⊆ U) :
      ν B' = ∫⁻ ω, ({t ∈ B' | X t ω = u}.encard : ℝ≥0∞) ∂P := by
    rw [hν B' hB']
    refine lintegral_congr fun ω ↦ ?_
    congr 3
    ext t
    exact and_congr_right fun ht ↦ and_iff_right (hBU' ht)
  rw [← hνU hB hBU]
  refine hB.measure_eq_setLIntegral_of_forall_nhds fun t ht ↦ ?_
  have hcov : HasCrossCov P (X t) (X t) (S t) :=
    hasCrossCov_iff.2 ((hlaw t ht).covariance_inner_multivariateGaussian (hS t ht).posSemidef)
  obtain ⟨V, hVU, hVo, htV, A, hA₀, hA, hind, hg⟩ :=
    hX.exists_isOpen_lintegral_encard_levelSet_eq hXm hU hd (hBU ht) (hS t ht) (hlaw t ht) hcov u
  have hVt : V ∈ 𝓝 t := hVo.mem_nhds htV
  refine ⟨V, hVo, htV, _, hX.continuousOn_lintegral_abs_det_fderiv_mul hVo
    (fun ω ↦ (hd ω).mono hVU) hA t u (m t) (hS t ht), Measure.ext fun s hs ↦ ?_,
    hX.lintegral_abs_det_fderiv_mul_eq hcov (hS t ht).isUnit
      (fun ω ↦ (((hd ω).mono hVU).contDiffAt hVt).differentiableAt one_ne_zero) hA₀
      ((hA.contDiffAt hVt).differentiableAt one_ne_zero)
      (Filter.mem_of_superset hVt hind) (hR t ht) u (m t)⟩
  have hsV := hs.inter hVo.measurableSet
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, withDensity_apply _ hsV,
    hνU hsV (inter_subset_right.trans hVU), hg _ inter_subset_right hsV]

/-- **The Kac–Rice formula for a Gaussian field.** Let `X` be a Gaussian field with values in `ℝⁿ`
whose paths are almost surely continuously differentiable on an open set `U ⊆ ℝⁿ`, and let `X t`
have the nondegenerate law `N(m t, S t)` at every point `t` of a Borel set `B ⊆ U`. Let `R t` be the
regression of the derivative `DX(t)` on the value `X t`, so that `DX(t) - R t (X t)` is independent
of `X t`. For every level `u` the mean number of points `t ∈ B` with `X t = u` is the integral over
`t ∈ B` of the density of `X t` at `u` times `E[|det (DX(t) - R t (X t) + R t u)|]`, the conditional
mean of `|det DX(t)|` given `X t = u`. Both sides may be infinite. -/
theorem lintegral_encard_levelSet_eq (hX : IsGaussianProcess X P)
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hd : ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (X · ω) U)
    {B : Set (EuclideanSpace ℝ ι)} (hB : MeasurableSet B) (hBU : B ⊆ U)
    {m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hS : ∀ t ∈ B, (S t).PosDef) (hlaw : ∀ t ∈ B, HasLaw (X t) (multivariateGaussian (m t) (S t)) P)
    {R : EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hR : ∀ t ∈ B, IndepFun (fun ω ↦ fderiv ℝ (X · ω) t - R t (X t ω)) (X t) P)
    (u : EuclideanSpace ℝ ι) :
    ∫⁻ ω, ({t ∈ B | X t ω = u}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, multivariateGaussianPDF (m t) (S t) u *
        ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (X · ω) t - R t (X t ω) + R t u).det| ∂P := by
  -- On `U` the field is replaced by a measurable version all of whose paths are regular.
  obtain ⟨Y, hYm, hYae, hYX, hY⟩ := exists_stronglyMeasurable_eqOn_of_ae_continuousOn
    (fun t ↦ (hX.aemeasurable t).aestronglyMeasurable) (hd.mono fun ω hω ↦ hω.continuousOn) 0 hd
  have hYd (ω : Ω) : ContDiffOn ℝ 1 (Y · ω) U :=
    (hY ω).elim (fun h ↦ h.1.congr h.2) fun h ↦ contDiffOn_const.congr h
  have hYf {ω : Ω} (hω : EqOn (Y · ω) (X · ω) U) {t : EuclideanSpace ℝ ι} (ht : t ∈ B) :
      fderiv ℝ (Y · ω) t = fderiv ℝ (X · ω) t :=
    (hω.eventuallyEq_of_mem (hU.mem_nhds (hBU ht))).fderiv_eq
  have h := (hX.congr fun t ↦ (hYae t).symm).lintegral_encard_levelSet_eq_of_forall
    (fun t ↦ (hYm t).measurable) hU hYd hB hBU hS (fun t ht ↦ (hlaw t ht).congr (hYae t)) (R := R)
    (fun t ht ↦ (hR t ht).congr
      (hYX.mono fun ω hω ↦ by simp only [hYf hω ht, hω (hBU ht)]) (hYae t).symm) u
  convert h using 1
  · refine lintegral_congr_ae (hYX.mono fun ω hω ↦ ?_)
    have hset : {t ∈ B | X t ω = u} = {t ∈ B | Y t ω = u} := by
      ext t
      exact and_congr_right fun ht ↦ by simp only [hω (hBU ht)]
    simp only [hset]
  · refine setLIntegral_congr_fun hB fun t ht ↦ ?_
    congr 1
    exact lintegral_congr_ae (hYX.mono fun ω hω ↦ by simp only [hYf hω ht, hω (hBU ht)])

end ProbabilityTheory.IsGaussianProcess
