/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Independence.PointwiseConditioning
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Probability.Independence.FDeriv
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The Kac–Rice integrand from an independent random level

Let `X` be a random field from a finite-dimensional real vector space `E` to itself. Suppose that,
near a point `t`, in a frame of invertible linear maps `A s` depending differentiably on `s`,

`A s (X s) = ξ + Y s`, with the field `Y` independent of the random vector `ξ`.

For a Gaussian field with differentiable paths and `X t₀` nondegenerate this holds near `t₀` with
`ξ = X t₀`, by regression of the field on `X t₀`. Then `X s = u` if and only if `F s = ξ`, where
`F s = A s u - Y s` is independent of the level `ξ`. If `ξ` has density `p`, the area formula and
Tonelli's theorem give the expected number of solutions of `F s = ξ` as the integral over `t` of
`E[|det DF(t)| p(F t)]`. This file identifies that integrand with the one of the Kac–Rice formula,

`E[|det DF(t)| p(F t)] = q(u) E[|det (DX(t) - R (X t) + R u)|]`,

where `q` is the continuous density of `X t` and `R` a regression of the derivative `DX(t)` on the
value `X t`: a continuous function for which `DX(t) - R (X t)` is independent of `X t`. The right
side is `q(u) E[|det DX(t)| | X t = u]`. The identity holds at every level `u`, as is needed to
count the points where the field takes one given value, and the frame `A` has disappeared from the
right side.

A mark, that is a further random variable of the form `c ξ + Z` with `Z` independent of `ξ` jointly
with `Y`, is carried along and conditioned on `X t = u` together with the derivative, and both sides
may contain an arbitrary weight in the derivative and the mark. The weight `1` gives the identity
above.

## Main results

* `TauCeti.lintegral_abs_det_fderiv_mul_comp_mul_eq_mul_lintegral`: the identity, when `ξ` is
  independent of `(Y t, DY(t), Z)`.
* `TauCeti.lintegral_abs_det_fderiv_mul_comp_mul_eq_mul_lintegral_of_mem_nhds`: the identity, when
  `ξ` is independent of `Z` and the values of `Y` near `t`.
* `TauCeti.lintegral_abs_det_fderiv_mul_multivariateGaussianPDF_mul_eq`: the case where `ξ` and
  `X t` are Gaussian.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, §11.2, for the Kac–Rice integrand and Gaussian regression.
* J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley,
  2009, Chapter 6, for the conditional form of the integrand.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Ring

namespace TauCeti

variable {Ω E K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → E →L[ℝ] E} {X Y : E → Ω → E}
  {ξ : Ω → E} {t : E}

/-- The derivatives in the frame `A`: if `A s (x s) = z + y s` near `t`, then
`Dy(t) = A(t) Dx(t) + DA(t)(x t)`. -/
private theorem hasFDerivAt_of_apply_eq_add (hA : DifferentiableAt ℝ A t) {x y : E → E} {z : E}
    (hx : DifferentiableAt ℝ x t) (h : ∀ᶠ s in 𝓝 t, A s (x s) = z + y s) :
    HasFDerivAt y ((A t).comp (fderiv ℝ x t) + (fderiv ℝ A t).flip (x t)) t := by
  refine ((hA.hasFDerivAt.clm_apply hx.hasFDerivAt).sub_const z).congr_of_eventuallyEq ?_
  filter_upwards [h] with s hs
  rw [hs, add_sub_cancel_left]

/-- For a linear automorphism `a`, `|det a| |det (a⁻¹ (L - M))| = |det (M - L)|`. -/
private theorem ofReal_abs_det_mul_ofReal_abs_det_symm_comp_sub (a : E ≃L[ℝ] E)
    (L M : E →L[ℝ] E) :
    ENNReal.ofReal |(a : E →L[ℝ] E).det| *
        ENNReal.ofReal |((a.symm : E →L[ℝ] E).comp (L - M)).det| =
      ENNReal.ofReal |(M - L).det| := by
  have h : (a : E →L[ℝ] E).det * ((a.symm : E →L[ℝ] E).comp (L - M)).det = (L - M).det := by
    rw [← ContinuousLinearMap.det_comp, ← ContinuousLinearMap.comp_assoc,
      ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.id_comp]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, h, ← neg_sub M L, ← neg_one_smul ℝ (M - L),
    ContinuousLinearMap.det_smul]
  simp [abs_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {p q : E → ℝ≥0∞} {C : ℝ≥0∞}

/-- **The Kac–Rice integrand with marks, from an independent level.** Let `A s (X s) = ξ + Y s` for
`s` near `t`, where `A` is differentiable at `t` with `A t` invertible and almost every path of `X`
is differentiable at `t`. Let `ξ` have a bounded continuous density `p` and be independent of
`(Y t, DY(t), Z)`, and let `X t` have a continuous density `q`. Consider the mark `c ξ + Z`, with
`c` continuous, and a continuous function `R` such that the residual `(DX(t), c ξ + Z) - R (X t)` is
independent of `X t`. For the field `F s = A s u - Y s`, whose solutions of `F s = ξ` near `t` are
those of `X s = u`, and for every level `u` and measurable `h ≥ 0`,

`E[|det DF(t)| p(F t) h(-(A t)⁻¹ DF(t), c (F t) + Z)] = q(u) E[|det W.1| h(W)]`

with `W = (DX(t), c ξ + Z) - R (X t) + R u`, which has the conditional law of `(DX(t), c ξ + Z)`
given `X t = u`. On the left, `-(A t)⁻¹ DF(t)` and `c (F t) + Z` are the derivative of `X` and the
mark when `F t = ξ`. -/
theorem lintegral_abs_det_fderiv_mul_comp_mul_eq_mul_lintegral [IsFiniteMeasure P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [MeasurableSpace K]
    [BorelSpace K] (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hXd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t)
    (hAX : ∀ᵐ ω ∂P, ∀ᶠ s in 𝓝 t, A s (X s ω) = ξ ω + Y s ω) {Z : Ω → K} {c : E → K}
    (hc : Continuous c) (hV : AEMeasurable (fun ω ↦ (Y t ω, fderiv ℝ (Y · ω) t, Z ω)) P)
    (hind : IndepFun (fun ω ↦ (Y t ω, fderiv ℝ (Y · ω) t, Z ω)) ξ P)
    (hp : Continuous p) (hC : C ≠ ∞) (hpC : ∀ x, p x ≤ C) (hξ : HasLaw ξ (μ.withDensity p) P)
    (hq : Continuous q) (hXq : HasLaw (X t) (μ.withDensity q) P) {R : E → (E →L[ℝ] E) × K}
    (hR : Continuous R)
    (hres : IndepFun (fun ω ↦ (fderiv ℝ (X · ω) t, c (ξ ω) + Z ω) - R (X t ω)) (X t) P) (u : E)
    {h : (E →L[ℝ] E) × K → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ A s u - Y s ω) t).det| * p (A t u - Y t ω) *
        h (-((A t)⁻¹ʳ.comp (fderiv ℝ (fun s ↦ A s u - Y s ω) t)), c (A t u - Y t ω) + Z ω) ∂P =
      q u * ∫⁻ ω, (let W := (fderiv ℝ (X · ω) t, c (ξ ω) + Z ω) - R (X t ω) + R u
        ENNReal.ofReal |W.1.det| * h W) ∂P := by
  obtain ⟨a, ha⟩ := ContinuousLinearMap.isInvertible_iff_isUnit.2 hAt
  have hainv : (A t)⁻¹ʳ = a.symm := by
    rw [← ha, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  have hax (x : E) : A t x = a x := by rw [← ha, ContinuousLinearEquiv.coe_coe]
  let B : E →L[ℝ] E →L[ℝ] E := (fderiv ℝ A t).flip
  -- The derivative of `X` and the mark as a function of the value of `X` and of `(Y, DY, Z)`.
  let Ψ : E → E × (E →L[ℝ] E) × K → (E →L[ℝ] E) × K := fun x v ↦
    ((a.symm : E →L[ℝ] E).comp (v.2.1 - B x), c (a x - v.1) + v.2.2)
  have hΨc : Continuous (uncurry Ψ) := by fun_prop
  have hY : ∀ᵐ ω ∂P, HasFDerivAt (Y · ω) ((A t).comp (fderiv ℝ (X · ω) t) + B (X t ω)) t := by
    filter_upwards [hXd, hAX] with ω h₁ h₂ using hasFDerivAt_of_apply_eq_add hA h₁ h₂
  have hD : ∀ᵐ ω ∂P, (fderiv ℝ (X · ω) t, c (ξ ω) + Z ω) =
      Ψ (X t ω) (Y t ω, fderiv ℝ (Y · ω) t, Z ω) := by
    filter_upwards [hY, hAX] with ω h₁ h₂
    have h₃ : a (X t ω) - Y t ω = ξ ω := by
      rw [← hax, h₂.self_of_nhds, add_sub_cancel_right]
    simp only [Ψ, h₁.fderiv, h₃, add_sub_cancel_right, ← ha]
    congr 1
    ext v
    simp
  have key := lintegral_abs_det_mul_comp_sub_mul_eq_mul_lintegral hV hp hC hpC hξ hind (a := a)
    (Ψ := Ψ) (y := Prod.fst) measurable_fst (hAX.mono fun ω hω ↦ (hax _).symm.trans hω.self_of_nhds)
    (fun x ↦ (hΨc.comp (Continuous.prodMk_right x)).measurable)
    (fun v ↦ hΨc.comp (Continuous.prodMk_left v)) hD hq hXq hR hres u
    (h := fun W ↦ ENNReal.ofReal |W.1.det| * h W)
    (((continuous_abs.comp ContinuousLinearMap.continuous_det).measurable.comp
      measurable_fst).ennreal_ofReal.mul hh)
  rw [← key]
  refine lintegral_congr_ae ?_
  filter_upwards [hY] with ω hω
  have hF : fderiv ℝ (fun s ↦ A s u - Y s ω) t = B u - fderiv ℝ (Y · ω) t := by
    rw [hω.fderiv]
    exact (((hA.hasFDerivAt.clm_apply (hasFDerivAt_const u t)).sub hω).congr_fderiv
      (by simp [B])).fderiv
  have hΨ₁ : -((A t)⁻¹ʳ.comp (fderiv ℝ (fun s ↦ A s u - Y s ω) t)) =
      (a.symm : E →L[ℝ] E).comp (fderiv ℝ (Y · ω) t - B u) := by
    rw [hF, hainv, ← ContinuousLinearMap.comp_neg, neg_sub]
  rw [hΨ₁, hF, ← ofReal_abs_det_mul_ofReal_abs_det_symm_comp_sub a, hax]
  simp only [Ψ]
  ring

/-- **The Kac–Rice integrand with marks, from a level independent of the field near the point.**
This is `lintegral_abs_det_fderiv_mul_comp_mul_eq_mul_lintegral` with the independence of `ξ` and
`(Y t, DY(t), Z)` derived from that of `ξ` and `Z` together with the values of `Y` on a
neighbourhood `V` of `t`. -/
theorem lintegral_abs_det_fderiv_mul_comp_mul_eq_mul_lintegral_of_mem_nhds [IsProbabilityMeasure P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [MeasurableSpace K]
    [BorelSpace K] (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hXd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t)
    (hAX : ∀ᵐ ω ∂P, ∀ᶠ s in 𝓝 t, A s (X s ω) = ξ ω + Y s ω) {Z : Ω → K} {c : E → K}
    (hc : Continuous c) (hZ : AEMeasurable Z P) {V : Set E} (hV : V ∈ 𝓝 t)
    (hYm : ∀ s ∈ V, AEMeasurable (Y s) P)
    (hind : IndepFun (fun ω ↦ (Z ω, fun s : V ↦ Y s ω)) ξ P)
    (hp : Continuous p) (hC : C ≠ ∞) (hpC : ∀ x, p x ≤ C) (hξ : HasLaw ξ (μ.withDensity p) P)
    (hq : Continuous q) (hXq : HasLaw (X t) (μ.withDensity q) P) {R : E → (E →L[ℝ] E) × K}
    (hR : Continuous R)
    (hres : IndepFun (fun ω ↦ (fderiv ℝ (X · ω) t, c (ξ ω) + Z ω) - R (X t ω)) (X t) P) (u : E)
    {h : (E →L[ℝ] E) × K → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ A s u - Y s ω) t).det| * p (A t u - Y t ω) *
        h (-((A t)⁻¹ʳ.comp (fderiv ℝ (fun s ↦ A s u - Y s ω) t)), c (A t u - Y t ω) + Z ω) ∂P =
      q u * ∫⁻ ω, (let W := (fderiv ℝ (X · ω) t, c (ξ ω) + Z ω) - R (X t ω) + R u
        ENNReal.ofReal |W.1.det| * h W) ∂P := by
  have := FiniteDimensional.proper ℝ E
  have := FiniteDimensional.proper ℝ K
  have ht := mem_of_mem_nhds hV
  have hYd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (Y · ω) t := by
    filter_upwards [hXd, hAX] with ω h₁ h₂
    exact (hasFDerivAt_of_apply_eq_add hA h₁ h₂).differentiableAt
  have hY : IndepFun (fun ω ↦ ((Z ω, Y t ω), fderiv ℝ (Y · ω) t)) ξ P :=
    IndepFun.prodMk_fderiv hV hYm (hZ.prodMk (hYm t ht)) hξ.aemeasurable hYd
      (hind.comp (φ := fun z : K × (V → E) ↦ ((z.1, z.2 ⟨t, ht⟩), z.2)) (by fun_prop) measurable_id)
  have hDY : AEMeasurable (fun ω ↦ fderiv ℝ (Y · ω) t) P :=
    (aestronglyMeasurable_fderiv_of_ae_differentiableAt (f := fun ω s ↦ Y s ω)
      (Filter.mem_of_superset hV fun s hs ↦ (hYm s hs).aestronglyMeasurable) hYd).aemeasurable
  exact lintegral_abs_det_fderiv_mul_comp_mul_eq_mul_lintegral hA hAt hXd hAX hc
    ((hYm t ht).prodMk (hDY.prodMk hZ))
    (hY.comp (φ := fun v ↦ (v.1.2, v.2, v.1.1)) (by fun_prop) measurable_id) hp hC hpC hξ hq hXq hR
    hres u hh

/-- **The Kac–Rice integrand with marks, from an independent Gaussian level.** Let
`A s (X s) = ξ + Y s` for `s` near `t`, where `A` is differentiable at `t` with `A t` invertible,
almost every path of `X` is differentiable at `t`, and `ξ` is independent of `Z` together with the
values of `Y` on a neighbourhood `V` of `t`. Let `ξ` and `X t` have the nondegenerate laws `N(m, S)`
and `N(m', S')`. Consider the mark `c ξ + Z`, with `c` continuous, and a continuous function `R`,
for instance the linear regression, such that `(DX(t), c ξ + Z) - R (X t)` is independent of `X t`.
Then, for the field `F s = A s u - Y s`, every level `u` and every measurable `h ≥ 0`, the mean of
`|det DF(t)| h(-(A t)⁻¹ DF(t), c (F t) + Z)` weighted by the density of `ξ` at `F t` is the density
of `X t` at `u` times the mean of `|det W.1| h(W)`, where
`W = (DX(t), c ξ + Z) - R (X t) + R u`. -/
theorem lintegral_abs_det_fderiv_mul_multivariateGaussianPDF_mul_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K]
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {X Y : EuclideanSpace ℝ ι → Ω → EuclideanSpace ℝ ι} {ξ : Ω → EuclideanSpace ℝ ι}
    {t : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hXd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t)
    (hAX : ∀ᵐ ω ∂P, ∀ᶠ s in 𝓝 t, A s (X s ω) = ξ ω + Y s ω) {Z : Ω → K}
    {c : EuclideanSpace ℝ ι → K} (hc : Continuous c) (hZ : AEMeasurable Z P)
    {V : Set (EuclideanSpace ℝ ι)} (hV : V ∈ 𝓝 t) (hYm : ∀ s ∈ V, AEMeasurable (Y s) P)
    (hind : IndepFun (fun ω ↦ (Z ω, fun s : V ↦ Y s ω)) ξ P) {m m' : EuclideanSpace ℝ ι}
    {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef)
    (hξ : HasLaw ξ (multivariateGaussian m S) P) (hXt : HasLaw (X t) (multivariateGaussian m' S') P)
    {R : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) × K}
    (hR : Continuous R)
    (hres : IndepFun (fun ω ↦ (fderiv ℝ (X · ω) t, c (ξ ω) + Z ω) - R (X t ω)) (X t) P)
    (u : EuclideanSpace ℝ ι)
    {h : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) × K → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ A s u - Y s ω) t).det| *
        Probability.multivariateGaussianPDF m S (A t u - Y t ω) *
        h (-((A t)⁻¹ʳ.comp (fderiv ℝ (fun s ↦ A s u - Y s ω) t)), c (A t u - Y t ω) + Z ω) ∂P =
      Probability.multivariateGaussianPDF m' S' u *
        ∫⁻ ω, (let W := (fderiv ℝ (X · ω) t, c (ξ ω) + Z ω) - R (X t ω) + R u
          ENNReal.ofReal |W.1.det| * h W) ∂P := by
  have := hξ.isProbabilityMeasure
  rw [Probability.multivariateGaussian_eq_withDensity hS] at hξ
  rw [Probability.multivariateGaussian_eq_withDensity hS'] at hXt
  exact lintegral_abs_det_fderiv_mul_comp_mul_eq_mul_lintegral_of_mem_nhds hA hAt hXd hAX hc hZ hV
    hYm hind (by fun_prop) ENNReal.ofReal_ne_top
    (Probability.multivariateGaussianPDF_le hS.posSemidef m) hξ (by fun_prop) hXt hR hres u hh

end TauCeti
