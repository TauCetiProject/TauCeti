/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Malliavin.Isonormal
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess

/-!
# Smooth cylinder functionals and Gaussian integration by parts

Let `W : H → Ω → ℝ` be an isonormal Gaussian process on a real inner product space `H`. A smooth
cylinder functional is a random variable `F = f (W h₁, …, W hₙ)`, where `f` is a smooth function
on `ℝⁿ` all of whose derivatives have polynomial growth: Mathlib's `Function.HasTemperateGrowth`,
the class `C_p^∞` of Nualart. Its Malliavin derivative is the `H`-valued random variable
`DF = ∑ᵢ ∂ᵢ f (W h₁, …, W hₙ) hᵢ`, and Gaussian integration by parts reads `E⟪DF, h⟫ = E[F W h]`.

## Main definitions

* `TauCeti.wVec W h ω`: the vector `(W (h i) ω)ᵢ` in `EuclideanSpace ℝ ι`.
* `TauCeti.cylinderGrad W h f ω`: the gradient `∑ᵢ ∂ᵢ f (wVec W h ω) • h i` of the cylinder
  functional `f (wVec W h ·)`.

## Main results

* `TauCeti.inner_cylinderGrad`: `⟪DF, g⟫ = ∑ᵢ ∂ᵢ f (W h₁, …, W hₙ) ⟪hᵢ, g⟫`.
* `TauCeti.IsIsonormal.memLp_comp_wVec`: a function of polynomial growth of `wVec W h` has
  moments of every finite order; `TauCeti.IsIsonormal.integrable_fderiv_apply_wVec` applies it
  to the directional derivatives of `f`.
* `TauCeti.IsIsonormal.integral_mul_comp_wVec`: Gaussian integration by parts in coordinates,
  `E[W h f (W k₁, …, W kₙ)] = ∑ᵢ ⟪h, kᵢ⟫ E[∂ᵢ f (W k₁, …, W kₙ)]`.
* `TauCeti.IsIsonormal.integral_inner_cylinderGrad_of_differentiable`: Gaussian integration by
  parts `E⟪DF, h⟫ = E[F W h]` for a differentiable `f` whose derivative has polynomial growth.
* `TauCeti.IsIsonormal.integral_inner_cylinderGrad`: the same identity for smooth `f` all of whose
  derivatives have polynomial growth.

## Implementation notes

The identity is the multivariate Gaussian integration by parts
`ProbabilityTheory.HasGaussianLaw.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv`
applied to the jointly Gaussian vector `(W h, W h₁, …, W hₙ)`, indexed by `Option ι`, whose
covariances are the inner products `⟪h, hᵢ⟫`. No orthonormalization is needed, since that
integration by parts allows a singular covariance.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, Definition
  1.2.1, (1.29), and Lemma 1.2.1, (1.30), p. 25.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Definition 2.3.2, p. 29.
* G. Da Prato, *Introduction to Stochastic Analysis and Malliavin Calculus*, Edizioni della
  Normale, 2014, p. 30.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The vector `(W (h i) ω)ᵢ` of the values of a family `W` of random variables at the indices
`h i`, as a point of `EuclideanSpace ℝ ι`. -/
@[expose]
def wVec (W : H → Ω → ℝ) (h : ι → H) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ W (h i) ω

/-- The coordinates of `wVec W h ω` are the values `W (h i) ω`. -/
@[simp]
theorem wVec_apply (W : H → Ω → ℝ) (h : ι → H) (ω : Ω) (i : ι) : wVec W h ω i = W (h i) ω :=
  rfl

section Gradient

variable [AddCommMonoid H] [Module ℝ H] [Fintype ι] [DecidableEq ι]

/-- The gradient `∑ᵢ ∂ᵢ f (W h₁, …, W hₙ) hᵢ` of the cylinder functional `f (W h₁, …, W hₙ)`:
its Malliavin derivative when `f` is smooth with derivatives of polynomial growth. -/
@[expose]
noncomputable def cylinderGrad (W : H → Ω → ℝ) (h : ι → H) (f : EuclideanSpace ℝ ι → ℝ)
    (ω : Ω) : H :=
  ∑ i, fderiv ℝ f (wVec W h ω) (EuclideanSpace.single i 1) • h i

/-- The defining formula of `cylinderGrad`. -/
theorem cylinderGrad_def (W : H → Ω → ℝ) (h : ι → H) (f : EuclideanSpace ℝ ι → ℝ) (ω : Ω) :
    cylinderGrad W h f ω = ∑ i, fderiv ℝ f (wVec W h ω) (EuclideanSpace.single i 1) • h i :=
  rfl

end Gradient

/-- The inner product of the gradient of a cylinder functional with `g` is
`∑ᵢ ∂ᵢ f (W h₁, …, W hₙ) ⟪hᵢ, g⟫`. -/
theorem inner_cylinderGrad [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    [DecidableEq ι] (W : H → Ω → ℝ) (h : ι → H) (f : EuclideanSpace ℝ ι → ℝ) (ω : Ω) (g : H) :
    ⟪cylinderGrad W h f ω, g⟫ =
      ∑ i, fderiv ℝ f (wVec W h ω) (EuclideanSpace.single i 1) * ⟪h i, g⟫ := by
  simp [cylinderGrad_def, sum_inner, real_inner_smul_left]

namespace IsIsonormal

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- The vector `(W h₁, …, W hₙ)` of an isonormal process is measurable. -/
theorem measurable_wVec (hW : IsIsonormal W P) (h : ι → H) : Measurable (wVec W h) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i ↦ hW.measurable (h i))

/-- **Moments of functions of polynomial growth.** If `W` is isonormal and
`‖g x‖ ≤ C (1 + ‖x‖) ^ m`, then `g (W h₁, …, W hₙ)` lies in `Lᵖ` for every finite `p`. -/
theorem memLp_comp_wVec [Fintype ι] (hW : IsIsonormal W P) (h : ι → H) {F : Type*}
    [NormedAddCommGroup F] {g : EuclideanSpace ℝ ι → F}
    (hg : AEStronglyMeasurable (fun ω ↦ g (wVec W h ω)) P) {C : ℝ} {m : ℕ}
    (hgC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ m) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ g (wVec W h ω)) p P := by
  classical
  have := hW.isProbabilityMeasure
  have hW' : wVec W h = fun ω ↦ WithLp.toLp 2 fun i ↦ W (h i) ω := rfl
  have hY : HasGaussianLaw (wVec W h) P :=
    ⟨(hW.measurable_wVec h).aemeasurable, by
      rw [hW', hW.isGaussianProcess.map_toLp_eq_multivariateGaussian h]
      infer_instance⟩
  -- The function `(1 + ‖wVec W h‖) ^ m` lies in `Lᵖ`.
  have hpow : MemLp (fun ω ↦ (1 + ‖wVec W h ω‖) ^ m) p P := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using memLp_const (1 : ℝ)
    have h1 : MemLp (fun ω ↦ 1 + ‖wVec W h ω‖) (p * m) P :=
      (memLp_const 1).add (hY.memLp (ENNReal.mul_ne_top hp (by simp))).norm
    have h2 := h1.norm_rpow_div m
    rw [ENNReal.mul_div_cancel_right (by simpa using hm) (by simp)] at h2
    refine h2.congr_norm (((continuous_const.add continuous_norm).pow m).comp_aestronglyMeasurable
      hY.aemeasurable.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have h0 : 0 ≤ 1 + ‖wVec W h ω‖ := by positivity
    simp [Real.norm_of_nonneg h0]
  exact hpow.of_le_mul hg (ae_of_all _ fun ω ↦ (hgC _).trans (by
    rw [Real.norm_of_nonneg (by positivity)]))

/-- If `W` is isonormal and `‖f' x‖ ≤ C (1 + ‖x‖) ^ m`, then every directional derivative
`f' (W h₁, …, W hₙ) v` is integrable. -/
theorem integrable_fderiv_apply_wVec [Fintype ι] (hW : IsIsonormal W P) (k : ι → H)
    {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {m : ℕ} (hfC : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m)
    (v : EuclideanSpace ℝ ι) : Integrable (fun ω ↦ fderiv ℝ f (wVec W k ω) v) P := by
  refine memLp_one_iff_integrable.1 (memLp_comp_wVec hW k (g := fun x ↦ fderiv ℝ f x v)
    ((measurable_fderiv_apply_const ℝ f v).comp (hW.measurable_wVec k)).aestronglyMeasurable
    (C := C * ‖v‖) (m := m) (fun x ↦ ?_) ENNReal.one_ne_top)
  calc ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := (fderiv ℝ f x).le_opNorm v
    _ ≤ C * (1 + ‖x‖) ^ m * ‖v‖ := by gcongr; exact hfC x
    _ = C * ‖v‖ * (1 + ‖x‖) ^ m := by ring

/-- **Gaussian integration by parts in coordinates.** If `W` is isonormal and `f` is
differentiable with `‖f' x‖ ≤ C (1 + ‖x‖) ^ m`, then
`E[W h f (W k₁, …, W kₙ)] = ∑ᵢ ⟪h, kᵢ⟫ E[∂ᵢ f (W k₁, …, W kₙ)]`. -/
theorem integral_mul_comp_wVec [Fintype ι] [DecidableEq ι] (hW : IsIsonormal W P) (k : ι → H)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) {C : ℝ} {m : ℕ}
    (hfC : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (h : H) :
    ∫ ω, W h ω * f (wVec W k ω) ∂P =
      ∑ i, ⟪h, k i⟫ * ∫ ω, fderiv ℝ f (wVec W k ω) (EuclideanSpace.single i 1) ∂P := by
  have := hW.isProbabilityMeasure
  -- The jointly Gaussian vector `(W h, W k₁, …, W kₙ)`, indexed by `Option ι`.
  set s : Option ι → H := fun j ↦ j.elim h k
  have hs0 : s none = h := rfl
  have hs1 (i : ι) : s (some i) = k i := rfl
  -- `wVec W s` unfolds to the vector of `map_toLp_eq_multivariateGaussian`.
  have hs : wVec W s = fun ω ↦ WithLp.toLp 2 fun j ↦ W (s j) ω := rfl
  have hY : HasGaussianLaw (wVec W s) P :=
    ⟨(hW.measurable_wVec s).aemeasurable, by
      rw [hs, hW.isGaussianProcess.map_toLp_eq_multivariateGaussian s]
      infer_instance⟩
  -- The projection `π` forgetting the coordinate `none`, and the test function `g = f ∘ π`.
  let π : EuclideanSpace ℝ (Option ι) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (some i)
  -- Both identities hold coordinatewise by definition of `π`.
  have hπY (ω : Ω) : π (wVec W s ω) = wVec W k ω := rfl
  have hπs (l : Option ι) (i : ι) :
      π (EuclideanSpace.single l 1) i = EuclideanSpace.single l (1 : ℝ) (some i) := rfl
  have hπ0 : π (EuclideanSpace.single none 1) = 0 := by
    ext i
    simp [hπs]
  have hπ1 (i : ι) : π (EuclideanSpace.single (some i) 1) = EuclideanSpace.single i 1 := by
    ext j
    simp [hπs, PiLp.single_apply]
  set g := f ∘ π
  have hdg (y v : EuclideanSpace ℝ (Option ι)) : fderiv ℝ g y v = fderiv ℝ f (π y) (π v) := by
    rw [((hf (π y)).hasFDerivAt.comp y π.hasFDerivAt).fderiv]
    rfl
  have hint : Integrable (fun ω ↦ W h ω * f (wVec W k ω)) P :=
    (hW.memLp_two h).integrable_mul (memLp_comp_wVec hW k (hf.continuous.comp_aestronglyMeasurable
      (hW.measurable_wVec k).aestronglyMeasurable) (hf.norm_le_mul_one_add_norm_pow_succ hfC)
      (p := 2) ENNReal.ofNat_ne_top)
  have hibp := hY.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv
    (EuclideanSpace.basisFun (Option ι) ℝ).toBasis g (hf.comp π.differentiable) none
    (by simpa [s, g, hπY, hW.integral_eq_zero] using hint) (fun l ↦ by
      rcases l with _ | i
      · simp [hdg, hπ0]
      · simpa [hdg, hπ1, hπY] using hW.integrable_fderiv_apply_wVec k hfC _)
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, hdg, hπ0, hπ1, hπY, wVec_apply,
    Fintype.sum_option, map_zero, integral_zero, mul_zero, smul_eq_mul, zero_add, g,
    Function.comp_apply, hs0, hs1, hW.integral_eq_zero, sub_zero] at hibp
  rw [hibp]
  simp_rw [hW.covariance_eq]

/-- **Gaussian integration by parts for cylinder functionals.** If `W` is isonormal and `f` is
differentiable with `‖f' x‖ ≤ C (1 + ‖x‖) ^ m`, then for `F = f (W k₁, …, W kₙ)` with gradient
`DF = ∑ᵢ ∂ᵢ f (W k₁, …, W kₙ) kᵢ` and every `h`, `E⟪DF, h⟫ = E[F W h]`. -/
theorem integral_inner_cylinderGrad_of_differentiable [Fintype ι] [DecidableEq ι]
    (hW : IsIsonormal W P) (k : ι → H) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hfC : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (h : H) :
    ∫ ω, ⟪cylinderGrad W k f ω, h⟫ ∂P = ∫ ω, f (wVec W k ω) * W h ω ∂P := by
  simp_rw [inner_cylinderGrad, mul_comm (f _), hW.integral_mul_comp_wVec k hf hfC h]
  rw [integral_finsetSum _ fun i _ ↦ (hW.integrable_fderiv_apply_wVec k hfC _).mul_const _]
  simp_rw [integral_mul_const, real_inner_comm h, mul_comm]

/-- **Gaussian integration by parts for smooth cylinder functionals.** If `W` is isonormal and `f`
is smooth with all derivatives of polynomial growth, then for `F = f (W k₁, …, W kₙ)` with gradient
`DF = ∑ᵢ ∂ᵢ f (W k₁, …, W kₙ) kᵢ` and every `h`, `E⟪DF, h⟫ = E[F W h]`. -/
theorem integral_inner_cylinderGrad [Fintype ι] [DecidableEq ι] (hW : IsIsonormal W P)
    (k : ι → H) {f : EuclideanSpace ℝ ι → ℝ} (hf : f.HasTemperateGrowth) (h : H) :
    ∫ ω, ⟪cylinderGrad W k f ω, h⟫ ∂P = ∫ ω, f (wVec W k ω) * W h ω ∂P := by
  obtain ⟨m, C, hC⟩ := hf.2 1
  exact hW.integral_inner_cylinderGrad_of_differentiable k (hf.1.differentiable (by simp))
    (fun x ↦ by simpa [norm_iteratedFDeriv_one] using hC x) h

end IsIsonormal

end TauCeti
