/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Probability.RandomPolynomial.KacRiceKernel
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.CoordinateResidual
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel

/-!
# The Edelman–Kostlan formula for systems

Let the rows `A 0, …, A (m - 1)` be independent centred Gaussian vectors, `A i` with covariance
`S i`, and let `φ i k` be differentiable real functions on an open subset of `ℝᵐ`. This file
computes the mean number of common zeros of the `m` random functions `Xᵢ(t) = ∑ k, A i k * φ i k t`
in a Borel set `B` on which every `Xᵢ(t)` has positive variance: it is the integral over `B` of the
Kac–Rice kernel `TauCeti.kacRiceKernel S φ t 0`, the density of `X t` at `0` times the conditional
mean of `|det DX(t)|` given `X t = 0`. For identically distributed rows, `S i = S` and `φ i = φ`,
this is the formula of Edelman and Kostlan: the common zeros have intensity

`Matrix.commonZeroIntensity S φ t = π^(-(m+1)/2) Γ((m+1)/2) (det G(t))^(1/2)`,

where `G = Matrix.fubiniStudyPullback S φ` is the pull-back of the Fubini–Study metric of the form
`q(x, y) = x ⬝ᵥ S *ᵥ y` along `t ↦ (φ k t)ₖ`. Common zeros are counted without multiplicity.

Rows with different covariances and functions occur for systems of random polynomials of different
degrees, such as those in the theorem of Shub and Smale.

## Main results

* `TauCeti.lintegral_encard_commonZeros_eq_setLIntegral_kacRiceKernel`: the formula for independent
  rows that need not be identically distributed.
* `TauCeti.lintegral_encard_commonZeros_eq`: the Edelman–Kostlan formula for systems.

## Implementation notes

The proof does not condition on the value of the system. Where the value of each row `i` has nonzero
covariance with some coefficient `A i (κ i)`, the functions of the row can be rescaled so that this
covariance is constant. Then `X t = ξ + G t`, where the level `ξ = (A i (κ i))ᵢ` does not depend on
`t` and `G` is a function of the residuals `Matrix.gaussianCoordResidual` of the rows, which are
independent of `ξ`. The Kac–Rice formula at an independent random level
(`TauCeti.lintegral_encard_levelSet_eq_of_indepFun`) gives the intensity `E[|det DG(t)| p(-G t)]`,
with `p` the density of `ξ`. For every `u`, the number `E[|det DG(t)| p(u - G t)]` is the value at
`u` of a continuous density of the law of `X t` weighted by `|det DX(t)|`, and so is the kernel
`TauCeti.kacRiceKernel S φ t u`. Hence the two agree at `u = 0`. This needs no regularity beyond
differentiability, and the covariances may be singular.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 7.1. The proof there is by integral geometry.
* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of Shub
  and Smale and some extensions*, Found. Comput. Math. 5 (2005), 125–144, for the Kac–Rice approach
  to systems.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {m : ℕ} {ι : Fin m → Type*} [∀ i, Fintype (ι i)]

/-- The value at `t` of the map `ℝᵐ → ℝᵐ` with components `∑ k, y i k * φ i k t`. -/
private abbrev system (φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ) (t : EuclideanSpace ℝ (Fin m))
    (y : ∀ i, EuclideanSpace ℝ (ι i)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ ∑ k, y i k * φ i k t

/-- The family of the residuals of the coefficient vectors `y i` on their coordinates `κ i`. -/
private abbrev residual (S : ∀ i, Matrix (ι i) (ι i) ℝ) (κ : ∀ i, ι i)
    (y : ∀ i, EuclideanSpace ℝ (ι i)) (i : Fin m) : EuclideanSpace ℝ (ι i) :=
  gaussianCoordResidual (S i) (κ i) (y i)

private theorem measurable_uncurry_system {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ∀ i k, Measurable (φ i k)) : Measurable (uncurry (system φ)) := by
  refine (WithLp.measurable_toLp 2 _).comp (.of_eval fun i ↦ Finset.measurable_sum _ fun k _ ↦ ?_)
  exact (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin m) × (∀ i, EuclideanSpace ℝ (ι i)) ↦
    p.2 i k).mul ((hφ i k).comp measurable_fst)

/-- The number of common zeros in a Borel set is almost everywhere measurable. -/
private theorem aemeasurable_encard_commonZeros {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {A : ∀ i, Ω → EuclideanSpace ℝ (ι i)} (hA : ∀ i, AEMeasurable (A i) P)
    {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ∀ i k, Measurable (φ i k))
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC : MeasurableSet C) :
    AEMeasurable
      (fun ω ↦ ({t ∈ C | ∀ i, ∑ k, A i ω k * φ i k t = 0}.encard : ℝ≥0∞)) P := by
  refine AEMeasurable.comp_aemeasurable (f := fun ω i ↦ A i ω)
    (g := fun y ↦ ({t ∈ C | ∀ i, ∑ k, y i k * φ i k t = 0}.encard : ℝ≥0∞)) ?_ (.of_eval hA)
  have h : MeasurableSet {q : EuclideanSpace ℝ (Fin m) × (∀ i, EuclideanSpace ℝ (ι i)) |
      ∀ i, ∑ k, q.2 i k * φ i k q.1 = 0} := by
    rw [ofPred_forall]
    exact .iInter fun i ↦ measurableSet_eq_fun
      (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp
        (measurable_uncurry_system hφ)) measurable_const
  exact ((measurable_fst hC).inter h).aemeasurable_encard_section

variable {S : ∀ i, Matrix (ι i) (ι i) ℝ} {κ : ∀ i, ι i}
  {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} {t : EuclideanSpace ℝ (Fin m)}

/-- If the covariance of the value of row `i` with its coefficient `κ i` is the variance of that
coefficient, the system is the vector of these coefficients plus the system of the residuals. -/
private theorem system_eq_add_residual (hS : ∀ i, (S i).IsSymm) (hκ : ∀ i, S i (κ i) (κ i) ≠ 0)
    (hφκ : ∀ i, (S i *ᵥ (φ i · t)) (κ i) = S i (κ i) (κ i)) (y : ∀ i, EuclideanSpace ℝ (ι i)) :
    system φ t y = (WithLp.toLp 2 fun i ↦ y i (κ i)) + system φ t (residual S κ y) := by
  ext i
  simp only [PiLp.add_apply]
  rw [(hS i).sum_gaussianCoordResidual_mul, hφκ, inv_mul_cancel₀ (hκ i), mul_one, add_sub_cancel]

/-- If the derivatives of row `i` are uncorrelated with its coefficient `κ i`, the Jacobian
determinant of the system is that of the system of the residuals. -/
private theorem det_fderiv_system_residual (hS : ∀ i, (S i).IsSymm)
    (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t)
    (hφκ : ∀ i j, (S i *ᵥ fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1)) (κ i) = 0)
    (y : ∀ i, EuclideanSpace ℝ (ι i)) :
    (fderiv ℝ (fun s ↦ system φ s (residual S κ y)) t).det =
      (fderiv ℝ (fun s ↦ system φ s y) t).det := by
  rw [det_fderiv_toLp_sum_mul hφ, det_fderiv_toLp_sum_mul hφ]
  congr 1
  ext i j
  rw [of_apply, of_apply, (hS i).sum_gaussianCoordResidual_mul, hφκ, mul_zero, mul_zero, sub_zero]

variable [∀ i, DecidableEq (ι i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {A : ∀ i, Ω → EuclideanSpace ℝ (ι i)}

/-- The chosen coefficients `A i (κ i)` form a Gaussian vector with a density. -/
private theorem hasLaw_level (hS : ∀ i, (S i).PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    (hκ : ∀ i, S i (κ i) (κ i) ≠ 0) :
    HasLaw (fun ω ↦ (WithLp.toLp 2 fun i ↦ A i ω (κ i) : EuclideanSpace ℝ (Fin m)))
      (volume.withDensity (multivariateGaussianPDF 0 (diagonal fun i ↦ S i (κ i) (κ i)))) P := by
  rw [← multivariateGaussian_eq_withDensity
    (PosDef.diagonal fun i ↦ (hS i).diag_nonneg.lt_of_ne' (hκ i))]
  have h := hind.hasLaw_inner_multivariateGaussian hA hS fun i ↦ EuclideanSpace.single (κ i) 1
  have h0 : (WithLp.toLp 2 fun i ↦ ⟪EuclideanSpace.single (κ i) (1 : ℝ), 0⟫ :
      EuclideanSpace ℝ (Fin m)) = 0 := by
    ext
    simp
  rw [h0] at h
  simpa [EuclideanSpace.inner_single_left] using h

omit [∀ i, DecidableEq (ι i)] in
private theorem aemeasurable_residual (hA : ∀ i, AEMeasurable (A i) P) :
    AEMeasurable (fun ω ↦ residual S κ (A · ω)) P :=
  .of_eval fun i ↦ (gaussianCoordResidual (S i) (κ i)).measurable.comp_aemeasurable (hA i)

/-- The residuals of all rows are independent of the chosen coefficients. -/
private theorem indepFun_residual_level
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P) :
    IndepFun (fun ω ↦ residual S κ (A · ω))
      (fun ω ↦ (WithLp.toLp 2 fun i ↦ A i ω (κ i) : EuclideanSpace ℝ (Fin m))) P := by
  -- the residual of row `i` is placed in a space that does not depend on `i`
  let L (i : Fin m) (x : EuclideanSpace ℝ (ι i)) : ∀ i, EuclideanSpace ℝ (ι i) :=
    Pi.single i (gaussianCoordResidual (S i) (κ i) x)
  have hs (i : Fin m) : Measurable fun x : EuclideanSpace ℝ (ι i) ↦
      (Pi.single i x : ∀ i, EuclideanSpace ℝ (ι i)) := measurable_update _
  have hL (i : Fin m) : Measurable (L i) :=
    (hs i).comp (gaussianCoordResidual (S i) (κ i)).measurable
  have h := iIndepFun.indepFun_pi_of_indepFun (P := P) (X := fun i ω ↦ L i (A i ω))
    (Y := fun i ω ↦ A i ω (κ i)) (fun i ↦ (hL i).comp_aemeasurable (hA i).aemeasurable)
    (fun i ↦ (by fun_prop : Measurable fun x : EuclideanSpace ℝ (ι i) ↦ x (κ i)).comp_aemeasurable
      (hA i).aemeasurable)
    (hind.comp (fun i x ↦ (L i x, x (κ i))) fun i ↦ (hL i).prodMk (by fun_prop))
    fun i ↦ ((hA i).indepFun_gaussianCoordResidual (κ i)).comp (hs i) measurable_id
  have h' := h.comp (φ := fun (z : Fin m → ∀ i, EuclideanSpace ℝ (ι i)) i ↦ z i i)
    (ψ := WithLp.toLp 2) (by fun_prop) (by fun_prop)
  simpa [Function.comp_def, L] using h'

/-- The Jacobian determinant of the Gaussian system has a finite mean. -/
private theorem lintegral_abs_det_fderiv_system_ne_top
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t) :
    ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ system φ s (A · ω)) t).det| ∂P ≠ ∞ := by
  let f (i : Fin m) (x : EuclideanSpace ℝ (ι i)) : ℝ :=
    ∑ j, |∑ k, x k * fderiv ℝ (φ i k) t (EuclideanSpace.single j 1)|
  have hint (i : Fin m) : Integrable (fun ω ↦ f i (A i ω)) P :=
    integrable_finsetSum _ fun j _ ↦ (integrable_finsetSum _ fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp
        (hA i).hasGaussianLaw.integrable).mul_const _).abs
  have hprod := (hind.comp f fun i ↦ by fun_prop).integrable_fun_prod hint
  refine (lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
    hprod.lintegral_lt_top).ne
  rw [det_fderiv_toLp_sum_mul hφ]
  -- the `ℓ¹` form of Hadamard's inequality
  exact abs_det_le_prod_sum_abs _

/-- Let `ξ` have the bounded continuous density `p` and let `y` be independent of `ξ`. The function
`u ↦ E[w(y) p(u - g y)]` is continuous, and it is the density at `u` of the law of `ξ + g y`
weighted by `w(y)`. So it equals any other continuous density `K` of this weighted law. -/
private theorem lintegral_mul_sub_eq_of_continuous {𝓧 E : Type*} [MeasurableSpace 𝓧]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure 𝓧} [SFinite ν] {w : 𝓧 → ℝ≥0∞} (hw : Measurable w)
    (hwi : ∫⁻ y, w y ∂ν ≠ ∞) {g : 𝓧 → E} (hg : Measurable g) {p K : E → ℝ≥0∞} (hp : Continuous p)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hpC : ∀ x, p x ≤ C) (hK : Continuous K)
    (h : ∀ s, MeasurableSet s →
      ∫⁻ z, s.indicator 1 (z.2 + g z.1) * w z.1 ∂ν.prod (volume.withDensity p) = ∫⁻ u in s, K u)
    (u : E) : ∫⁻ y, w y * p (u - g y) ∂ν = K u := by
  have hm : Measurable (uncurry fun (u : E) y ↦ w y * p (u - g y)) :=
    (hw.comp measurable_snd).mul
      (hp.measurable.comp (measurable_fst.sub (hg.comp measurable_snd)))
  have hcont : Continuous fun u ↦ ∫⁻ y, w y * p (u - g y) ∂ν := by
    refine continuous_iff_continuousAt.2 fun u ↦
      tendsto_lintegral_filter_of_dominated_convergence (fun y ↦ w y * C)
        (.of_forall fun u ↦ hm.comp measurable_prodMk_left)
        (.of_forall fun u ↦ .of_forall fun y ↦ mul_le_mul_right (hpC _) _)
        (by rw [lintegral_mul_const _ hw]; exact ENNReal.mul_ne_top hwi hC)
        ((ae_lt_top hw hwi).mono fun y hy ↦ ((ENNReal.continuous_const_mul hy.ne).comp
          (hp.comp (continuous_id.sub continuous_const))).continuousAt)
  refine congrFun (Continuous.ae_eq_iff_eq volume hcont hK |>.1 <|
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hcont.measurable hK.measurable
      fun s hs _ ↦ ?_) u
  have : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← h s hs, lintegral_prod _ (by fun_prop), lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  -- translate the level by `g y`
  rw [lintegral_withDensity_eq_lintegral_mul _ hp.measurable (by fun_prop),
    ← lintegral_indicator hs, ← lintegral_add_right_eq_self _ (g y)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x + g y ∈ s <;> simp [hx, mul_comm]

/-- For a positive semidefinite `S`, the form `v ⬝ᵥ S *ᵥ v` is positive if `S *ᵥ v ≠ 0`. -/
private theorem dotProduct_mulVec_pos_of_apply_ne_zero {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {v : ι → ℝ} {k : ι} (h : (S *ᵥ v) k ≠ 0) : 0 < v ⬝ᵥ S *ᵥ v := by
  refine (by simpa using hS.dotProduct_mulVec_nonneg v : 0 ≤ v ⬝ᵥ S *ᵥ v).lt_of_ne' fun h0 ↦ h ?_
  rw [hS.dotProduct_mulVec_zero_iff.1 (by simpa using h0), Pi.zero_apply]

/-- The Kac–Rice integrand at the independent level formed by the chosen coefficients is the
Kac–Rice kernel at the level `0`. -/
private theorem lintegral_abs_det_fderiv_mul_eq_kacRiceKernel (hS : ∀ i, (S i).PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t) (hκ : ∀ i, S i (κ i) (κ i) ≠ 0)
    (hφκ : ∀ i, (S i *ᵥ (φ i · t)) (κ i) = S i (κ i) (κ i))
    (hφκ' : ∀ i j, (S i *ᵥ fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1)) (κ i) = 0) :
    ∫⁻ ω, ENNReal.ofReal |(fderiv ℝ (fun s ↦ system φ s (residual S κ (A · ω))) t).det| *
        multivariateGaussianPDF 0 (diagonal fun i ↦ S i (κ i) (κ i))
          (-system φ t (residual S κ (A · ω))) ∂P = kacRiceKernel S φ t 0 := by
  have := hind.isProbabilityMeasure
  have hsymm (i : Fin m) : (S i).IsSymm := (hS i).isHermitian.isSymm
  have hκpos (i : Fin m) : 0 < S i (κ i) (κ i) := (hS i).diag_nonneg.lt_of_ne' (hκ i)
  have hq (i : Fin m) : 0 < (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t) :=
    dotProduct_mulVec_pos_of_apply_ne_zero (hS i) (hφκ i ▸ hκ i)
  let R (ω : Ω) := residual S κ (A · ω)
  have hR : AEMeasurable R P := aemeasurable_residual fun i ↦ (hA i).aemeasurable
  let w (y : ∀ i, EuclideanSpace ℝ (ι i)) : ℝ≥0∞ :=
    ENNReal.ofReal |(fderiv ℝ (fun s ↦ system φ s y) t).det|
  have hw : Measurable w := by
    simp only [w, det_fderiv_toLp_sum_mul hφ]
    refine (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)).abs.measurable.ennreal_ofReal
    simp only [of_apply]
    fun_prop
  have hg : Measurable (system φ t) := by fun_prop
  have hp : Continuous (multivariateGaussianPDF 0 (diagonal fun i ↦ S i (κ i) (κ i))) := by
    rw [multivariateGaussianPDF_def]
    exact ENNReal.continuous_ofReal.comp (continuous_multivariateGaussianPDFReal _ _)
  -- the density of the level is bounded by its value at `0`
  have hpC (x : EuclideanSpace ℝ (Fin m)) :
      multivariateGaussianPDF 0 (diagonal fun i ↦ S i (κ i) (κ i)) x ≤
        multivariateGaussianPDF 0 (diagonal fun i ↦ S i (κ i) (κ i)) 0 := by
    have hD := PosDef.diagonal hκpos
    have h := hD.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp
    have := hD.det_pos
    simp only [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def, sub_zero]
    gcongr
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
  have hwR (ω : Ω) : w (R ω) = w (A · ω) := by
    simp only [w, R, det_fderiv_system_residual hsymm hφ hφκ']
  have hwi : ∫⁻ y, w y ∂P.map R ≠ ∞ := by
    rw [lintegral_map' hw.aemeasurable hR]
    simp only [hwR]
    exact lintegral_abs_det_fderiv_system_ne_top hA hind hφ
  have key := lintegral_mul_sub_eq_of_continuous hw hwi hg hp
    (multivariateGaussianPDF_ne_top _ _ _) hpC (continuous_kacRiceKernel S φ t) (fun s hs ↦ ?_) 0
  · rw [← key, lintegral_map' (by fun_prop) hR]
    simp only [zero_sub, w, R]
  · have hs1 : Measurable (s.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ≥0∞)) :=
      measurable_one.indicator hs
    have hlaw := (indepFun_residual_level (κ := κ) hA hind).hasLaw_prod ⟨hR, rfl⟩
      (hasLaw_level hS hA hind hκ)
    rw [← hlaw.lintegral_comp (by fun_prop), ← lintegral_indicator hs]
    trans ∫⁻ u, s.indicator 1 u * kacRiceKernel S φ t u
    · rw [← lintegral_mul_abs_det_fderiv_eq_lintegral_mul_kacRiceKernel hS hA hind hφ hq hs1]
      refine lintegral_congr fun ω ↦ ?_
      rw [← system_eq_add_residual hsymm hκ hφκ]
      exact congrArg _ (hwR ω)
    · exact lintegral_congr fun u ↦ by by_cases hu : u ∈ s <;> simp [hu]

/-- The formula when, on `B`, the value of row `i` has constant covariance `Var (A i (κ i))` with
the coefficient `A i (κ i)`. The system is then the vector of the coefficients `A i (κ i)` plus the
system of the residuals, which is independent of it. -/
private theorem lintegral_encard_commonZeros_eq_of_mulVec_eq (hS : ∀ i, (S i).PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    (hφm : ∀ i k, Measurable (φ i k)) {B : Set (EuclideanSpace ℝ (Fin m))} (hB : MeasurableSet B)
    (hφ : ∀ t ∈ B, ∀ i k, DifferentiableAt ℝ (φ i k) t) (hκ : ∀ i, S i (κ i) (κ i) ≠ 0)
    (hφκ : ∀ t ∈ B, ∀ i, (S i *ᵥ (φ i · t)) (κ i) = S i (κ i) (κ i))
    (hφκ' : ∀ t ∈ B, ∀ i j,
      (S i *ᵥ fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1)) (κ i) = 0) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ k, A i ω k * φ i k t = 0}.encard ∂P =
      ∫⁻ t in B, kacRiceKernel S φ t 0 := by
  have := hind.isProbabilityMeasure
  have hdiff (y : ∀ i, EuclideanSpace ℝ (ι i)) {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ B) :
      DifferentiableAt ℝ (fun s ↦ system φ s y) t :=
    differentiableAt_euclidean.2 fun i ↦
      DifferentiableAt.fun_sum fun k _ ↦ (hφ t ht i k).const_mul _
  have hset (ω : Ω) : {t ∈ B | ∀ i, ∑ k, A i ω k * φ i k t = 0} =
      {t ∈ B | -system φ t (residual S κ (A · ω)) = WithLp.toLp 2 fun i ↦ A i ω (κ i)} := by
    ext t
    refine and_congr_right fun ht ↦ ?_
    rw [neg_eq_iff_add_eq_zero, add_comm,
      ← system_eq_add_residual (fun i ↦ (hS i).isHermitian.isSymm) hκ (hφκ t ht)]
    simp [WithLp.ext_iff, funext_iff]
  simp_rw [hset]
  rw [lintegral_encard_levelSet_eq_of_indepFun (F := fun t y ↦ -system φ t y)
    (aemeasurable_residual fun i ↦ (hA i).aemeasurable) (measurable_multivariateGaussianPDF _ _)
    (hasLaw_level hS hA hind hκ) (indepFun_residual_level hA hind)
    (measurable_uncurry_system hφm).neg hB (.of_forall fun y t ht ↦ (hdiff y ht).neg)]
  refine setLIntegral_congr_fun hB fun t ht ↦ ?_
  rw [← lintegral_abs_det_fderiv_mul_eq_kacRiceKernel hS hA hind (hφ t ht) hκ (hφκ t ht)
    (hφκ' t ht)]
  refine lintegral_congr fun ω ↦ ?_
  have hneg (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
      |(-L).det| = |L.det| := by
    rw [ContinuousLinearMap.det, ← neg_one_smul ℝ L, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      ContinuousLinearMap.det]
  rw [fderiv_fun_neg, hneg]

/-- If a coordinate of `S *ᵥ (φ k s)ₖ` is constant for `s` near `t`, the same coordinate of
`S *ᵥ (∂ᵥ φ k (t))ₖ` is `0`. -/
private theorem mulVec_fderiv_apply_eq_zero {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {S : Matrix ι ι ℝ} {φ : ι → E → ℝ} {t : E} {l : ι} {a : ℝ}
    (hφ : ∀ k, DifferentiableAt ℝ (φ k) t) (h : ∀ᶠ s in 𝓝 t, (S *ᵥ (φ · s)) l = a) (v : E) :
    (S *ᵥ fun k ↦ fderiv ℝ (φ k) t v) l = 0 := by
  have h₁ : HasFDerivAt (fun s ↦ (S *ᵥ (φ · s)) l) (∑ k, S l k • fderiv ℝ (φ k) t) t := by
    simp only [Matrix.mulVec_apply_eq_sum]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hφ k).hasFDerivAt.const_mul _
  have h₂ := (hasFDerivAt_const (𝕜 := ℝ) a t).congr_of_eventuallyEq h
  simpa [Matrix.mulVec_apply_eq_sum] using DFunLike.congr_fun (h₁.unique h₂) v

/-- The formula when, on `B`, the value of every row `i` has nonzero covariance with a fixed
coefficient `A i (κ i)`. Dividing the functions of row `i` by this covariance changes neither the
zeros nor the kernel at the level `0`, and makes the covariance constant. -/
private theorem lintegral_encard_commonZeros_eq_of_mulVec_ne_zero (hS : ∀ i, (S i).PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    (hφm : ∀ i k, Measurable (φ i k)) {B : Set (EuclideanSpace ℝ (Fin m))} (hB : MeasurableSet B)
    (hφ : ∀ t ∈ B, ∀ i k, DifferentiableAt ℝ (φ i k) t)
    (hκ : ∀ t ∈ B, ∀ i, (S i *ᵥ (φ i · t)) (κ i) ≠ 0) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ k, A i ω k * φ i k t = 0}.encard ∂P =
      ∫⁻ t in B, kacRiceKernel S φ t 0 := by
  obtain rfl | ⟨t₀, ht₀⟩ := B.eq_empty_or_nonempty
  · simp
  have hκκ (i : Fin m) : S i (κ i) (κ i) ≠ 0 := fun h0 ↦ hκ t₀ ht₀ i <| by
    have h := (hS i).normSq_star_dotProduct_mulVec_le (Pi.single (κ i) 1) (φ i · t₀)
    exact mul_self_eq_zero.1 (le_antisymm (by simpa [h0] using h) (mul_self_nonneg _))
  let c (i : Fin m) (t : EuclideanSpace ℝ (Fin m)) : ℝ := (S i *ᵥ (φ i · t)) (κ i)
  have hcd {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ B) (i : Fin m) :
      DifferentiableAt ℝ (c i) t := by
    simp only [c, Matrix.mulVec_apply_eq_sum]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hφ t ht i k).const_mul _
  have hcm (i : Fin m) : Measurable (c i) := by
    simp only [c, Matrix.mulVec_apply_eq_sum]
    exact Finset.measurable_sum _ fun k _ ↦ (hφm i k).const_mul _
  let g (i : Fin m) (t : EuclideanSpace ℝ (Fin m)) : ℝ := S i (κ i) (κ i) * (c i t)⁻¹
  have hg0 {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ B) (i : Fin m) : g i t ≠ 0 :=
    mul_ne_zero (hκκ i) (inv_ne_zero (hκ t ht i))
  have hgd {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ B) (i : Fin m) :
      DifferentiableAt ℝ (g i) t :=
    ((hcd ht i).fun_inv (hκ t ht i)).const_mul _
  -- the covariance of the rescaled value of row `i` with the coefficient is constant
  have hval {t : EuclideanSpace ℝ (Fin m)} {i : Fin m} (ht : c i t ≠ 0) :
      (S i *ᵥ fun k ↦ g i t * φ i k t) (κ i) = S i (κ i) (κ i) := by
    have h : (fun k ↦ g i t * φ i k t) = g i t • (φ i · t) := by ext; simp
    rw [h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel_right₀ ht _
  have hder {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ B) (i j : Fin m) :
      (S i *ᵥ fun k ↦ fderiv ℝ (fun s ↦ g i s * φ i k s) t (EuclideanSpace.single j 1)) (κ i) =
        0 :=
    mulVec_fderiv_apply_eq_zero (fun k ↦ (hgd ht i).fun_mul (hφ t ht i k))
      (((hcd ht i).continuousAt.eventually_ne (hκ t ht i)).mono fun s hs ↦ hval hs) _
  have hψ := lintegral_encard_commonZeros_eq_of_mulVec_eq hS hA hind
    (φ := fun i k s ↦ g i s * φ i k s) (fun i k ↦ ((hcm i).inv.const_mul _).mul (hφm i k)) hB
    (fun t ht i k ↦ (hgd ht i).fun_mul (hφ t ht i k)) hκκ (fun t ht i ↦ hval (hκ t ht i))
    fun t ht i j ↦ hder ht i j
  have hzero (ω : Ω) : {t ∈ B | ∀ i, ∑ k, A i ω k * (g i t * φ i k t) = 0} =
      {t ∈ B | ∀ i, ∑ k, A i ω k * φ i k t = 0} := by
    ext t
    refine and_congr_right fun ht ↦ forall_congr' fun i ↦ ?_
    simp_rw [mul_left_comm (A i ω _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (hg0 ht i)
  simp_rw [hzero] at hψ
  rw [hψ]
  exact setLIntegral_congr_fun hB fun t ht ↦
    kacRiceKernel_mul_zero (fun i ↦ (hS i).isHermitian) (hgd ht) (hφ t ht) (hg0 ht)

/-- **The Kac–Rice formula for the common zeros of independent Gaussian combinations.** Let the
coefficient vectors `A i`, `i < m`, be independent and centred Gaussian with covariances `S i`,
which may be singular, and let the functions `φ i k` be differentiable on the open set `U ⊆ ℝᵐ`. The
covariances, the functions and the numbers of coefficients may differ from row to row. If the
variance of every value `∑ k, A i k * φ i k t` is positive at each point `t` of the Borel set `B ⊆
U`, then the mean number of common zeros in `B` of the `m` functions `t ↦ ∑ k, A i k * φ i k t` is
the integral over `B` of the Kac–Rice kernel at the level `0`. Both sides may be infinite. -/
theorem lintegral_encard_commonZeros_eq_setLIntegral_kacRiceKernel (hS : ∀ i, (S i).PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    {U B : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hφ : ∀ i k, DifferentiableOn ℝ (φ i k) U) (hB : MeasurableSet B) (hBU : B ⊆ U)
    (hq : ∀ t ∈ B, ∀ i, 0 < (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ k, A i ω k * φ i k t = 0}.encard ∂P =
      ∫⁻ t in B, kacRiceKernel S φ t 0 := by
  have := hind.isProbabilityMeasure
  -- extending the functions by zero outside `U` makes them Borel, and changes nothing near `B`
  let ψ (i : Fin m) (k : ι i) : EuclideanSpace ℝ (Fin m) → ℝ := U.indicator (φ i k)
  have hψ {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ B) (i : Fin m) (k : ι i) :
      ψ i k =ᶠ[𝓝 t] φ i k := (eqOn_indicator (s := U)).eventuallyEq_of_mem (hU.mem_nhds (hBU ht))
  have hψm (i : Fin m) (k : ι i) : Measurable (ψ i k) := by
    classical
    simp only [ψ, ← piecewise_eq_indicator]
    exact (hφ i k).continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hψd (t : EuclideanSpace ℝ (Fin m)) (ht : t ∈ B) (i : Fin m) (k : ι i) :
      DifferentiableAt ℝ (ψ i k) t :=
    (hψ ht i k).differentiableAt_iff.2 ((hφ i k).differentiableAt (hU.mem_nhds (hBU ht)))
  have hset (ω : Ω) : {t ∈ B | ∀ i, ∑ k, A i ω k * φ i k t = 0} =
      {t ∈ B | ∀ i, ∑ k, A i ω k * ψ i k t = 0} := by
    ext t
    exact and_congr_right fun ht ↦ by simp [ψ, hBU ht]
  simp_rw [hset]
  rw [setLIntegral_congr_fun hB fun t ht ↦
    congrFun (kacRiceKernel_congr S fun i k ↦ (hψ ht i k).symm) 0]
  -- cut `B` according to coefficients whose covariances with the values do not vanish
  refine lintegral_encard_sep_eq_setLIntegral_of_subset_iUnion
    (W := fun κ : ∀ i, ι i ↦ {t | ∀ i, (S i *ᵥ (ψ i · t)) (κ i) ≠ 0}) hB (fun κ ↦ ?_)
    (fun t ht ↦ ?_) (fun C _ hC ↦ ?_) fun κ C hCB hC ↦
      lintegral_encard_commonZeros_eq_of_mulVec_ne_zero hS hA hind hψm hC
        (fun t ht ↦ hψd t (hCB ht).1) fun t ht ↦ (hCB ht).2
  · rw [ofPred_forall]
    refine .iInter fun i ↦ (measurableSet_singleton (0 : ℝ)).compl.preimage ?_
    simp only [Matrix.mulVec_apply_eq_sum]
    exact Finset.measurable_sum _ fun k _ ↦ (hψm i k).const_mul _
  · have h (i : Fin m) : ∃ k, (S i *ᵥ (ψ i · t)) k ≠ 0 := by
      by_contra! h0
      refine (hq t ht i).ne' (Finset.sum_eq_zero fun k _ ↦ ?_)
      have := h0 k
      simp only [ψ, indicator_of_mem (hBU ht)] at this
      simp [this]
    choose κ hκ using h
    exact mem_iUnion.2 ⟨κ, hκ⟩
  · exact aemeasurable_encard_commonZeros (fun i ↦ (hA i).aemeasurable) hψm hC

/-- **The Edelman–Kostlan formula for systems.** Let the coefficient vectors `A i`, `i < m`, be
independent, each centred Gaussian with covariance `S`, which may be singular, and let the functions
`φ k` be differentiable on the open set `U ⊆ ℝᵐ`. If `q(v(t), v(t)) > 0` at every point `t` of the
Borel set `B ⊆ U`, where `v(t) = (φ k t)ₖ` and `q(x, y) = x ⬝ᵥ S *ᵥ y`, then the mean number of
common zeros in `B` of the `m` functions `t ↦ ∑ k, A i k * φ k t` is

`∫_B π^(-(m+1)/2) Γ((m+1)/2) (det G(t))^(1/2) dt`,

where `G = Matrix.fubiniStudyPullback S φ` is the pull-back of the Fubini–Study metric along `v`.
Both sides may be infinite.

The metric `G` need not be positive definite: where it is degenerate the intensity is `0`. The
hypothesis on `q` cannot be dropped: for `m > 0`, a point of `B` where all `φ k` vanish is a common
zero for every value of the coefficients, but it does not contribute to the integral. -/
theorem lintegral_encard_commonZeros_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {A : Fin m → Ω → EuclideanSpace ℝ ι}
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 S) P) (hind : iIndepFun A P)
    {φ : ι → EuclideanSpace ℝ (Fin m) → ℝ} {U B : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hφ : ∀ k, DifferentiableOn ℝ (φ k) U) (hB : MeasurableSet B) (hBU : B ⊆ U)
    (hq : ∀ t ∈ B, 0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t)) :
    ∫⁻ ω, {t ∈ B | ∀ i, ∑ k, A i ω k * φ k t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (S.commonZeroIntensity φ t) := by
  simp_rw [← hS.kacRiceKernel_zero]
  exact lintegral_encard_commonZeros_eq_setLIntegral_kacRiceKernel (fun _ ↦ hS) hA hind hU
    (fun _ ↦ hφ) hB hBU fun t ht _ ↦ hq t ht

end TauCeti
