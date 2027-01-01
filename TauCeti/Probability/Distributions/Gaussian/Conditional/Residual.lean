/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.CrossCovariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.Conditional

/-!
# Gaussian conditioning through an uncorrelated residual

Let `X` be a random vector in `EuclideanSpace ℝ ι` and `Y` a finite family of random vectors in
`EuclideanSpace ℝ κ`, jointly Gaussian, and let `g` be an affine map. If the residual `X - g Y`
is uncorrelated with every member of the family `Y`, it is independent of `Y`. If moreover the
residual has mean zero and covariance `S`, its law is `N(0, S)`, and the conditional law of `X`
given `Y = t` is `N(g t, S)`.

Here `g` need not be given by the regression formula. This is the form in which Gaussian
conditioning is used when an estimator has been shown, by second-order arguments only, to leave
an error that is centred and uncorrelated with the observations: the recursive estimators of the
Kalman filter are of this kind.

## Main results

* `ProbabilityTheory.HasGaussianLaw.hasGaussianLaw_sub_affineMap`: the residual and `Y` are
  jointly Gaussian. This holds for `X` in any normed space and `Y` in any finite-dimensional one.
* `ProbabilityTheory.HasGaussianLaw.indepFun_sub_affineMap`: a residual uncorrelated with every
  member of `Y` is independent of `Y`.
* `ProbabilityTheory.HasGaussianLaw.condDistrib_ae_eq_multivariateGaussian`: the conditional law
  of `X` given `Y = t` is `N(g t, S)`.
-/

public section

open MeasureTheory TauCeti
open scoped RealInnerProductSpace

namespace ProbabilityTheory.HasGaussianLaw

section General

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {X : Ω → E} {Y : Ω → F}

/-- If `X` and `Y` are jointly Gaussian, so are the residual `X - g Y` and `Y`, for every affine
map `g`. -/
theorem hasGaussianLaw_sub_affineMap (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (g : F →ᵃ[ℝ] E) :
    HasGaussianLaw (fun ω ↦ (X ω - g (Y ω), Y ω)) P :=
  -- The pair is the image of `(X, Y)` under the continuous affine map `(x, y) ↦ (x - g y, y)`.
  hXY.map_continuousAffineMap
    ⟨((AffineMap.fst : E × F →ᵃ[ℝ] E) - g.comp AffineMap.snd).prod AffineMap.snd,
      (continuous_fst.sub (g.continuous_of_finiteDimensional.comp continuous_snd)).prodMk
        continuous_snd⟩

end General

/-- Subtracting a constant and a finite weighted sum of the observations from a jointly
Gaussian target preserves joint Gaussianity with the observations. -/
theorem hasGaussianLaw_sub_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {ψ : Ω → ℝ} {Y : ι → Ω → ℝ} (hG : HasGaussianLaw (fun ω ↦ (ψ ω, fun i ↦ Y i ω)) P)
    (c : ℝ) (w : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ (ψ ω - c - ∑ i, w i * Y i ω, fun i ↦ Y i ω)) P := by
  let g : (ι → ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ c + (∑ i, w i • LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  have hg (y : ι → ℝ) : g y = c + ∑ i, w i * y i := by simp [g]
  simpa only [hg, sub_add_eq_sub_sub] using hG.hasGaussianLaw_sub_affineMap g

variable {Ω ι κ σ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Finite σ] {X : Ω → EuclideanSpace ℝ ι}
  {Y : Ω → σ → EuclideanSpace ℝ κ}

omit [DecidableEq ι] in
/-- **Uncorrelated Gaussian residuals are independent.** If `X` and `Y` are jointly Gaussian and
the residual `X - g Y` of an affine map `g` is uncorrelated with every member of the family `Y`,
the residual is independent of `Y`. -/
theorem indepFun_sub_affineMap (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (g : (σ → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι)
    (h : ∀ j, HasCrossCov P (fun ω ↦ X ω - g (Y ω)) (fun ω ↦ Y ω j) 0) :
    IndepFun (fun ω ↦ X ω - g (Y ω)) Y P := by
  have := Fintype.ofFinite σ
  have := hXY.isProbabilityMeasure
  have hEY := hXY.hasGaussianLaw_sub_affineMap g
  have hY (j : σ) : MemLp (fun ω ↦ Y ω j) 2 P :=
    (hXY.snd.map_fun (ContinuousLinearMap.proj j)).memLp_two
  refine hEY.indepFun_of_covariance_strongDual fun L₁ L₂ ↦ ?_
  -- `L₂` is the inner product with a unit vector after the affine map `t ↦ L₂ t • e` onto a line.
  let e : EuclideanSpace ℝ Unit := EuclideanSpace.single () 1
  let F : (σ → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ Unit :=
    (L₂.toLinearMap.smulRight e).toAffineMap
  have hF := hasCrossCov_zero_iff.mp (hasCrossCov_affineMap_pi_zero hEY.fst.memLp_two hY h F)
    ((InnerProductSpace.toDual ℝ _).symm L₁) e
  have h₁ : L₁ ∘ (fun ω ↦ X ω - g (Y ω)) =
      fun ω ↦ ⟪(InnerProductSpace.toDual ℝ _).symm L₁, X ω - g (Y ω)⟫ := by
    funext ω
    simp [InnerProductSpace.toDual_symm_apply]
  have h₂ : L₂ ∘ Y = fun ω ↦ ⟪e, F (Y ω)⟫ := by
    funext ω
    simp [F, e, real_inner_smul_right]
  rw [h₁, h₂]
  exact hF

/-- **Gaussian conditioning through an uncorrelated residual.** Let `X` and `Y` be jointly
Gaussian and `g` an affine map. If the residual `X - g Y` has mean zero and covariance `S` and is
uncorrelated with every member of the family `Y`, then the conditional law of `X` given `Y = t`
is `N(g t, S)`, for almost every `t` under the law of `Y`. -/
theorem condDistrib_ae_eq_multivariateGaussian [IsFiniteMeasure P]
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (g : (σ → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (h0 : ∫ ω, X ω - g (Y ω) ∂P = 0)
    (hS : HasCrossCov P (fun ω ↦ X ω - g (Y ω)) (fun ω ↦ X ω - g (Y ω)) S)
    (h : ∀ j, HasCrossCov P (fun ω ↦ X ω - g (Y ω)) (fun ω ↦ Y ω j) 0) :
    ∀ᵐ t ∂P.map Y, condDistrib X Y P t = multivariateGaussian (g t) S := by
  have := Fintype.ofFinite σ
  have hL : HasLaw (fun ω ↦ X ω - g (Y ω)) (multivariateGaussian 0 S) P :=
    (hXY.hasGaussianLaw_sub_affineMap g).fst.hasLaw_multivariateGaussian h0 hS
  -- `X` is `g Y` plus the residual, which is independent of `Y` with law `N(0, S)`.
  have hX : X = fun ω ↦ g (Y ω) + (X ω - g (Y ω)) := by
    funext ω
    abel
  filter_upwards [condDistrib_comp_prodMk_ae_eq_of_indepFun hXY.snd.aemeasurable hL
    (hXY.indepFun_sub_affineMap g h) (f := fun z ↦ g z.1 + z.2)
    ((g.continuous_of_finiteDimensional.measurable.comp measurable_fst).add measurable_snd)]
    with t ht
  rw [hX, ht, Probability.map_const_add_multivariateGaussian, add_zero]

end ProbabilityTheory.HasGaussianLaw
