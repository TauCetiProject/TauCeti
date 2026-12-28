/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.Moments.CrossCovariance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.Probability.Distributions.Gaussian.Conditional.Process
import TauCeti.Probability.Distributions.Gaussian.PathDerivative

/-!
# Local regression of a smooth Gaussian field on its value at a point

Let `X : E → Ω → EuclideanSpace ℝ ι` be a Gaussian field on a normed space whose paths are almost
surely differentiable at each point near `t₀`, and suppose that `X t₀` has a nonsingular covariance
matrix. Regress the whole field on its value at `t₀`:

`X t = R t (X t₀) + (X t - R t (X t₀))`,

where the residual field is independent of `X t₀`, `R t₀ = 1`, and the regression operator `R t` is
differentiable in `t`. Near `t₀` the operator `R t` is invertible, and with `A t = (R t)⁻¹`

`A t (X t) = X t₀ + Y t`, with `Y` independent of `X t₀`.

So, up to a differentiable invertible change of frame, a smooth Gaussian field is near `t₀` an
independent Gaussian vector plus a smooth field, and `X t = u` holds if and only if the
independent field `F t = A t u - Y t` takes the random level `X t₀` at `t`. The independent level
`X t₀` has a density, so when `E` has dimension `card ι` the expected number of solutions of
`F t = X t₀` follows from the area formula and Tonelli's theorem. This makes the decomposition a
route to the Kac–Rice formula for the expected number of points of a Gaussian field at a given
level. It uses no modulus of continuity of the derivative of `X`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.exists_regression_differentiableAt`: the regression
  operators, at all points of `E`, of a field on any jointly Gaussian vector with nonsingular
  covariance matrix, differentiable wherever the paths are.
* `ProbabilityTheory.IsGaussianProcess.exists_regression_apply_differentiableAt`: the case of the
  vector `X t₀`, with the operators `R t` above.
* `ProbabilityTheory.IsGaussianProcess.exists_isOpen_indepFun_apply_sub`: the local decomposition
  `A t (X t) = X t₀ + Y t`.
* `ProbabilityTheory.IsGaussianProcess.eq_one_of_indepFun_apply_sub` and
  `ProbabilityTheory.IsGaussianProcess.differentiableAt_of_eventually_indepFun_apply_sub`:
  independence alone forces `A t₀ = 1`, and `A` is differentiable at `t₀` if the paths of `X` are.
* `ProbabilityTheory.IsGaussianProcess.contDiffOn_of_indepFun_apply_sub`: if `E` is
  finite-dimensional, the operators `A t` are continuously differentiable in `t` if the paths of `X`
  are.
* `ProbabilityTheory.IsGaussianProcess.fderiv_flip_eq_neg_of_indepFun`: the derivative of `A` at
  `t₀` is, up to the sign and the order of the arguments, the regression operator of the derivative
  of `X` at `t₀` on `X t₀`.
* `ProbabilityTheory.IsGaussianProcess.exists_isOpen_measurable_eq_iff`: near `t₀`, the level sets
  of `X` are the sets where the jointly measurable field `F t = A t u - Y t`, independent of
  `X t₀`, takes the random level `X t₀`.

## Implementation notes

The field `X` need not be centred. The regression operator is `C t * S⁻¹`, where `S` is the
covariance matrix of `X t₀` and `C t` the cross-covariance matrix of `X t` with `X t₀`. It is
differentiable because the covariances of a Gaussian process with differentiable paths are
(`ProbabilityTheory.IsGaussianProcess.exists_hasFDerivAt_covariance`).

The residual field takes values in a space of functions on an uncountable set, for which evaluation
is not jointly measurable. The last theorem therefore expresses independence through a sub-σ-algebra
`m` of `Ω` and gives joint measurability for the product of the Borel σ-algebra with `m`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, §11.2, for the
  Kac–Rice formula and Gaussian regression.
* J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley,
  2009, Chapter 6, for Kac–Rice formulas by regression.
-/

public section

open MeasureTheory Filter Topology Set Function TauCeti

open scoped Ring

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω E ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype ι]

/-- **Differentiable regression of a Gaussian field on a Gaussian vector.** Let the field `X` and
the vector `V` be jointly Gaussian, and let the covariance matrix `S` of `V` be nonsingular. There
are operators `R t`, with matrix `C * S⁻¹` where `C` is the cross-covariance matrix of `X t` with
`V`, such that the residual field `X t - R t V`, over all `t` at once, is independent of `V`. The
operator `R t` is differentiable at every point where the paths of `X` are almost surely
differentiable. -/
theorem exists_regression_differentiableAt [Fintype κ] [DecidableEq κ]
    {X : E → Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (h : IsGaussianProcess (fun t ω ↦ (X t ω, V ω)) P)
    {S : Matrix κ κ ℝ} (hS : HasCrossCov P V V S) (hSu : IsUnit S) :
    ∃ R : E → EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι,
      (∀ t C, HasCrossCov P (X t) V C →
        R t = LinearMap.toContinuousLinearMap (C * S⁻¹).toEuclideanLin) ∧
      (∀ t, (∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) → DifferentiableAt ℝ R t) ∧
      IndepFun (fun ω t ↦ X t ω - R t (V ω)) V P := by
  have := h.isProbabilityMeasure
  choose C hC using fun t ↦ exists_hasCrossCov (h.hasGaussianLaw_eval t).fst.memLp_two
    (h.hasGaussianLaw_eval t).snd.memLp_two
  rw [Matrix.isUnit_iff_isUnit_det] at hSu
  -- The regression matrix is the cross-covariance matrix times the inverse of the covariance.
  refine ⟨fun t ↦ LinearMap.toContinuousLinearMap (C t * S⁻¹).toEuclideanLin,
    fun t C' hC' ↦ by simp only [(hC t).unique hC'], fun t ht ↦ ?_, ?_⟩
  · have hSd : DifferentiableAt ℝ (fun s i j ↦ C s i j) t := by
      refine differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 fun j ↦ ?_
      have hij : IsGaussianProcess (fun s ω ↦ (X s ω i, V ω j)) P :=
        h.comp_left fun _ ↦ ((EuclideanSpace.proj i).comp (.fst ℝ _ _)).prod
          ((EuclideanSpace.proj j).comp (.snd ℝ _ _))
      obtain ⟨D, -, hD⟩ := hij.exists_hasFDerivAt_covariance (t := t)
        (X' := fun ω ↦ (EuclideanSpace.proj i).comp (fderiv ℝ (X · ω) t)) <| ht.mono fun ω hω ↦
          (EuclideanSpace.proj i : _ →L[ℝ] ℝ).hasFDerivAt.comp t hω.hasFDerivAt
      simpa only [(hC _).covariance_eval] using hD.differentiableAt
    let L : (ι → κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toEuclideanLin.toLinearMap ∘ₗ
        mulRightLinearMap ι ℝ S⁻¹ ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
    exact L.toContinuousLinearMap.differentiableAt.comp t hSd
  · simp only [LinearMap.coe_toContinuousLinearMap']
    refine h.indepFun_sub_toEuclideanLin hS (R := fun t ↦ C t * S⁻¹) fun t ↦ ?_
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]
    exact hC t

variable [DecidableEq ι]

/-- **Regression of a Gaussian field on its value at a point.** Let `X` be a Gaussian field and let
the covariance matrix `S` of `X t₀` be nonsingular. There are operators `R t` with `R t₀ = 1` such
that the residual field `X t - R t (X t₀)`, over all `t` at once, is independent of `X t₀`. The
operator `R t` is differentiable at every point where the paths of `X` are almost surely
differentiable. This is `ProbabilityTheory.IsGaussianProcess.exists_regression_differentiableAt`
for the vector `X t₀`. -/
theorem exists_regression_apply_differentiableAt {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t₀ : E}
    {S : Matrix ι ι ℝ} (hS : HasCrossCov P (X t₀) (X t₀) S) (hSu : IsUnit S) :
    ∃ R : E → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι, R t₀ = 1 ∧
      (∀ t, (∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) → DifferentiableAt ℝ R t) ∧
      IndepFun (fun ω t ↦ X t ω - R t (X t₀ ω)) (X t₀) P := by
  have hpair : IsGaussianProcess (fun t ω ↦ (X t ω, X t₀ ω)) P := by
    classical
    exact hX.of_isGaussianProcess fun t ↦ ⟨{t, t₀}, .prod (.proj ⟨t, by simp⟩)
      (.proj ⟨t₀, by simp⟩), fun ω ↦ rfl⟩
  obtain ⟨R, hR, hRd, hind⟩ := hpair.exists_regression_differentiableAt hS hSu
  refine ⟨R, ?_, hRd, hind⟩
  rw [hR t₀ S hS, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).1 hSu)]
  ext x : 1
  simp

/-- **A smooth Gaussian field is locally an independent Gaussian vector plus a field.** Let the
paths of the Gaussian field `X` be almost surely differentiable at each point near `t₀`, and let the
covariance matrix `S` of `X t₀` be nonsingular. On a neighbourhood `V` of `t₀` there are invertible
operators `A t`, differentiable in `t` and with `A t₀ = 1`, such that the field `A t (X t) - X t₀`
on `V` is independent of `X t₀`. -/
theorem exists_isOpen_indepFun_apply_sub {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t₀ : E}
    {S : Matrix ι ι ℝ} (hS : HasCrossCov P (X t₀) (X t₀) S) (hSu : IsUnit S)
    (hd : ∀ᶠ t in 𝓝 t₀, ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) :
    ∃ V : Set E, IsOpen V ∧ t₀ ∈ V ∧
      ∃ A : E → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι, A t₀ = 1 ∧
        DifferentiableOn ℝ A V ∧ (∀ t ∈ V, IsUnit (A t)) ∧
        IndepFun (fun ω (t : V) ↦ A t (X t ω) - X t₀ ω) (X t₀) P := by
  obtain ⟨R, hR₀, hRd, hind⟩ := hX.exists_regression_apply_differentiableAt hS hSu
  have hcont : ContinuousAt R t₀ := (hRd t₀ hd.self_of_nhds).continuousAt
  have hunit : ∀ᶠ t in 𝓝 t₀, IsUnit (R t) :=
    hcont.eventually (Units.isOpen.mem_nhds (hR₀ ▸ isUnit_one))
  obtain ⟨V, hV, hVo, ht₀⟩ := eventually_nhds_iff.1 (hd.and hunit)
  refine ⟨V, hVo, ht₀, fun t ↦ (R t)⁻¹ʳ, by simp [hR₀],
    fun t ht ↦ ((hRd t (hV t ht).1).inverse (hV t ht).2).differentiableWithinAt,
    fun t ht ↦ (hV t ht).2.ringInverse, ?_⟩
  have h := hind.comp (φ := fun z (t : V) ↦ (R t)⁻¹ʳ (z t)) (ψ := id) (by fun_prop) measurable_id
  convert h using 1
  swap
  · rfl
  ext ω t : 2
  have hinv : (R t)⁻¹ʳ (R t (X t₀ ω)) = X t₀ ω :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel (R t) (hV t t.property).2) (X t₀ ω)
  simp [hinv]

/-- The cross-covariance matrix of a continuous linear image `L V` with `W`. -/
private theorem hasCrossCov_clm_apply_left {V W : Ω → EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (h : HasCrossCov P V W C) (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    HasCrossCov P (fun ω ↦ L (V ω)) W ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm L * C) := by
  have hL (x : EuclideanSpace ℝ ι) :
      ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm L).toEuclideanLin x = L x := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, StarAlgEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe]
  simpa only [hL] using h.map_left ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm L)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- If `A (X t) - X t₀` is independent of `X t₀`, then `A * C = S`, where `C` is the
cross-covariance matrix of `X t` with `X t₀` and `S` is the covariance matrix of `X t₀`. -/
private theorem mul_toEuclideanCLM_eq_of_indepFun {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t t₀ : E} {S C : Matrix ι ι ℝ}
    (hS : HasCrossCov P (X t₀) (X t₀) S) (hC : HasCrossCov P (X t) (X t₀) C)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IndepFun (fun ω ↦ A (X t ω) - X t₀ ω) (X t₀) P) :
    A * Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) C = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S := by
  have := hX.isProbabilityMeasure
  have hL2 (t : E) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  let Φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have h0 := hA.hasCrossCov_zero ((A.continuous.measurable.comp_aemeasurable
    (hL2 t).aemeasurable).sub (hL2 t₀).aemeasurable) (hL2 t₀).aemeasurable
  have h1 := HasCrossCov.sub_left (A.comp_memLp' (hL2 t)) (hL2 t₀) (hL2 t₀)
    (hasCrossCov_clm_apply_left hC A) hS
  rw [← sub_eq_zero.1 (h1.unique h0), map_mul, Φ.apply_symm_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **The frame is the identity at the centre.** Let `X` be a Gaussian field and let the covariance
matrix of `X t₀` be nonsingular. If `A (X t₀) - X t₀` is independent of `X t₀`, then `A = 1`. -/
theorem eq_one_of_indepFun_apply_sub {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t₀ : E} {S : Matrix ι ι ℝ}
    (hS : HasCrossCov P (X t₀) (X t₀) S) (hSu : IsUnit S)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IndepFun (fun ω ↦ A (X t₀ ω) - X t₀ ω) (X t₀) P) : A = 1 :=
  (hSu.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ))).mul_eq_right.1
    (hX.mul_toEuclideanCLM_eq_of_indepFun hS hS hA)

/-- **The frame is differentiable at the centre.** Let the covariance matrix of `X t₀` be
nonsingular, and let the paths of the Gaussian field `X` be almost surely differentiable at `t₀`. If
`A t (X t) - X t₀` is independent of `X t₀` for `t` near `t₀`, then `A` is differentiable at `t₀`:
near `t₀` it is the inverse of the regression operator of `X t` on `X t₀`. -/
theorem differentiableAt_of_eventually_indepFun_apply_sub {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t₀ : E} {S : Matrix ι ι ℝ}
    (hS : HasCrossCov P (X t₀) (X t₀) S) (hSu : IsUnit S)
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t₀)
    {A : E → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : ∀ᶠ t in 𝓝 t₀, IndepFun (fun ω ↦ A t (X t ω) - X t₀ ω) (X t₀) P) :
    DifferentiableAt ℝ A t₀ := by
  have := hX.isProbabilityMeasure
  have hL2 (t : E) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  let Φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  obtain ⟨R, hR₀, hRd, hind⟩ := hX.exists_regression_apply_differentiableAt hS hSu
  have hRu : ∀ᶠ t in 𝓝 t₀, IsUnit (R t) :=
    (hRd t₀ hd).continuousAt.eventually (Units.isOpen.mem_nhds (hR₀ ▸ isUnit_one))
  refine ((hRd t₀ hd).inverse hRu.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [hA, hRu] with t ht hu
  -- The cross-covariance matrix of `X t` with `X t₀` is that of `R t (X t₀)`.
  have hRL2 : MemLp (fun ω ↦ R t (X t₀ ω)) 2 P := (R t).comp_memLp' (hL2 t₀)
  have hres : HasCrossCov P (fun ω ↦ X t ω - R t (X t₀ ω)) (X t₀) 0 :=
    (hind.comp (φ := fun z : E → EuclideanSpace ℝ ι ↦ z t) (measurable_pi_apply t)
      measurable_id).hasCrossCov_zero ((hL2 t).sub hRL2).aemeasurable (hL2 t₀).aemeasurable
  have hC := HasCrossCov.add_left ((hL2 t).sub hRL2) hRL2 (hL2 t₀) hres
    (hasCrossCov_clm_apply_left hS (R t))
  simp only [Pi.sub_apply, sub_add_cancel, zero_add] at hC
  have hAR : A t * R t = 1 := by
    have h := hX.mul_toEuclideanCLM_eq_of_indepFun hS hC ht
    rw [map_mul, StarAlgEquiv.apply_symm_apply, ← mul_assoc] at h
    exact (hSu.map Φ).mul_eq_right.1 h
  rw [← Ring.mul_inverse_cancel_right _ (A t) hu, hAR, one_mul]

/-- **The frame is continuously differentiable.** Let `X` be a Gaussian field on a
finite-dimensional space, let the covariance matrix `S` of `X t₀` be nonsingular, and let the paths
of `X` be almost surely continuously differentiable on an open set `V`. If `A t (X t) - X t₀` is
independent of `X t₀` for every `t ∈ V`, then `A` is continuously differentiable on `V`. Indeed
`A t * C t = S`, where `C t` is the cross-covariance matrix of `X t` with `X t₀`. This applies to
the frame of `ProbabilityTheory.IsGaussianProcess.exists_isOpen_indepFun_apply_sub`. -/
theorem contDiffOn_of_indepFun_apply_sub [FiniteDimensional ℝ E] {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t₀ : E} {S : Matrix ι ι ℝ} (hS : HasCrossCov P (X t₀) (X t₀) S)
    (hSu : IsUnit S) {V : Set E} (hV : IsOpen V) (hd : ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (X · ω) V)
    {A : E → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : ∀ t ∈ V, IndepFun (fun ω ↦ A t (X t ω) - X t₀ ω) (X t₀) P) : ContDiffOn ℝ 1 A V := by
  have := hX.isProbabilityMeasure
  have hL2 (t : E) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  choose C hC using fun t ↦ exists_hasCrossCov (hL2 t) (hL2 t₀)
  let Φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have hAC {t : E} (ht : t ∈ V) : A t * Φ (C t) = Φ S :=
    hX.mul_toEuclideanCLM_eq_of_indepFun hS (hC t) (hA t ht)
  have hCu {t : E} (ht : t ∈ V) : IsUnit (Φ (C t)) := by
    have h : IsUnit (Φ.symm (A t) * C t) := by
      rw [← Φ.symm_apply_apply (C t), ← map_mul, hAC ht, Φ.symm_apply_apply]
      exact hSu
    exact (isUnit_of_mul_isUnit_right h).map Φ
  have hCd : ContDiffOn ℝ 1 (fun t ↦ Φ (C t)) V := by
    have hentry : ContDiffOn ℝ 1 (fun t i j ↦ C t i j) V := by
      refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
      have hij : IsGaussianProcess (fun t ω ↦ (X t ω i, X t₀ ω j)) P := by
        classical
        exact hX.of_isGaussianProcess fun t ↦ ⟨{t, t₀},
          ((EuclideanSpace.proj i).comp (.proj ⟨t, by simp⟩)).prod
            ((EuclideanSpace.proj j).comp (.proj ⟨t₀, by simp⟩)), fun ω ↦ rfl⟩
      simpa only [(hC _).covariance_eval] using hij.contDiffOn_covariance hV <| hd.mono fun ω hω ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hω
    let L : (ι → ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      Φ.toLinearEquiv.toLinearMap ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
    exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hentry
  refine (contDiffOn_const.mul (hCd.inverse fun t ht ↦ hCu ht)).congr (f := fun t ↦
    Φ S * (Φ (C t))⁻¹ʳ) fun t ht ↦ ?_
  rw [← hAC ht, Ring.mul_inverse_cancel_right _ _ (hCu ht)]

/-- If the field `A t (X t) - X t₀` is independent of `X t₀` for `t` near `t₀`, then its derivative
at `t₀` is uncorrelated with `X t₀`. -/
private theorem hasCrossCov_apply_zero_of_eventually_indepFun {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t₀ : E}
    {A : E → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hind : ∀ᶠ t in 𝓝 t₀, IndepFun (fun ω ↦ A t (X t ω) - X t₀ ω) (X t₀) P)
    {D : Ω → E →L[ℝ] EuclideanSpace ℝ ι}
    (hD : ∀ᵐ ω ∂P, HasFDerivAt (fun t ↦ A t (X t ω) - X t₀ ω) (D ω) t₀)
    (v : E) : HasCrossCov P (fun ω ↦ D ω v) (X t₀) 0 := by
  have := hX.isProbabilityMeasure
  refine hasCrossCov_zero_iff.2 fun a b ↦ ?_
  have hproc : IsGaussianProcess
      (fun t ω ↦ (inner ℝ a (A t (X t ω) - X t₀ ω), inner ℝ b (X t₀ ω))) P := by
    classical
    exact hX.of_isGaussianProcess fun t ↦ ⟨{t, t₀},
      ((innerSL ℝ a).comp ((A t).comp (.proj ⟨t, by simp⟩) - .proj ⟨t₀, by simp⟩)).prod
        ((innerSL ℝ b).comp (.proj ⟨t₀, by simp⟩)), fun ω ↦ rfl⟩
  obtain ⟨C, hC, hCd⟩ := hproc.exists_hasFDerivAt_covariance (t := t₀)
    (X' := fun ω ↦ (innerSL ℝ a).comp (D ω)) <| hD.mono fun ω hω ↦
      (innerSL ℝ a).hasFDerivAt.comp t₀ hω
  have h0 : HasFDerivAt (fun t ↦ cov[fun ω ↦ inner ℝ a (A t (X t ω) - X t₀ ω),
      fun ω ↦ inner ℝ b (X t₀ ω); P]) (0 : E →L[ℝ] ℝ) t₀ := by
    refine (hasFDerivAt_const (0 : ℝ) t₀).congr_of_eventuallyEq (hind.mono fun t ht ↦ ?_)
    exact hasCrossCov_zero_iff.1 (ht.hasCrossCov_zero
      (((A t).continuous.measurable.comp_aemeasurable (hX.aemeasurable t)).sub
        (hX.aemeasurable t₀)) (hX.aemeasurable t₀)) a b
  simpa [hCd.unique h0] using (hC v).symm

/-- **The regression of the derivative, read off from the frame.** Let the covariance matrix `S` of
`X t₀` be nonsingular, let the paths of the Gaussian field `X` be almost surely differentiable at
`t₀`, and let `A t (X t) - X t₀` be independent of `X t₀` for `t` near `t₀`. If
`DX(t₀) - R (X t₀)` is independent of `X t₀`, then `R x v = - DA(t₀) v x`. This applies to the frame
of `ProbabilityTheory.IsGaussianProcess.exists_isOpen_indepFun_apply_sub`. -/
theorem fderiv_flip_eq_neg_of_indepFun {X : E → Ω → EuclideanSpace ℝ ι}
    (hX : IsGaussianProcess X P) {t₀ : E}
    {S : Matrix ι ι ℝ} (hS : HasCrossCov P (X t₀) (X t₀) S) (hSu : IsUnit S)
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t₀)
    {A : E → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hind : ∀ᶠ t in 𝓝 t₀, IndepFun (fun ω ↦ A t (X t ω) - X t₀ ω) (X t₀) P)
    {R : EuclideanSpace ℝ ι →L[ℝ] E →L[ℝ] EuclideanSpace ℝ ι}
    (hR : IndepFun (fun ω ↦ fderiv ℝ (X · ω) t₀ - R (X t₀ ω)) (X t₀) P) :
    (fderiv ℝ A t₀).flip = -R := by
  have := hX.isProbabilityMeasure
  have hA₀ := hX.eq_one_of_indepFun_apply_sub hS hSu hind.self_of_nhds
  have hA := hX.differentiableAt_of_eventually_indepFun_apply_sub hS hSu hd hind
  let D (ω : Ω) : E →L[ℝ] EuclideanSpace ℝ ι :=
    (A t₀).comp (fderiv ℝ (X · ω) t₀) + (fderiv ℝ A t₀).flip (X t₀ ω)
  have hD : ∀ᵐ ω ∂P, HasFDerivAt (fun t ↦ A t (X t ω) - X t₀ ω) (D ω) t₀ := hd.mono fun ω hω ↦
    (hA.hasFDerivAt.clm_apply hω.hasFDerivAt).sub_const _
  have hX₀ : MemLp (X t₀) 2 P := (hX.hasGaussianLaw_eval t₀).memLp_two
  have hW := hX.sumElim_fderiv (U := {t₀}) (X' := fun t ω ↦ fderiv ℝ (X · ω) t) fun t ht ↦ by
    rw [mem_singleton_iff.1 ht]
    exact hd.mono fun ω hω ↦ hω.hasFDerivAt
  have hDX (v : E) : MemLp (fun ω ↦ fderiv ℝ (X · ω) t₀ v) 2 P :=
    (hW.hasGaussianLaw_eval (.inr (⟨t₀, rfl⟩, v))).memLp_two
  have h₁ := hX.hasCrossCov_apply_zero_of_eventually_indepFun hind hD
  have h₂ (v : E) :
      HasCrossCov P (fun ω ↦ fderiv ℝ (X · ω) t₀ v - R (X t₀ ω) v) (X t₀) 0 :=
    (hR.comp (φ := fun L : E →L[ℝ] EuclideanSpace ℝ ι ↦ L v) (by fun_prop)
      measurable_id).hasCrossCov_zero ((hDX v).aemeasurable.sub
        (((R.flip v).continuous.measurable).comp_aemeasurable hX₀.aemeasurable)) hX₀.aemeasurable
  -- Subtracting, a linear image of `X t₀` is uncorrelated with `X t₀`, so the linear map is `0`.
  refine ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun v ↦
    eq_neg_of_add_eq_zero_left ?_
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := ((fderiv ℝ A t₀).flip + R).flip v
  let Φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have hDv (ω : Ω) : D ω v = fderiv ℝ (X · ω) t₀ v + fderiv ℝ A t₀ v (X t₀ ω) := by simp [D, hA₀]
  have hLX (ω : Ω) : D ω v - (fderiv ℝ (X · ω) t₀ v - R (X t₀ ω) v) = L (X t₀ ω) := by
    rw [hDv]
    simp [L]
  have hDL2 : MemLp (fun ω ↦ D ω v) 2 P := by
    simp only [hDv]
    exact (hDX v).add ((fderiv ℝ A t₀ v).comp_memLp' hX₀)
  have hRL2 : MemLp (fun ω ↦ fderiv ℝ (X · ω) t₀ v - R (X t₀ ω) v) 2 P :=
    (hDX v).sub ((R.flip v).comp_memLp' hX₀)
  have h₃ := HasCrossCov.sub_left hDL2 hRL2 hX₀ (h₁ v) (h₂ v)
  have hLS : Φ.symm L * S = 0 :=
    (hasCrossCov_clm_apply_left hS L).unique (by simpa only [← hLX, sub_zero] using h₃)
  have hL : L = 0 := by
    rw [← Φ.apply_symm_apply L, (hSu.mul_left_eq_zero).1 hLS, map_zero]
  exact DFunLike.congr_fun hL x

/-- **Level sets of a Gaussian field at an independent random level.** Let the paths of the
Gaussian field `X` be differentiable near `t₀`, and let the covariance matrix `S` of `X t₀` be
nonsingular. There are a neighbourhood `V` of `t₀`, invertible operators `A t` for `t ∈ V`,
differentiable in `t` and with `A t₀ = 1`, and a σ-algebra `m` independent of `X t₀` such that the
following holds for every level `u`. The field `F t = A t u - (A t (X t) - X t₀)` on `V` extends to
a field on `E` that is measurable for the product of the Borel σ-algebra with `m`, its paths are
differentiable on `V`, and the points `t ∈ V` with `X t = u` are the points `t ∈ V` with
`F t = X t₀`. -/
theorem exists_isOpen_measurable_eq_iff [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : E → Ω → EuclideanSpace ℝ ι} (hX : IsGaussianProcess X P)
    (hXm : ∀ t, Measurable (X t)) {t₀ : E}
    {S : Matrix ι ι ℝ} (hS : HasCrossCov P (X t₀) (X t₀) S) (hSu : IsUnit S)
    (hd : ∀ᶠ t in 𝓝 t₀, ∀ ω, DifferentiableAt ℝ (X · ω) t) :
    ∃ V : Set E, IsOpen V ∧ t₀ ∈ V ∧
      ∃ A : E → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι, A t₀ = 1 ∧
        DifferentiableOn ℝ A V ∧ (∀ t ∈ V, IsUnit (A t)) ∧
        ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧ Indep m (.comap (X t₀) inferInstance) P ∧
          ∀ u, ∃ F : E → Ω → EuclideanSpace ℝ ι, Measurable[.prod inferInstance m] (uncurry F) ∧
            (∀ ω, DifferentiableOn ℝ (F · ω) V) ∧
            (∀ t ∈ V, ∀ ω, F t ω = A t u - (A t (X t ω) - X t₀ ω)) ∧
            ∀ t ∈ V, ∀ ω, F t ω = X t₀ ω ↔ X t ω = u := by
  obtain ⟨W, hWo, ht₀W, A, hA₀, hAd, hAu, hind⟩ :=
    hX.exists_isOpen_indepFun_apply_sub hS hSu (hd.mono fun t ht ↦ .of_forall ht)
  obtain ⟨U, hU, hUo, ht₀U⟩ := eventually_nhds_iff.1 hd
  let V := W ∩ U
  have hVo : IsOpen V := hWo.inter hUo
  have hXd (ω : Ω) : DifferentiableOn ℝ (X · ω) V := fun t ht ↦
    (hU t ht.2 ω).differentiableWithinAt
  have hAd' : DifferentiableOn ℝ A V := hAd.mono inter_subset_left
  -- The σ-algebra generated by the residual field on `W`.
  let Y (ω : Ω) (t : W) : EuclideanSpace ℝ ι := A t (X t ω) - X t₀ ω
  have hYm (t : W) : Measurable[.comap Y inferInstance] fun ω ↦ Y ω t :=
    (measurable_pi_apply t).comp (comap_measurable Y)
  refine ⟨V, hVo, ⟨ht₀W, ht₀U⟩, A, hA₀, hAd', fun t ht ↦ hAu t ht.1, .comap Y inferInstance, ?_,
    hind, fun u ↦ ?_⟩
  · exact Measurable.comap_le (.of_eval fun t ↦
      ((A t).measurable.comp (hXm t)).sub (hXm t₀))
  let G (t : E) (ω : Ω) : EuclideanSpace ℝ ι := A t u - (A t (X t ω) - X t₀ ω)
  have hGd (ω : Ω) : DifferentiableOn ℝ (G · ω) V :=
    (hAd'.clm_apply (differentiableOn_const u)).sub
      ((hAd'.clm_apply (hXd ω)).sub (differentiableOn_const _))
  have hFG {t : E} (ht : t ∈ V) (ω : Ω) : (V ×ˢ univ).indicator (uncurry G) (t, ω) = G t ω :=
    indicator_of_mem (s := V ×ˢ univ) ⟨ht, mem_univ ω⟩ _
  refine ⟨fun t ω ↦ (V ×ˢ univ).indicator (uncurry G) (t, ω),
    @measurable_indicator_uncurry_of_continuousOn _ _ _ _ _ _ _ _ (.comap Y inferInstance)
      _ _ _ _ _ _ hVo.measurableSet _ (fun ω ↦ (hGd ω).continuousOn)
      fun t ht ↦ (hYm ⟨t, ht.1⟩).const_sub _,
    fun ω ↦ (hGd ω).congr fun t ht ↦ hFG ht ω, fun t ht ω ↦ hFG ht ω, fun t ht ω ↦ ?_⟩
  have hinj : Function.Injective (A t) := ((A t).isUnit_iff_bijective.1 (hAu t ht.1)).1
  simp only [hFG ht, G]
  rw [sub_sub_eq_add_sub, sub_eq_iff_eq_add, add_comm, add_right_inj, hinj.eq_iff]
  exact eq_comm

end ProbabilityTheory.IsGaussianProcess
