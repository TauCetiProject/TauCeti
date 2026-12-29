/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.RandomField.Excursion.KacRice.GaussianField

/-!
# The Kac–Rice formula for a Gaussian process on the line

This file states the Kac–Rice formula for Gaussian fields,
`ProbabilityTheory.IsGaussianProcess.lintegral_encard_levelSet_eq`, for a real Gaussian process
indexed by `ℝ`, with the ordinary derivative of the paths and the real Gaussian density.

## Main results

* `ProbabilityTheory.IsGaussianProcess.lintegral_encard_levelSet_eq_of_real`: the mean number of
  points of a Borel set of the line at which the process takes the value `u`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, §11.1–11.2.
-/

public section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ → Ω → ℝ}

/-- The isometry of the line with the one-dimensional Euclidean space. -/
private noncomputable def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- The isometry sends `x` to the vector with entry `x`. -/
private theorem lineEquiv_apply (x : ℝ) : lineEquiv x = EuclideanSpace.single default x := by
  ext i
  rw [Subsingleton.elim i default]
  exact (OrthonormalBasis.singleton_repr x _).trans (by simp)

/-- The entry of the image of `x` is `x`. -/
private theorem lineEquiv_apply_default (x : ℝ) : lineEquiv x default = x := by
  simp [lineEquiv_apply]

/-- The derivative of a real function, read on the one-dimensional Euclidean space. -/
private theorem fderiv_lineEquiv_comp (g : ℝ → ℝ) (s : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun x ↦ lineEquiv (g (lineEquiv.symm x))) s =
      deriv g (lineEquiv.symm s) • ContinuousLinearMap.id ℝ _ := by
  have h : (fun x ↦ lineEquiv (g (lineEquiv.symm x))) =
      lineEquiv.toContinuousLinearEquiv ∘ g ∘ lineEquiv.symm.toContinuousLinearEquiv := rfl
  rw [h, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : fderiv ℝ g (lineEquiv.symm s) (lineEquiv.symm x) =
      deriv g (lineEquiv.symm s) * lineEquiv.symm x := by
    rw [← toSpanSingleton_deriv]
    simp [mul_comm]
  simp [hx, ← smul_eq_mul]

/-- The law of a real Gaussian variable, read on the one-dimensional Euclidean space. -/
private theorem hasLaw_lineEquiv_comp {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    HasLaw (fun ω ↦ lineEquiv (Z ω)) (multivariateGaussian (lineEquiv P[Z])
      (Matrix.of fun _ _ ↦ (Var[Z; P].toNNReal : ℝ))) P := by
  have h : multivariateGaussian (lineEquiv P[Z])
      (Matrix.of fun _ _ ↦ (Var[Z; P].toNNReal : ℝ)) =
      (gaussianReal P[Z] Var[Z; P].toNNReal).map lineEquiv := by
    refine (EuclideanSpace.multivariateGaussian_eq_map_single (ι := Fin 1) _ _).trans ?_
    rw [lineEquiv_apply_default, Matrix.of_apply, Real.toNNReal_coe]
    exact congrArg (Measure.map · _) (funext fun x ↦ (lineEquiv_apply x).symm)
  rw [h]
  exact (hasLaw_map lineEquiv.continuous.measurable.aemeasurable).comp hZ.hasLaw_gaussianReal

/-- The difference of two multiples of the identity. This is `sub_smul` for these types: rewriting
with `← sub_smul` does not find the pattern here. -/
private theorem smul_id_sub_smul_id (c d : ℝ) :
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) - d • ContinuousLinearMap.id ℝ _ =
      (c - d) • ContinuousLinearMap.id ℝ _ :=
  (sub_smul c d _).symm

/-- The determinant of a sum of two multiples of the identity of a line. -/
private theorem det_smul_id_add_smul_id (c d : ℝ) :
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) +
      d • ContinuousLinearMap.id ℝ _).det = c + d := by
  have h : c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) +
      d • ContinuousLinearMap.id ℝ _ = (c + d) • ContinuousLinearMap.id ℝ _ :=
    (add_smul c d _).symm
  simp [h, ContinuousLinearMap.det]

/-- **The Kac–Rice formula for a Gaussian process on the line.** Let `X` be a real Gaussian process
indexed by `ℝ` whose paths are almost surely continuously differentiable on an open set `U`, and let
`B ⊆ U` be a Borel set at the points of which `X t` has nonzero variance. Let `r t` be the
coefficient of the regression of the derivative `X' t` on `X t`, so that `X' t - r t * X t` is
independent of `X t`. Then the mean number of points `t ∈ B` with `X t = u` is the integral over `B`
of `p_t(u) E|X' t - r t * X t + r t * u|`, with `p_t` the density of `X t`. -/
theorem lintegral_encard_levelSet_eq_of_real (hX : IsGaussianProcess X P) {U : Set ℝ}
    (hU : IsOpen U) (hd : ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (X · ω) U) {B : Set ℝ} (hB : MeasurableSet B)
    (hBU : B ⊆ U) (hv : ∀ t ∈ B, Var[X t; P] ≠ 0) {r : ℝ → ℝ}
    (hr : ∀ t ∈ B, IndepFun (fun ω ↦ deriv (X · ω) t - r t * X t ω) (X t) P) (u : ℝ) :
    ∫⁻ ω, ({t ∈ B | X t ω = u}.encard : ℝ≥0∞) ∂P =
      ∫⁻ t in B, gaussianPDF P[X t] Var[X t; P].toNNReal u *
        ∫⁻ ω, ENNReal.ofReal |deriv (X · ω) t - r t * X t ω + r t * u| ∂P := by
  -- Read the process as a field on the one-dimensional Euclidean space, with values in it.
  let b := lineEquiv
  let Y (s : EuclideanSpace ℝ (Fin 1)) (ω : Ω) : EuclideanSpace ℝ (Fin 1) := b (X (b.symm s) ω)
  have hY : IsGaussianProcess Y P :=
    (hX.comp_right b.symm).comp_left fun _ ↦ b.toContinuousLinearEquiv.toContinuousLinearMap
  have hYd : ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (Y · ω) (b.symm ⁻¹' U) := hd.mono fun ω hω ↦
    b.contDiff.comp_contDiffOn (hω.comp b.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hfd (s : EuclideanSpace ℝ (Fin 1)) (ω : Ω) : fderiv ℝ (Y · ω) s =
      deriv (X · ω) (b.symm s) • ContinuousLinearMap.id ℝ _ := fderiv_lineEquiv_comp (X · ω) s
  let R (s : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    r (b.symm s) • (b.symm.toContinuousLinearEquiv.toContinuousLinearMap).smulRight
      (ContinuousLinearMap.id ℝ _)
  have hR (s : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
      R s (b y) = (r (b.symm s) * y) • ContinuousLinearMap.id ℝ _ := by
    simp [R, mul_smul]
  have key := hY.lintegral_encard_levelSet_eq (b.symm.continuous.isOpen_preimage _ hU) hYd
    (b.symm.continuous.measurable hB) (preimage_mono hBU)
    (S := fun s ↦ Matrix.of fun _ _ ↦ (Var[X (b.symm s); P].toNNReal : ℝ))
    (m := fun s ↦ b P[X (b.symm s)]) (R := R) (fun s hs ↦ ?_)
    (fun s _ ↦ hasLaw_lineEquiv_comp (hX.hasGaussianLaw_eval _)) (fun s hs ↦ ?_) (b u)
  · have hcount (ω : Ω) : {s ∈ b.symm ⁻¹' B | Y s ω = b u}.encard =
        {t ∈ B | X t ω = u}.encard := by
      rw [← encard_preimage_of_bijective b.symm.bijective {t ∈ B | X t ω = u}]
      simp [Y, preimage_ofPred_eq]
    simp only [hcount, hfd] at key
    simp only [Y, hR, smul_id_sub_smul_id, det_smul_id_add_smul_id,
      EuclideanSpace.multivariateGaussianPDF_of_unique, b, lineEquiv_apply_default] at key
    rw [key]
    exact b.symm.measurePreserving.setLIntegral_comp_preimage_emb
      b.symm.toHomeomorph.measurableEmbedding
      (fun t ↦ gaussianPDF P[X t] Var[X t; P].toNNReal u *
        ∫⁻ ω, ENNReal.ofReal |deriv (X · ω) t - r t * X t ω + r t * u| ∂P) B
  · have hpos : 0 < Var[X (b.symm s); P] := (variance_nonneg _ _).lt_of_ne' (hv _ hs)
    rw [← Matrix.diagonal_unique fun _ : Fin 1 ↦ (Var[X (b.symm s); P].toNNReal : ℝ)]
    exact Matrix.PosDef.diagonal fun _ ↦ by simpa using hpos
  · simp only [hfd]
    simp only [Y, hR, smul_id_sub_smul_id]
    exact (hr _ hs).comp (φ := fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ _) (ψ := b)
      (continuous_id.smul continuous_const).measurable b.continuous.measurable

end ProbabilityTheory.IsGaussianProcess
