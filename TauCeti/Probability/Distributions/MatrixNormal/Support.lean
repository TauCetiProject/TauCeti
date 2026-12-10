/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.MatrixNormal.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Topology.Instances.Matrix

/-!
# Support of matrix normal laws

For positive semidefinite row and column covariances `U` and `V`, the support of the matrix
normal law with mean `M` is the affine set `{M + U * B * V}` of matrices. Under vectorization this
is the affine range of the Kronecker covariance `V ⊗ₖ U`, the support of the vectorized Gaussian,
because `V ⊗ₖ U` maps `vec B` to `vec (U * B * V)`. The law is concentrated on this set for all
parameters, which gives an almost-sure carrier for random matrices with that law.

If the Kronecker covariance is not positive definite, the matrix normal law is singular with
respect to product Lebesgue measure on matrix entries. This includes zero and other singular
covariances; invalid covariance parameters instead give the point mass at the mean. When both
index types are nonempty, `V ⊗ₖ U` is positive definite for positive semidefinite `U` and `V`
only if both are, so the law is singular as soon as `U` or `V` is not positive definite.

## Main results

* `TauCeti.Probability.support_matrixNormalMeasure`: the support is `{M + U * B * V}`.
* `TauCeti.Probability.ae_mem_range_matrixNormalMeasure`: the law is concentrated on
  `{M + U * B * V}`.
* `TauCeti.Probability.mutuallySingular_matrixNormalMeasure_volume_of_not_posDef`: singularity
  when `U` or `V` is not positive definite.

## References

* A. K. Gupta and D. K. Nagar, *Matrix Variate Distributions*, Chapman & Hall/CRC, 2000,
  chapter 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The support of a matrix normal law with positive semidefinite covariances `U` and `V` is the
affine set `{M + U * B * V}`, the inverse vectorization of the affine range of its Kronecker
covariance. -/
@[simp]
theorem support_matrixNormalMeasure (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ}
    {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (matrixNormalMeasure M U V).support = Set.range fun B : Matrix ι κ ℝ => M + U * B * V := by
  -- The inverse vectorization of the affine range of `V ⊗ₖ U` is `{M + U * B * V}`.
  have hset : {X : Matrix ι κ ℝ | WithLp.toLp 2 X.vec ∈
      (AffineSubspace.mk' (WithLp.toLp 2 M.vec)
        (LinearMap.range (Matrix.toEuclideanLin (V ⊗ₖ U))) :
          Set (EuclideanSpace ℝ (κ × ι)))} =
      Set.range fun B : Matrix ι κ ℝ => M + U * B * V := by
    have h := Matrix.range_kronecker_mulVec U V
    rw [hV.isHermitian.isSymm.eq] at h
    ext X
    have key : (X - M).vec ∈ Set.range (fun v : κ × ι → ℝ ↦ (V ⊗ₖ U) *ᵥ v) ↔
        X ∈ Set.range fun B : Matrix ι κ ℝ => M + U * B * V := by
      rw [h]
      simp [eq_sub_iff_add_eq', ← Matrix.vec_add, Matrix.vec_inj]
    rw [← key]
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_range,
      Set.mem_range, Matrix.toLpLin_apply, vsub_eq_sub, ← WithLp.toLp_sub,
      (WithLp.toLp_injective 2).eq_iff, Matrix.vec_sub]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.ofLp, hy⟩, fun ⟨v, hv⟩ ↦ ⟨WithLp.toLp 2 v, hv⟩⟩
  let e : EuclideanSpace ℝ (κ × ι) ≃ₜ Matrix ι κ ℝ :=
    { toFun := fun x ↦ Matrix.of fun i j ↦ x.ofLp (j, i)
      invFun := fun X ↦ WithLp.toLp 2 X.vec
      -- The inverse laws reduce entrywise to `Matrix.of` and `Matrix.vec` by definition.
      left_inv := fun x ↦ by ext ⟨j, i⟩; rfl
      right_inv := fun X ↦ by ext i j; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        exact (PiLp.continuous_toLp 2 _).comp <|
          continuous_pi fun ij ↦ continuous_id.matrix_elem ij.2 ij.1 }
  -- Identify the measurable-equivalence coercion with the homeomorphism coercion expected below.
  have he : ((matrixVecMeasurableEquiv 2).symm : EuclideanSpace ℝ (κ × ι) →
      Matrix ι κ ℝ) = e :=
    funext fun x ↦ matrixVecMeasurableEquiv_symm_apply 2 x
  rw [← hset, matrixNormalMeasure_of_posSemidef M hU hV]
  rw [he]
  rw [Measure.support_map_homeomorph,
    support_multivariateGaussian (hV.kronecker hU)]
  rw [e.image_eq_preimage_symm]
  -- The inverse of `e` is definitionally column-stacking vectorization.
  rfl

/-- A matrix normal law is almost surely in the affine set `{M + U * B * V}`, including at invalid
parameters where the law is the Dirac fallback. -/
theorem ae_mem_range_matrixNormalMeasure (M : Matrix ι κ ℝ) (U : Matrix ι ι ℝ)
    (V : Matrix κ κ ℝ) :
    ∀ᵐ X ∂matrixNormalMeasure M U V, X ∈ Set.range fun B : Matrix ι κ ℝ => M + U * B * V := by
  by_cases h : U.PosSemidef ∧ V.PosSemidef
  · rw [← support_matrixNormalMeasure M h.1 h.2]
    exact Measure.support_mem_ae
  · rw [matrixNormalMeasure_of_not_posSemidef M h, ae_dirac_eq]
    exact Filter.eventually_pure.2 ⟨0, by simp⟩

/-- Invalid row or column covariance parameters give singleton support at the mean. -/
@[simp]
theorem support_matrixNormalMeasure_of_not_posSemidef (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (h : ¬(U.PosSemidef ∧ V.PosSemidef)) :
    (matrixNormalMeasure M U V).support = {M} := by
  rw [matrixNormalMeasure_of_not_posSemidef M h, Measure.support_dirac, closure_singleton]

/-- A matrix normal law with singular Kronecker covariance is singular with respect to product
Lebesgue measure on its entries. -/
theorem mutuallySingular_matrixNormalMeasure_volume (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hUV : ¬(V ⊗ₖ U).PosDef) :
    matrixNormalMeasure M U V ⟂ₘ (volume : Measure (Matrix ι κ ℝ)) := by
  by_cases h : U.PosSemidef ∧ V.PosSemidef
  · have hsing := (matrixVecMeasurableEquiv (m := ι) (n := κ) (α := ℝ) 2).symm.measurableEmbedding
      |>.mutuallySingular_map
        (mutuallySingular_multivariateGaussian_volume hUV (WithLp.toLp 2 M.vec))
    rw [(volume_preserving_matrixVecMeasurableEquiv (m := ι) (n := κ)).symm.map_eq] at hsing
    rwa [← matrixNormalMeasure_of_posSemidef M h.1 h.2] at hsing
  · rw [matrixNormalMeasure_of_not_posSemidef M h]
    have hne : Nonempty (κ × ι) := by
      by_contra hempty
      let _ : IsEmpty (κ × ι) := not_nonempty_iff.mp hempty
      apply hUV
      exact ⟨Subsingleton.elim _ _, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
    let _ : Nonempty κ := ⟨hne.some.1⟩
    let _ : Nonempty ι := ⟨hne.some.2⟩
    have hnull : NullSingletonClass (volume : Measure (Matrix ι κ ℝ)) := by
      rw [← (volume_preserving_matrixVecMeasurableEquiv (m := ι) (n := κ)).symm.map_eq]
      exact Measure.nullSingletonClass_map_of_injective
        (matrixVecMeasurableEquiv 2).symm.measurable.aemeasurable
        (matrixVecMeasurableEquiv 2).symm.injective
    exact @mutuallySingular_dirac _ _ _ M volume hnull

/-- A matrix normal law on matrices with nonempty row and column types is singular with respect
to product Lebesgue measure on its entries as soon as the row or column covariance is not positive
definite. This includes the point-mass fallback at invalid parameters. -/
theorem mutuallySingular_matrixNormalMeasure_volume_of_not_posDef [Nonempty ι] [Nonempty κ]
    (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (h : ¬(U.PosDef ∧ V.PosDef)) :
    matrixNormalMeasure M U V ⟂ₘ (volume : Measure (Matrix ι κ ℝ)) := by
  by_cases hpsd : U.PosSemidef ∧ V.PosSemidef
  · exact mutuallySingular_matrixNormalMeasure_volume M fun hVU ↦
      h ⟨hVU.of_kronecker_right hpsd.1, hVU.of_kronecker_left hpsd.2⟩
  -- The fallback `δ_M` is also the matrix normal law with zero row covariance.
  rw [matrixNormalMeasure_of_not_posSemidef M hpsd, ← matrixNormalMeasure_zero_left M V]
  refine mutuallySingular_matrixNormalMeasure_volume M fun h0 ↦ ?_
  rw [Matrix.kronecker_zero] at h0
  exact h0.isUnit.ne_zero rfl

/-- At a singular Kronecker covariance, the ambient Radon--Nikodym derivative of a matrix normal
law vanishes almost everywhere. -/
theorem rnDeriv_matrixNormalMeasure_of_not_posDef (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hUV : ¬(V ⊗ₖ U).PosDef) :
    (matrixNormalMeasure M U V).rnDeriv volume =ᵐ[volume] 0 :=
  (mutuallySingular_matrixNormalMeasure_volume M hUV).rnDeriv_ae_eq_zero

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix ι κ ℝ} {M : Matrix ι κ ℝ}
  {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}

/-- A random matrix with a matrix normal law lies almost surely in the affine set
`{M + U * B * V}`. -/
theorem HasLaw.ae_mem_range_matrixNormalMeasure (hX : HasLaw X (matrixNormalMeasure M U V) P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.range fun B : Matrix ι κ ℝ => M + U * B * V :=
  ae_of_ae_map hX.aemeasurable <| hX.map_eq ▸
    TauCeti.Probability.ae_mem_range_matrixNormalMeasure M U V

end ProbabilityTheory
