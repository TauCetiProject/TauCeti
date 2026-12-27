/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Haar.Ultrametric
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Geometry.Lie.TransContinuousLinearEquiv
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.NumberTheory.LocalField.Haar.LinearEquiv
import TauCeti.Topology.Algebra.ValuativeRel.Norm

/-!
# Haar measure of a Lie group over a nonarchimedean local field

Let `K` be a nonarchimedean local field of any characteristic, with normalized absolute value
`|·|_K` (`TauCeti.normalizedAbsoluteValue K`), and let `G` be a locally compact analytic Lie group
over `K`. Its model space is then finite-dimensional.

* A continuous automorphism `φ` of `G` that is analytic at `1` scales regular left Haar measures by
  `|det dφ|_K`, where `dφ` is the differential of `φ` at `1`
  (`TauCeti.Lie.mulEquivHaarChar_eq_normalizedAbsoluteValue_det`).
* So the modular character of `G` is `g ↦ |det Ad g|_K`
  (`TauCeti.Lie.modularCharacter_eq_normalizedAbsoluteValue_det_adjoint`): the image of a
  regular left Haar measure `μ` under right translation by `g` is `|det Ad g|_K • μ`
  (`TauCeti.Lie.map_mul_right_eq_normalizedAbsoluteValue_det_adjoint_smul`).
* So `G` is unimodular if and only if `|det Ad g|_K = 1` for all `g`
  (`TauCeti.Lie.isMulRightInvariant_iff_normalizedAbsoluteValue_det_adjoint_eq_one`).

In the convention of `MeasureTheory.Measure.modularCharacter`, the modular character `Δ` satisfies
`μ (X * g⁻¹) = Δ g * μ X` for a regular left Haar measure `μ`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.2 and Proposition 3.3, for the analytic charts; the construction
  of the measure on pp. 192-196, Theorem 3.71, p. 196, and the calculation of the modulus of an
  automorphism on p. 197, for the Haar measure. The source assumes characteristic zero, which is not
  needed here.
-/

public section

open MeasureTheory Measure ValuativeRel

open scoped Manifold ContDiff NNReal ENNReal

namespace TauCeti.Lie

variable {K : Type*} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners K E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- `mulEquivHaarChar_eq_normalizedAbsoluteValue_det` for an ultrametric model space. -/
private theorem mulEquivHaarChar_eq_of_isUltrametricDist [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional K E] [IsUltrametricDist E] (φ : G ≃ₜ* G) (hφ : ContMDiffAt I I ω φ 1) :
    mulEquivHaarChar φ = (normalizedAbsoluteValue K (LinearMap.det
      ((φ : G →* G).groupLieAlgebraMap I I : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) :
        ℝ≥0) := by
  have := FiniteDimensional.proper K E
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := E)
  borelize E
  let ν : Measure E := addHaar
  -- `GroupLieAlgebra I G` is the model space `E` by definition, and the measures live on `E`
  let D : E →L[K] E := (φ : G →* G).groupLieAlgebraMap I I
  -- `D` maps the unit ball onto a set of positive measure, so it is invertible
  have hdet : D.det ≠ 0 := fun h ↦ by
    have hle := mulEquivHaarChar_mul_measure_closedBall_le ν φ hφ D fun _ ↦ rfl
    rw [addHaar_image_continuousLinearMap_of_isNonarchimedeanLocalField ν D,
      show LinearMap.det (D : E →ₗ[K] E) = 0 from h] at hle
    simp [(mulEquivHaarChar_pos φ).ne',
      (Metric.measure_closedBall_pos ν (0 : E) one_pos).ne'] at hle
  refine (mulEquivHaarChar_eq_of_groupLieAlgebraMap_eq φ hφ (D.toContinuousLinearEquivOfDetNeZero
    hdet) fun _ ↦ rfl).trans ((addEquivAddHaarChar_eq_normalizedAbsoluteValue_det _).trans ?_)
  exact congrArg (fun T : E →L[K] E ↦
      ((normalizedAbsoluteValue K (LinearMap.det (T : E →ₗ[K] E)) : ℚ≥0) : ℝ≥0))
    (D.coe_toContinuousLinearEquivOfDetNeZero hdet)

/-- **An automorphism of a Lie group over a local field scales Haar measure by the determinant of
its differential.** If the continuous automorphism `φ` is analytic at `1`, then it multiplies
regular left Haar measures by `|det dφ|_K`, for `dφ` the differential of `φ` at `1`. -/
theorem mulEquivHaarChar_eq_normalizedAbsoluteValue_det [MeasurableSpace G] [BorelSpace G]
    (φ : G ≃ₜ* G) (hφ : ContMDiffAt I I ω φ 1) :
    mulEquivHaarChar φ = (normalizedAbsoluteValue K (LinearMap.det
      ((φ : G →* G).groupLieAlgebraMap I I : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) :
        ℝ≥0) := by
  have := FiniteDimensional.of_locallyCompact_manifold G I
  have := isUltrametricDist_of_isValuativeTopology K
  -- replace the norm of the model space by a sup norm, which is ultrametric
  let e : E ≃L[K] (Fin (Module.finrank K E) → K) := .ofFinrankEq (by simp)
  rw [← MonoidHom.det_groupLieAlgebraMap_transContinuousLinearEquiv I (φ : G →* G) e]
  exact mulEquivHaarChar_eq_of_isUltrametricDist φ
    (e.contMDiffAt_transContinuousLinearEquiv_left.2
      (e.contMDiffAt_transContinuousLinearEquiv_right.2 hφ))

variable (I) in
/-- **The modular character of a Lie group over a local field** is the normalized absolute value of
the determinant of the adjoint action: `Δ g = |det Ad g|_K`. -/
theorem modularCharacter_eq_normalizedAbsoluteValue_det_adjoint (g : G) :
    modularCharacter g = (normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) : ℝ≥0) := by
  borelize G
  have hconj (n : ℕ∞ω) [LieGroup I n G] :
      ⇑(ContinuousAut.conj g) = conjDiffeomorph (I := I) (n := n) g := by
    ext x
    simp
  -- `Ad g` is by definition the differential of conjugation by `g`
  have hAd : (ContinuousAut.conj g : G →* G).groupLieAlgebraMap I I =
      adjointContinuousLinearMap (I := I) g := by
    ext v
    rw [adjointContinuousLinearMap_apply, MonoidHom.groupLieAlgebraMap_apply]
    -- both sides are values in the model space `E`, to which the tangent spaces unfold
    exact congrArg (fun f : G → G ↦ (mfderiv I I f 1 : E →L[K] E) v) (hconj 1)
  rw [← mulEquivHaarChar_conj, mulEquivHaarChar_eq_normalizedAbsoluteValue_det (I := I) _
    (hconj ω ▸ (conjDiffeomorph (I := I) (n := ω) g).contMDiff.contMDiffAt), hAd]

variable (I) in
/-- **Right translation of a Haar measure** on a Lie group over a local field: for a regular left
Haar measure `μ`, the image of `μ` under `x ↦ x * g` is `|det Ad g|_K • μ`. -/
theorem map_mul_right_eq_normalizedAbsoluteValue_det_adjoint_smul [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (g : G) :
    μ.map (· * g) = (normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) : ℝ≥0) • μ := by
  rw [map_right_mul_eq_modularCharacter_smul_of_regular,
    modularCharacter_eq_normalizedAbsoluteValue_det_adjoint I]

variable (I) in
/-- **Unimodularity.** A regular left Haar measure on a Lie group over a local field is right
invariant if and only if `|det Ad g|_K = 1` for all `g`. -/
theorem isMulRightInvariant_iff_normalizedAbsoluteValue_det_adjoint_eq_one [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsMulRightInvariant ↔ ∀ g : G, normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) = 1 := by
  rw [← modularCharacter_eq_one_iff_isMulRightInvariant_of_regular μ, DFunLike.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [one_apply, modularCharacter_eq_normalizedAbsoluteValue_det_adjoint I]
  norm_cast

end TauCeti.Lie
