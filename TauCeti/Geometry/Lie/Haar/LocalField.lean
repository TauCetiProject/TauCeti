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
import TauCeti.Geometry.Lie.Adjoint.ContinuousAut
import TauCeti.Geometry.Lie.TransContinuousLinearEquiv
import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.Topology.Algebra.ValuativeRel.Norm

/-!
# Haar measure of a Lie group over a nonarchimedean local field

Let `K` be a nonarchimedean local field of any characteristic, with normalized absolute value
`|·|_K` (`TauCeti.normalizedAbsoluteValue K`), and let `G` be a locally compact analytic Lie group
over `K`. Its model space is then finite-dimensional.

* Let `f : G → G` with `f 1 = 1` be analytic at `1`, with invertible differential `D` there. Then
  `1` has arbitrarily small compact neighbourhoods whose left Haar measure `f` multiplies by
  `|det D|_K`
  (`TauCeti.Lie.exists_isCompact_measure_image_eq_normalizedAbsoluteValue_det_mul`).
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

open MeasureTheory Measure Set Topology ValuativeRel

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

omit [IsTopologicalGroup G] in
/-- **An analytic map scales Haar measure near `1` by the determinant of its differential.** Let `G`
be a Lie group over a local field and let `f : G → G` be analytic at `1`, with `f 1 = 1` and with
invertible differential `D` at `1`. Then `1` has arbitrarily small compact neighbourhoods `V` on
which `f` is injective, whose images are neighbourhoods of `1`, and whose left Haar measure `f`
multiplies by `|det D|_K`. -/
theorem exists_isCompact_measure_image_eq_normalizedAbsoluteValue_det_mul [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {f : G → G} (hf : ContMDiffAt I I ω f 1)
    (hf₁ : f 1 = 1) {D : GroupLieAlgebra I G →L[K] GroupLieAlgebra I G}
    (hD : HasMFDerivAt I I f 1 D)
    (hdet : LinearMap.det (D : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G) ≠ 0)
    {W : Set G} (hW : W ∈ 𝓝 1) :
    ∃ V ⊆ W, V ∈ 𝓝 1 ∧ IsCompact V ∧ InjOn f V ∧ f '' V ∈ 𝓝 1 ∧
      μ (f '' V) = ((normalizedAbsoluteValue K (LinearMap.det
        (D : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) : ℝ≥0) : ℝ≥0∞) * μ V := by
  have := FiniteDimensional.of_locallyCompact_manifold G I
  have := isUltrametricDist_of_isValuativeTopology K
  -- replace the norm of the model space by a sup norm, which is ultrametric
  let e : E ≃L[K] (Fin (Module.finrank K E) → K) := .ofFinrankEq (by simp)
  have := FiniteDimensional.proper K (Fin (Module.finrank K E) → K)
  borelize (Fin (Module.finrank K E) → K)
  -- the Lie algebra is the model space by definition
  let D' : E →L[K] E := D
  let A : E ≃L[K] E := D'.toContinuousLinearEquivOfDetNeZero hdet
  have hA : (A : E →L[K] E) = D' := D'.coe_toContinuousLinearEquivOfDetNeZero hdet
  let B := (e.symm.trans A).trans e
  have hB : HasMFDerivAt (I.transContinuousLinearEquiv e) (I.transContinuousLinearEquiv e) f 1
      (B : (Fin (Module.finrank K E) → K) →L[K] (Fin (Module.finrank K E) → K)) := by
    have h := ((I.mdifferentiableAt_transContinuousLinearEquiv_iff I e e).2
      hD.mdifferentiableAt).hasMFDerivAt
    rw [I.mfderiv_transContinuousLinearEquiv I e e, hD.mfderiv] at h
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    -- the casts between tangent spaces and model spaces are the identity by definition
    exact congrArg (fun T : E →L[K] E ↦ e (T (e.symm v))) hA.symm
  have hdetB : LinearMap.det
      (B : (Fin (Module.finrank K E) → K) →ₗ[K] (Fin (Module.finrank K E) → K)) =
      LinearMap.det (D' : E →ₗ[K] E) :=
    LinearMap.det_eq_of_comp_eq e.symm.toLinearEquiv <| LinearMap.ext fun v ↦ by simp [B, ← hA]
  obtain ⟨V, hVW, hV, hVc, hinj, himage, h⟩ :=
    exists_isCompact_measure_image_eq_addEquivAddHaarChar_mul μ
      (e.contMDiffAt_transContinuousLinearEquiv_left.2
        (e.contMDiffAt_transContinuousLinearEquiv_right.2 hf)) hf₁ B hB hW
  refine ⟨V, hVW, hV, hVc, hinj, himage, h.trans ?_⟩
  rw [addEquivAddHaarChar_eq_normalizedAbsoluteValue_det]
  exact congrArg (fun d : K ↦ ((normalizedAbsoluteValue K d : ℝ≥0) : ℝ≥0∞) * μ V) hdetB

variable (I) in
/-- **The modular character of a Lie group over a local field** is the normalized absolute value of
the determinant of the adjoint action: `Δ g = |det Ad g|_K`. -/
theorem modularCharacter_eq_normalizedAbsoluteValue_det_adjoint (g : G) :
    modularCharacter g = (normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) : ℝ≥0) := by
  borelize G
  have hconj : ⇑(ContinuousAut.conj g) = conjDiffeomorph (I := I) (n := ω) g := by
    ext x
    simp
  rw [← mulEquivHaarChar_conj, mulEquivHaarChar_eq_normalizedAbsoluteValue_det (I := I) _
    (hconj ▸ (conjDiffeomorph (I := I) (n := ω) g).contMDiff.contMDiffAt),
    groupLieAlgebraMap_continuousAutConj]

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
