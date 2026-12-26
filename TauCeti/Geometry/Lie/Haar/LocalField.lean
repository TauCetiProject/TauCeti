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
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.NumberTheory.LocalField.Haar.LinearEquiv

/-!
# Haar measure of a Lie group over a nonarchimedean local field

Let `K` be a nonarchimedean local field of any characteristic, with normalized absolute value
`|·|_K` (`TauCeti.normalizedAbsoluteValue K`), and let `G` be an analytic Lie group over `K`
modelled on a finite-dimensional ultrametric space, for instance `K ^ n` with the sup norm.

* An analytic automorphism `φ` of `G` scales left Haar measures by `|det dφ|_K`, where `dφ` is the
  differential of `φ` at `1` (`TauCeti.Lie.mulEquivHaarChar_eq_normalizedAbsoluteValue_det`).
* So the modular character of `G` is `g ↦ |det Ad g|_K`
  (`TauCeti.Lie.modularCharacter_eq_normalizedAbsoluteValue_det_adjoint`): the image of a left
  Haar measure `μ` under right translation by `g` is `|det Ad g|_K • μ`
  (`TauCeti.Lie.map_mul_right_eq_normalizedAbsoluteValue_det_adjoint_smul`).
* So `G` is unimodular if and only if `|det Ad g|_K = 1` for all `g`
  (`TauCeti.Lie.isMulRightInvariant_iff_normalizedAbsoluteValue_det_adjoint_eq_one`).

In the convention of `MeasureTheory.Measure.modularCharacter`, the modular character `Δ` satisfies
`μ (X * g⁻¹) = Δ g * μ X` for a left Haar measure `μ`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.2 and Proposition 3.3.
-/

public section

open MeasureTheory Measure ValuativeRel

open scoped Manifold ContDiff NNReal ENNReal

namespace TauCeti.Lie

variable {K : Type*} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [IsUltrametricDist E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners K E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **An analytic automorphism of a Lie group over a local field scales Haar measure by the
determinant of its differential.** If `φ` and its inverse are analytic at `1`, then `φ` multiplies
left Haar measures by `|det dφ|_K`, for `dφ` the differential of `φ` at `1`. -/
theorem mulEquivHaarChar_eq_normalizedAbsoluteValue_det (φ : G ≃ₜ* G)
    (hφ : ContMDiffAt I I ω φ 1) (hφ' : ContMDiffAt I I ω φ.symm 1) :
    mulEquivHaarChar φ = (normalizedAbsoluteValue K (LinearMap.det
      ((φ : G →* G).groupLieAlgebraMap I I : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) :
        ℝ≥0) := by
  have := FiniteDimensional.proper K E
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := E)
  borelize E
  have hd : MDifferentiableAt I I (φ : G →* G) 1 := hφ.mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt I I (φ.symm : G →* G) 1 := hφ'.mdifferentiableAt (by simp)
  have h₁ : ((φ.symm : G →* G).groupLieAlgebraMap I I).comp
      ((φ : G →* G).groupLieAlgebraMap I I) = .id K (GroupLieAlgebra I G) := by
    rw [← MonoidHom.groupLieAlgebraMap_comp _ _ hd' hd, ← MonoidHom.groupLieAlgebraMap_id]
    congr 1
    ext x
    simp
  have h₂ : ((φ : G →* G).groupLieAlgebraMap I I).comp
      ((φ.symm : G →* G).groupLieAlgebraMap I I) = .id K (GroupLieAlgebra I G) := by
    rw [← MonoidHom.groupLieAlgebraMap_comp _ _ hd hd', ← MonoidHom.groupLieAlgebraMap_id]
    congr 1
    ext x
    simp
  let A : GroupLieAlgebra I G ≃L[K] GroupLieAlgebra I G :=
    .ofContinuousLinearMap ((φ : G →* G).groupLieAlgebraMap I I)
      ((φ.symm : G →* G).groupLieAlgebraMap I I) h₂ h₁
  -- `GroupLieAlgebra I G` is the model space `E` by definition, and the measures live on `E`
  let A' : E ≃L[K] E := A
  exact (mulEquivHaarChar_eq_of_groupLieAlgebraMap_eq φ hφ A' fun _ ↦ rfl).trans
    (addEquivAddHaarChar_eq_normalizedAbsoluteValue_det A')

variable (I) in
/-- **The modular character of a Lie group over a local field** is the normalized absolute value of
the determinant of the adjoint action: `Δ g = |det Ad g|_K`. -/
theorem modularCharacter_eq_normalizedAbsoluteValue_det_adjoint (g : G) :
    modularCharacter g = (normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) : ℝ≥0) := by
  have hconj (h : G) : ⇑(ContinuousAut.conj h) = conjDiffeomorph (I := I) (n := ω) h := by
    ext x
    simp
  rw [← mulEquivHaarChar_conj, mulEquivHaarChar_eq_normalizedAbsoluteValue_det (I := I)]
  · congr 4
    ext v
    rw [adjointContinuousLinearMap_apply, MonoidHom.groupLieAlgebraMap_apply]
    have hg : ⇑(ContinuousAut.conj g : G →* G) = conjDiffeomorph (I := I) (n := 1) g := by
      ext x
      simp
    -- both sides are values in the model space `E`, to which the tangent spaces unfold
    exact congrArg (fun f : G → G ↦ (mfderiv I I f 1 : E →L[K] E) v) hg
  · rw [hconj]
    exact (conjDiffeomorph (I := I) (n := ω) g).contMDiff.contMDiffAt
  · have hsymm : ⇑(ContinuousAut.conj g).symm = conjDiffeomorph (I := I) (n := ω) g⁻¹ := by
      ext x
      simp
    rw [hsymm]
    exact (conjDiffeomorph (I := I) (n := ω) g⁻¹).contMDiff.contMDiffAt

variable (I) in
/-- **Right translation of a Haar measure** on a Lie group over a local field: for a regular left
Haar measure `μ`, the image of `μ` under `x ↦ x * g` is `|det Ad g|_K • μ`. -/
theorem map_mul_right_eq_normalizedAbsoluteValue_det_adjoint_smul (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] (g : G) :
    μ.map (· * g) = (normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) : ℝ≥0) • μ := by
  rw [map_right_mul_eq_modularCharacter_smul_of_regular,
    modularCharacter_eq_normalizedAbsoluteValue_det_adjoint I]

variable (I) in
/-- **Unimodularity.** A regular left Haar measure on a Lie group over a local field is right
invariant if and only if `|det Ad g|_K = 1` for all `g`. -/
theorem isMulRightInvariant_iff_normalizedAbsoluteValue_det_adjoint_eq_one (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsMulRightInvariant ↔ ∀ g : G, normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) = 1 := by
  have h (g : G) : modularCharacter g = 1 ↔ normalizedAbsoluteValue K (LinearMap.det
      (adjointContinuousLinearMap (I := I) g :
        GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) = 1 := by
    rw [modularCharacter_eq_normalizedAbsoluteValue_det_adjoint I]
    norm_cast
  simp only [← h]
  exact ⟨fun _ g ↦ DFunLike.congr_fun (modularCharacter_eq_one_of_isMulRightInvariant μ) g,
    fun h ↦ ⟨fun g ↦ by rw [map_right_mul_eq_modularCharacter_smul_of_regular, h g, one_smul]⟩⟩

end TauCeti.Lie
