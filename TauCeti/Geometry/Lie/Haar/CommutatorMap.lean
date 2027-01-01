/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import TauCeti.Geometry.Lie.Haar.LocalField
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.MeasureTheory.Group.CommutatorMap
import TauCeti.MeasureTheory.Group.Contracting
import TauCeti.Topology.Algebra.Group.ContinuousAut.CommutatorMap

/-!
# The commutator map of an endomorphism of a contracted Lie group

Let `φ` be an endomorphism of a Lie group `G`, differentiable at `1` with differential `dφ`. The
commutator map `g ↦ g / φ g` has differential `1 - dφ` at `1`
(`MonoidHom.hasMFDerivAt_commutatorMap`).

Let `G` be a Lie group over a nonarchimedean local field `K` and suppose that the iterates of a
continuous automorphism commuting with `φ` contract every element of `G` to `1`. If `φ` is
analytic at `1` and `det (1 - dφ) ≠ 0`, then the commutator map is a homeomorphism of `G`
(`TauCeti.Lie.isHomeomorph_commutatorMap_of_tendsto_iterate`), and it multiplies Haar measure by
`|det (1 - dφ)|_K` (`TauCeti.Lie.map_commutatorMap_eq_smul_of_tendsto_iterate`).

For the unipotent radical `G` of a parabolic subgroup, contracted by a cocharacter, and conjugation
`φ` by an element of the Levi subgroup, this is the change of variables in the descent of orbital
integrals; see `TauCeti.NumberTheory.LocalField.Haar.UnipotentOrbitalIntegral`.

## References

* Harish-Chandra, *Harmonic analysis on reductive `p`-adic groups*, Lecture Notes in Mathematics
  162, Springer (1970), for the descent of orbital integrals.
-/

public section

open Filter Function MeasureTheory Measure MonoidHom Topology

open scoped Manifold ContDiff NNReal ENNReal

namespace MonoidHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- **The differential of the commutator map.** If the endomorphism `φ` of a Lie group is
differentiable at `1`, then `g ↦ g / φ g` has differential `1 - dφ` at `1`. -/
theorem hasMFDerivAt_commutatorMap [LieGroup I 1 G] {φ : G →* G} (hφ : MDifferentiableAt I I φ 1) :
    HasMFDerivAt I I (commutatorMap φ) 1
      (ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) - φ.groupLieAlgebraMap I I) := by
  have hinv (g : G) (hg : g = 1) : HasMFDerivAt I I (fun g : G ↦ g⁻¹) g
      (mfderiv I I (fun g : G ↦ g⁻¹) 1 : E →L[𝕜] E) := by
    subst hg
    exact ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hmul (p : G × G) (hp : p = (1, 1)) : HasMFDerivAt (I.prod I) I
      (fun p : G × G ↦ p.1 * p.2) p
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1) : E × E →L[𝕜] E) := by
    subst hp
    exact ((contMDiff_mul I 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hφinv := (hinv (φ 1) (map_one φ)).comp 1 hφ.hasMFDerivAt
  have h := (hmul (_root_.id 1, (φ 1)⁻¹) (by simp)).comp (f := fun g : G ↦ (_root_.id g, (φ g)⁻¹)) 1
    ((hasMFDerivAt_id (I := I) (1 : G)).prodMk hφinv)
  refine (h.congr_of_eventuallyEq (.of_forall fun g ↦ div_eq_mul_inv g (φ g))).congr_mfderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  refine (mfderiv_mul_apply_one v _).trans ?_
  have hv : mfderiv I I (fun g : G ↦ g⁻¹) 1 (φ.groupLieAlgebraMap I I v) =
      -φ.groupLieAlgebraMap I I v := GroupLieAlgebra.mfderiv_inv_one_apply _
  rw [groupLieAlgebraMap_apply] at hv
  exact (congrArg (v + ·) hv).trans
    ((sub_eq_add_neg v _).symm.trans (congrArg (v - ·) (φ.groupLieAlgebraMap_apply I v).symm))

end MonoidHom

namespace TauCeti.Lie

variable {K : Type*} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners K E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]
  [LocallyCompactSpace G] {φ : G →* G} {D : G ≃ₜ* G}

/-- If `1 - dφ` is invertible, then the commutator map of `φ` is injective on arbitrarily small
compact neighbourhoods `V` of `1`, maps them onto neighbourhoods of `1`, and multiplies their left
Haar measure by `|det (1 - dφ)|_K`. -/
private theorem exists_measure_image_commutatorMap_eq_mul [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hφ : ContMDiffAt I I ω φ 1)
    (hdet : LinearMap.det (1 - (φ.groupLieAlgebraMap I I :
      GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) ≠ 0) {W : Set G} (hW : W ∈ 𝓝 1) :
    ∃ V ⊆ W, V ∈ 𝓝 1 ∧ IsCompact V ∧ Set.InjOn (commutatorMap φ) V ∧
      commutatorMap φ '' V ∈ 𝓝 1 ∧
      μ (commutatorMap φ '' V) = ((normalizedAbsoluteValue K (LinearMap.det
        (1 - (φ.groupLieAlgebraMap I I : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G))) :
          ℝ≥0) : ℝ≥0∞) * μ V := by
  have : LieGroup I 1 G := LieGroup.of_le (n := ω) le_top
  have hf : ContMDiffAt I I ω (commutatorMap φ) 1 := contMDiffAt_id.div hφ
  exact exists_isCompact_measure_image_eq_normalizedAbsoluteValue_det_mul μ hf (by simp)
    (MonoidHom.hasMFDerivAt_commutatorMap (hφ.mdifferentiableAt (by simp))) hdet hW

section

variable (hφ : ContMDiffAt I I ω φ 1)
  (hD : ∀ g, Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1)) (hφD : Function.Commute φ D)
  (hdet : LinearMap.det (1 - (φ.groupLieAlgebraMap I I :
    GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) ≠ 0)

include hφ hD hφD hdet

/-- **The commutator map of an endomorphism of a contracted Lie group is a homeomorphism** if
`det (1 - dφ) ≠ 0`. Here `G` is a Lie group over a local field, `φ` is analytic at `1`, and the
iterates of an automorphism commuting with `φ` contract every element to `1`. -/
theorem isHomeomorph_commutatorMap_of_tendsto_iterate : IsHomeomorph (commutatorMap φ) := by
  have := topologicalGroup_of_lieGroup I ω (G := G)
  borelize G
  obtain ⟨V, -, hV, -, hinj, -⟩ :=
    exists_measure_image_commutatorMap_eq_mul haar hφ hdet univ_mem
  refine MonoidHom.isHomeomorph_commutatorMap_of_tendsto_iterate
    (continuous_of_continuousAt_one φ hφ.continuousAt) (D := D.toMulEquiv) hD hφD hV hinj
    fun W hW ↦ ?_
  obtain ⟨V', hV', -, -, -, h, -⟩ := exists_measure_image_commutatorMap_eq_mul haar hφ hdet hW
  exact mem_of_superset h (Set.image_subset_iff.2 hV')

/-- **The commutator map of an endomorphism of a contracted Lie group scales Haar measure by
`|det (1 - dφ)|`.** In the situation of
`TauCeti.Lie.isHomeomorph_commutatorMap_of_tendsto_iterate`, the image of a regular Haar measure `μ`
under `g ↦ g / φ g` is `|det (1 - dφ)|_K⁻¹ • μ`. -/
theorem map_commutatorMap_eq_smul_of_tendsto_iterate [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    μ.map (commutatorMap φ) = ((normalizedAbsoluteValue K (LinearMap.det
      (1 - (φ.groupLieAlgebraMap I I : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G))) :
        ℝ≥0) : ℝ≥0∞)⁻¹ • μ := by
  have := topologicalGroup_of_lieGroup I ω (G := G)
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_tendsto_iterate_symm μ (D := D.symm) hD
  obtain ⟨V, -, hV, hVc, -, -, h⟩ := exists_measure_image_commutatorMap_eq_mul μ hφ hdet univ_mem
  exact map_commutatorMap_eq_inv_smul μ
    (isHomeomorph_commutatorMap_of_tendsto_iterate hφ hD hφD hdet)
    (measure_pos_of_mem_nhds μ hV).ne' hVc.measure_lt_top.ne h

end

end TauCeti.Lie
