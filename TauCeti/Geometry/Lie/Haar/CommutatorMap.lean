/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import TauCeti.Geometry.Lie.Haar.LocalField
import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.MeasureTheory.Group.CommutatorMap
import TauCeti.MeasureTheory.Group.Contracting
import TauCeti.Topology.Algebra.Group.Commutator.Map
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# The commutator map of an endomorphism of a contracted Lie group

Let `φ` be an endomorphism of a Lie group `G`, differentiable at `1` with differential `dφ`. The
commutator map `g ↦ g / φ g` has differential `1 - dφ` at `1`
(`MonoidHom.hasMFDerivAt_commutatorMap_one`).

Let `G` be a locally compact Lie group over a nonarchimedean local field `K` and suppose that the
iterates of an automorphism commuting with `φ` contract every element of `G` to `1`. If `φ` is
analytic at `1` and `det (1 - dφ) ≠ 0`, then the commutator map is a homeomorphism of `G`
(`TauCeti.Lie.isHomeomorph_commutatorMap_of_tendsto_iterate`). If moreover the contracting
automorphism and its inverse are continuous, then the map multiplies Haar measure by
`|det (1 - dφ)|_K` (`TauCeti.Lie.map_commutatorMap_eq_inv_smul_of_tendsto_iterate`).

For the unipotent radical `G` of a parabolic subgroup, contracted by a cocharacter, and conjugation
`φ` by an element of the Levi subgroup, this is the change of variables in the descent of orbital
integrals; see `TauCeti.NumberTheory.LocalField.Haar.Unipotent.OrbitalIntegral`.

## References

* Harish-Chandra, *Harmonic analysis on reductive `p`-adic groups*, Lecture Notes in Mathematics
  162, Springer (1970), for the descent of orbital integrals.
-/

public section

open Filter Function MeasureTheory Measure MonoidHom Topology

open scoped Manifold ContDiff NNReal ENNReal

namespace TauCeti.Lie

variable {K : Type*} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners K E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]
  [LocallyCompactSpace G] {φ : G →* G}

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
  have hf : ContMDiffAt I I ω (commutatorMap φ) 1 :=
    (contMDiffAt_id.div hφ).congr_of_eventuallyEq (.of_forall fun g ↦ by simp)
  rw [Module.End.one_eq_id, ← ContinuousLinearMap.coe_id, ← ContinuousLinearMap.toLinearMap_sub]
    at hdet ⊢
  exact exists_isCompact_measure_image_eq_normalizedAbsoluteValue_det_mul μ hf (by simp)
    (MonoidHom.hasMFDerivAt_commutatorMap_one (hφ.mdifferentiableAt (by simp))) hdet hW

section

variable (hφ : ContMDiffAt I I ω φ 1)
  (hdet : LinearMap.det (1 - (φ.groupLieAlgebraMap I I :
    GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G)) ≠ 0)

include hφ hdet

/-- **The commutator map of an endomorphism of a contracted Lie group is a homeomorphism** if
`det (1 - dφ) ≠ 0`. Here `G` is a locally compact Lie group over a local field, `φ` is analytic at
`1`, and the iterates of an automorphism commuting with `φ` contract every element to `1`. -/
theorem isHomeomorph_commutatorMap_of_tendsto_iterate {D : G ≃* G}
    (hD : ∀ g, Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1)) (hφD : Function.Commute φ D) :
    IsHomeomorph (commutatorMap φ) := by
  have := topologicalGroup_of_lieGroup I ω (G := G)
  borelize G
  obtain ⟨V, -, hV, -, hinj, -⟩ :=
    exists_measure_image_commutatorMap_eq_mul haar hφ hdet univ_mem
  refine MonoidHom.isHomeomorph_commutatorMap_of_tendsto_iterate
    (continuous_of_continuousAt_one φ hφ.continuousAt) hD hφD hV hinj
    fun W hW ↦ ?_
  obtain ⟨V', hV', -, -, -, h, -⟩ := exists_measure_image_commutatorMap_eq_mul haar hφ hdet hW
  exact mem_of_superset h (Set.image_subset_iff.2 hV')

/-- **The commutator map of an endomorphism of a contracted Lie group scales Haar measure by
`|det (1 - dφ)|`.** In the situation of
`TauCeti.Lie.isHomeomorph_commutatorMap_of_tendsto_iterate`, and if the contracting automorphism and
its inverse are continuous, the image of a Haar measure `μ` under `g ↦ g / φ g` is
`|det (1 - dφ)|_K⁻¹ • μ`. -/
theorem map_commutatorMap_eq_inv_smul_of_tendsto_iterate {D : G ≃ₜ* G}
    (hD : ∀ g, Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1)) (hφD : Function.Commute φ D)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    μ.map (commutatorMap φ) = ((normalizedAbsoluteValue K (LinearMap.det
      (1 - (φ.groupLieAlgebraMap I I : GroupLieAlgebra I G →ₗ[K] GroupLieAlgebra I G))) :
        ℝ≥0) : ℝ≥0∞)⁻¹ • μ := by
  have := topologicalGroup_of_lieGroup I ω (G := G)
  have : μ.IsMulRightInvariant :=
    isMulRightInvariant_of_tendsto_iterate_symm μ (D := D.symm) (by simpa using hD)
  -- the contraction makes `G` second countable, so that `μ` is regular
  have : SigmaCompactSpace G :=
    D.symm.toHomeomorph.sigmaCompactSpace_of_tendsto_iterate_symm (x := 1) (by simpa using hD)
  have := FiniteDimensional.of_locallyCompact_manifold G I
  have := FiniteDimensional.proper K E
  have : SecondCountableTopology H := I.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  obtain ⟨V, -, hV, hVc, -, -, h⟩ := exists_measure_image_commutatorMap_eq_mul μ hφ hdet univ_mem
  exact map_commutatorMap_eq_inv_smul μ
    (isHomeomorph_commutatorMap_of_tendsto_iterate hφ hdet (D := D.toMulEquiv)
      (by simpa using hD) (by simpa using hφD))
    (measure_pos_of_mem_nhds μ hV).ne' hVc.measure_lt_top.ne h

end

end TauCeti.Lie
