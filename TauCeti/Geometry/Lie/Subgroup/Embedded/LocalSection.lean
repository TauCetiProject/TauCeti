/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice

/-!
# Local sections of `G → G ⧸ K` for an embedded Lie subgroup

Let `K` be an embedded Lie subgroup of a real Lie group `G` modelled on a Banach space. The
differential at `1` of the inclusion of `K` has a continuous left inverse
(`TauCeti.Lie.EmbeddedLieSubgroupData.hasLeftInverse_groupLieAlgebraMap_subtype`), so the Lie
algebra `𝔨` of `K` has a closed complement `𝔪` in `𝔤`. A map `χ : 𝔪 → G` through `1` whose
differential at `0` is the inclusion of `𝔪` is then a local section of `G → G ⧸ K` near the identity
coset: `(k, m) ↦ k * χ m` is a local diffeomorphism at `(1, 0)`, by the inverse function theorem
for the action of `K` on `G` by left multiplication, at whose point `1` the isotropy algebra is
trivial and the orbit tangent space is `𝔨`. The homogeneous space `G ⧸ K` itself is not needed.
The chart slice `m ↦ φ⁻¹ (φ 1 + m)` of `G` along `𝔪`, for the extended chart `φ` at `1`, is such a
map `χ`.

## Main results

* `TauCeti.Lie.EmbeddedLieSubgroupData.isLocalDiffeomorphAt_mul_of_isCompl`: for a closed
  complement `𝔪` of the Lie algebra of `K`, and `χ : 𝔪 → G` through `1` with differential the
  inclusion, the map `(k, m) ↦ k * χ m` is a local diffeomorphism at `(1, 0)`.
* `TauCeti.Lie.EmbeddedLieSubgroupData.exists_isCompl_mul_mem_nhds_one`: such a closed complement
  and local section exist for every embedded Lie subgroup of a Banach Lie group.
-/

public section

open Filter Function Set Manifold
open scoped Topology ContDiff

namespace TauCeti.Lie.EmbeddedLieSubgroupData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Local sections of `G → G ⧸ K`.** Let `K` be an embedded Lie subgroup of a Banach Lie group
`G`, let `𝔪` be a closed complement of the Lie algebra `𝔨` of `K` in `𝔤`, and let `χ : 𝔪 → G` be
smooth near `0` with `χ 0 = 1` and differential at `0` the inclusion of `𝔪`. Then
`(k, m) ↦ k * χ m` is a local diffeomorphism at `(1, 0)`; in particular, the products `k * χ m`
with `m` near `0` cover a neighbourhood of `1`. -/
theorem isLocalDiffeomorphAt_mul_of_isCompl (d : EmbeddedLieSubgroupData I K F)
    {𝔪 : Submodule ℝ E} [CompleteSpace 𝔪]
    (h𝔪 : let _ := d.chartedSpace
      IsCompl (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range
        (𝔪 : Submodule ℝ (GroupLieAlgebra I G)))
    {χ : 𝔪 → G} {t : Set 𝔪} (hχ : ContMDiffOn 𝓘(ℝ, 𝔪) I ∞ χ t) (ht : IsOpen t)
    (h0t : (0 : 𝔪) ∈ t) (hχ0 : χ 0 = 1) (hdχ : HasMFDerivAt 𝓘(ℝ, 𝔪) I χ 0 𝔪.subtypeL) :
    let _ := d.chartedSpace
    IsLocalDiffeomorphAt (𝓘(ℝ, F).prod 𝓘(ℝ, 𝔪)) I ∞ (fun p : K × 𝔪 ↦ (p.1 : G) * χ p.2)
      (1, 0) := by
  let _ := d.chartedSpace
  dsimp only at h𝔪 ⊢
  have : LieGroup 𝓘(ℝ, F) ∞ K := d.lieGroup
  have : ContMDiffSMul I I ∞ G G := ⟨contMDiff_mul I ∞⟩
  have : ContMDiffSMul 𝓘(ℝ, F) I ∞ K G := d.contMDiffSMul
  /- The differential `D : 𝔨 → 𝔤` of the inclusion of `K`, a map of the model spaces as the tangent
  Lie algebras are the model spaces by definition, has a continuous left inverse. So it is
  injective, and `F` is complete as `D` is a linear homeomorphism onto its closed range. -/
  let D : F →L[ℝ] E := K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have himm : D.HasLeftInverse := d.hasLeftInverse_groupLieAlgebraMap_subtype
  have hDinj : Injective D := himm.injective
  have : CompleteSpace F := (completeSpace_iff_isComplete_range (IsUniformInducing.of_comp
    D.uniformContinuous himm.leftInverse.uniformContinuous
    (by rw [himm.leftInverse_leftInverse.comp_eq_id]; exact IsUniformInducing.id))).2
    himm.isClosed_range.isComplete
  -- `h𝔪` read in the model space `E`, which is `GroupLieAlgebra I G` by definition.
  have h𝔪E : IsCompl (D : F →ₗ[ℝ] E).range 𝔪 := h𝔪
  -- The fundamental vector fields of `K` acting on `G` are given at `1` by `D`.
  have hfund (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) K I G) κ (1 : G) = D κ := by
    rw [InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]
    have h : (fun k : K ↦ k • (1 : G)) = fun k : K ↦ (k : G) :=
      funext fun k ↦ by rw [Subgroup.smul_def, smul_eq_mul, mul_one]
    rw [h]
    exact (K.subtype.groupLieAlgebraMap_apply 𝓘(ℝ, F) κ).symm
  have hbot : (InfinitesimalAction.fundamental 𝓘(ℝ, F) K I G).isotropy (1 : G) = ⊥ := by
    refine (LieSubalgebra.eq_bot_iff _).2 fun κ hκ ↦ ?_
    rw [InfinitesimalAction.mem_isotropy_iff, hfund] at hκ
    exact hDinj (hκ.trans (map_zero D).symm)
  have horbit : (InfinitesimalAction.fundamental 𝓘(ℝ, F) K I G).orbitTangent (1 : G) =
      (D : F →ₗ[ℝ] E).range := by
    ext v
    rw [InfinitesimalAction.mem_orbitTangent_iff]
    constructor
    · rintro ⟨κ, rfl⟩
      exact (LinearMap.mem_range (f := (D : F →ₗ[ℝ] E))).2 ⟨κ, (hfund κ).symm⟩
    · intro hv
      obtain ⟨κ, hκ⟩ := (LinearMap.mem_range (f := (D : F →ₗ[ℝ] E))).1 hv
      exact ⟨κ, (hfund κ).trans hκ⟩
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, 𝔪) I χ 0).toLinearMap = 𝔪 := by
    rw [hdχ.mfderiv]
    exact 𝔪.range_subtype
  refine (isLocalDiffeomorphAt_smul_slice_iff (G := K) (M := G) hχ ht h0t).2 ⟨?_, ?_, ?_⟩
  · rw [hχ0]
    exact hbot
  · rw [hdχ.mfderiv]
    exact 𝔪.injective_subtype
  · rw [hrange, hχ0, horbit]
    exact h𝔪E

/-- **Local sections of `G → G ⧸ K` exist.** Let `K` be an embedded Lie subgroup of a Banach Lie
group `G`. Then the Lie algebra of `K` has a closed complement `𝔪` in `𝔤`, and there is a map
`χ : 𝔪 → G`, smooth on an open neighbourhood `t` of `0`, with `χ 0 = 1` and differential at `0`
the inclusion of `𝔪`, such that for every neighbourhood `O` of `0` the products `k * χ m` with
`k ∈ K` and `m ∈ O` form a neighbourhood of `1`. The map `χ` is the chart slice
`m ↦ φ⁻¹ (φ 1 + m)` for the extended chart `φ` of `G` at `1`. -/
theorem exists_isCompl_mul_mem_nhds_one [I.Boundaryless] (d : EmbeddedLieSubgroupData I K F) :
    ∃ (𝔪 : Submodule ℝ E) (χ : 𝔪 → G) (t : Set 𝔪), IsClosed (𝔪 : Set E) ∧
      (let _ := d.chartedSpace; IsCompl (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range
        (𝔪 : Submodule ℝ (GroupLieAlgebra I G))) ∧
      IsOpen t ∧ (0 : 𝔪) ∈ t ∧ ContMDiffOn 𝓘(ℝ, 𝔪) I ∞ χ t ∧ χ 0 = 1 ∧
      HasMFDerivAt 𝓘(ℝ, 𝔪) I χ 0 𝔪.subtypeL ∧
      ∀ O ∈ 𝓝 (0 : 𝔪), {g : G | ∃ k : K, ∃ m ∈ O, g = k * χ m} ∈ 𝓝 (1 : G) := by
  let _ := d.chartedSpace
  /- The differential `D` of the inclusion of `K` at `1`, as a map of model spaces, has a continuous
  left inverse; its kernel `𝔪` is a closed complement of `𝔨`. -/
  let D : F →L[ℝ] E := K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have himm : D.HasLeftInverse := d.hasLeftInverse_groupLieAlgebraMap_subtype
  let 𝔪 : Submodule ℝ E := himm.complement
  have h𝔪 : IsCompl (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range
      (𝔪 : Submodule ℝ (GroupLieAlgebra I G)) :=
    himm.isCompl_complement
  have h𝔪c : IsClosed (𝔪 : Set E) := himm.isClosed_complement
  have : CompleteSpace 𝔪 := h𝔪c.completeSpace_coe
  -- The chart slice `χ` of `G` at `1` along `𝔪`.
  let χ : 𝔪 → G := fun m ↦ (extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1 + 𝔪.subtypeL m)
  set t : Set 𝔪 := {m | extChartAt I (1 : G) 1 + 𝔪.subtypeL m ∈ (extChartAt I (1 : G)).target}
  have ht : IsOpen t := isOpen_setOf_extChartAt_add_mem_target 1 𝔪.subtypeL
  have h0t : (0 : 𝔪) ∈ t := zero_mem_setOf_extChartAt_add_mem_target 1 𝔪.subtypeL
  have hχ : ContMDiffOn 𝓘(ℝ, 𝔪) I ∞ χ t := contMDiffOn_extChartAt_symm_add 1 𝔪.subtypeL
  have hχ0 : χ 0 = 1 := by simp [χ]
  have hdχ : HasMFDerivAt 𝓘(ℝ, 𝔪) I χ 0 𝔪.subtypeL :=
    hasMFDerivAt_extChartAt_symm_add 1 𝔪.subtypeL
  refine ⟨𝔪, χ, t, h𝔪c, h𝔪, ht, h0t, hχ, hχ0, hdχ, fun O hO ↦ ?_⟩
  -- `(k, m) ↦ k * χ m` is a local diffeomorphism at `(1, 0)`, so it is open there.
  have hloc := d.isLocalDiffeomorphAt_mul_of_isCompl h𝔪 hχ ht h0t hχ0 hdχ
  dsimp only at hloc
  obtain ⟨Φ, hsrc, -, hΦ⟩ := hloc.exists_partialDiffeomorph_eqOn isOpen_univ (mem_univ _)
  have himg := Φ.toOpenPartialHomeomorph.image_mem_nhds hsrc
    (inter_mem (Φ.open_source.mem_nhds hsrc) (prod_mem_nhds univ_mem hO))
  have h1 : Φ.toOpenPartialHomeomorph (1, 0) = (1 : G) := by
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, ← hΦ hsrc]
    simp [hχ0]
  rw [h1] at himg
  refine mem_of_superset himg ?_
  rintro _ ⟨⟨k, m⟩, ⟨hp, -, hm⟩, rfl⟩
  exact ⟨k, m, hm, (hΦ hp).symm⟩

end TauCeti.Lie.EmbeddedLieSubgroupData
