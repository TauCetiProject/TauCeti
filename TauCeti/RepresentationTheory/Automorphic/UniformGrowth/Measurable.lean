/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Height
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.Basic

/-!
# Functions of uniform moderate growth as measurable functions of moderate growth

Let `G` be a real Lie group, `D` a topological group, for instance the archimedean and the finite
adelic points of a reductive group, and `H` a height on `G × D`. Smooth functions of finite level on
`G × D` are continuous, hence measurable if the open sets are, and a function of uniform moderate
growth has moderate growth. This file defines the resulting linear maps to the space
`TauCeti.GroupHeight.moderateGrowthSubmodule` of measurable functions of moderate growth, on which
integral operators are defined.

## Main definitions

* `TauCeti.UniformGrowthStage.toModerateGrowth`: an element of a stage as a measurable function of
  moderate growth.
* `TauCeti.UniformModerateGrowth.toModerateGrowth`: the same for the space of all functions of
  uniform moderate growth.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8, p. 18.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul D D]
  [MeasurableSpace (G × D)] [OpensMeasurableSpace (G × D)]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A function of uniform moderate growth is a measurable function of moderate growth. -/
theorem adelicSmoothFunctions.val_mem_moderateGrowthSubmodule_of_mem_uniformModerateGrowth
    (ν : Measure (G × D)) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformModerateGrowth I H Γ) :
    f.val ∈ H.moderateGrowthSubmodule ℂ ℂ ν :=
  GroupHeight.mem_moderateGrowthSubmodule.2
    ⟨(adelicSmoothFunctions.continuous f).aestronglyMeasurable, by
      simpa using hasModerateGrowth_representation_of_mem_uniformModerateGrowth H.one_le hf 1⟩

namespace UniformGrowthStage

variable {J : Subgroup D} {N : ℝ} (ν : Measure (G × D))

variable (I H Γ J N) in
/-- The measurable function of moderate growth underlying an element of a stage. -/
def toModerateGrowth : UniformGrowthStage I H Γ J N →ₗ[ℂ] H.moderateGrowthSubmodule ℂ ℂ ν :=
  LinearMap.codRestrict _ ((adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ toSmooth I H Γ J N)
    fun f ↦ val_mem_moderateGrowthSubmodule_of_mem_uniformModerateGrowth ν
      (uniformGrowthStage_le_uniformModerateGrowth (toSmooth_mem f))

@[simp]
theorem coe_toModerateGrowth (f : UniformGrowthStage I H Γ J N) :
    (toModerateGrowth I H Γ J N ν f).val = (toSmooth I H Γ J N f).val :=
  (rfl)

end UniformGrowthStage

namespace UniformModerateGrowth

variable (ν : Measure (G × D))

variable (I H Γ) in
/-- The measurable function of moderate growth underlying a function of uniform moderate growth. -/
def toModerateGrowth : UniformModerateGrowth I H Γ →ₗ[ℂ] H.moderateGrowthSubmodule ℂ ℂ ν :=
  LinearMap.codRestrict _ ((adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ toSmooth I H Γ)
    fun f ↦ val_mem_moderateGrowthSubmodule_of_mem_uniformModerateGrowth ν (toSmooth_mem f)

@[simp]
theorem coe_toModerateGrowth (f : UniformModerateGrowth I H Γ) :
    (toModerateGrowth I H Γ ν f).val = (toSmooth I H Γ f).val :=
  (rfl)

/-- The inclusion of a stage does not change the underlying measurable function of moderate
growth. -/
@[simp]
theorem toModerateGrowth_ofStage {J : OpenSubgroup D} {N : ℝ}
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    toModerateGrowth I H Γ ν (ofStage I H Γ J N f) =
      UniformGrowthStage.toModerateGrowth I H Γ J.toSubgroup N ν f :=
  Subtype.ext <| by
    rw [coe_toModerateGrowth, toSmooth_ofStage, UniformGrowthStage.coe_toModerateGrowth]

end UniformModerateGrowth

end TauCeti
