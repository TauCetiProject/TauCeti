/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.FinalTopology
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Cuspidal
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.Operations

/-!
# Constant terms and cuspidal functions in the space of functions of uniform moderate growth

Let `G` be the archimedean group, `D` the group of finite adelic points, `H` a height on `G × D` and
`Γ` a subgroup of `G × D`, for instance the rational points of a reductive group. The space
`UniformModerateGrowth I H Γ` of left `Γ`-invariant functions of uniform moderate growth is the
union of its stages of fixed level and exponent, with the locally convex final topology.

Let `N` be a locally compact, second countable Hausdorff subgroup of `G × D` such that `Γ ∩ N` is
discrete and cocompact in `N`, for instance the adelic points of the unipotent radical of a
parabolic subgroup. The constant term along `N` is the integral of left translates over the compact
quotient of `N` by `Γ ∩ N`. This file glues the constant terms of the stages to a continuous linear
map on the whole space. Its values are left invariant under `N` and under the elements of `Γ`
normalising `N`.

The functions whose constant terms vanish along every member of a family of subgroups `N i`, each
satisfying the conditions on `N`, are the *cuspidal* functions. They form a closed subspace, which
is stable under right translation by `G × D`, the enveloping algebra and the finite Hecke operators.

## Main definitions

* `TauCeti.UniformModerateGrowth.constantTerm I H Γ N`: the constant term along `N`.
* `TauCeti.UniformModerateGrowth.cuspidal I H Γ N`: the cuspidal functions for the family `N`.

## Main results

* `TauCeti.UniformModerateGrowth.constantTerm_representation`,
  `TauCeti.UniformModerateGrowth.constantTerm_contRepresentation`,
  `TauCeti.UniformModerateGrowth.constantTerm_finiteHecke`: the constant term commutes with the
  operators.
* `TauCeti.UniformModerateGrowth.isClosed_cuspidal`: the cuspidal functions form a closed subspace.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.10, p. 19.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
-/

public section

noncomputable section

open LocallyConstant
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.UniformModerateGrowth

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {H H' : GroupHeight (G × D)} {Γ : Subgroup (G × D)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The constant term -/

section ConstantTerm

variable {N : Subgroup (G × D)} [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

variable (I H Γ N) in
/-- **The constant term along `N`** as a continuous linear map on the functions of uniform moderate
growth, for a subgroup `N` in which `Γ ∩ N` is discrete and cocompact. Its values are left invariant
under `N` and under the elements of `Γ` normalising `N`. -/
def constantTerm : UniformModerateGrowth I H Γ →L[ℂ]
    UniformModerateGrowth I H (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) :=
  codRestrictL (adelicSmoothFunctions.constantTerm I Γ N ∘ₗ toLeftInvariant I H Γ) fun J r ↦
    ⟨J, r, UniformGrowthStage.constantTerm I H Γ N J.toSubgroup r, fun f ↦ by
      rw [UniformGrowthStage.toSmooth_constantTerm, LinearMap.comp_apply]
      exact congrArg _ (Subtype.ext (by simp))⟩

@[simp]
theorem toSmooth_constantTerm (f : UniformModerateGrowth I H Γ) :
    toSmooth I H _ (constantTerm I H Γ N f) =
      adelicSmoothFunctions.constantTerm I Γ N (toLeftInvariant I H Γ f) := by
  simp [constantTerm]

/-- On the stages the constant term is the constant term of the stages. -/
theorem constantTerm_ofStage {J : OpenSubgroup D} {r : ℝ}
    (f : UniformGrowthStage I H Γ J.toSubgroup r) :
    constantTerm I H Γ N (ofStage I H Γ J r f) =
      ofStage I H _ J r (UniformGrowthStage.constantTerm I H Γ N J.toSubgroup r f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_ofStage, UniformGrowthStage.toSmooth_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- The constant term commutes with the inclusion for a larger height. -/
theorem constantTerm_inclusion (h : HasModerateGrowth H' H) (f : UniformModerateGrowth I H Γ) :
    constantTerm I H' Γ N (inclusion le_rfl h f) = inclusion le_rfl h (constantTerm I H Γ N f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_inclusion, toSmooth_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- The constant term commutes with the enveloping algebra. -/
theorem constantTerm_representation
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformModerateGrowth I H Γ) :
    constantTerm I H Γ N (UniformModerateGrowth.representation I H Γ u f) =
      UniformModerateGrowth.representation I H _ u (constantTerm I H Γ N f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_representation, toSmooth_constantTerm,
      representation_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- **The constant term commutes with right translation** by `G × D`. -/
theorem constantTerm_contRepresentation (y : G × D) (f : UniformModerateGrowth I H Γ) :
    constantTerm I H Γ N (contRepresentation I H Γ y f) =
      contRepresentation I H _ y (constantTerm I H Γ N f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_contRepresentation, toSmooth_constantTerm,
      rightTranslate_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- **The constant term commutes with the finite Hecke operators** `R(a)`. -/
theorem constantTerm_finiteHecke [T2Space D] (ν : HaarMeasureWithValues ℂ D)
    (a : compactlySupported ℂ D ℂ) (f : UniformModerateGrowth I H Γ) :
    constantTerm I H Γ N (finiteHecke ν a f) = finiteHecke ν a (constantTerm I H Γ N f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_finiteHecke, toSmooth_constantTerm,
      integratedAction_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

end ConstantTerm

/-! ### Cuspidal functions -/

section Cuspidal

variable {ι : Type*} {N : ι → Subgroup (G × D)}
  [∀ i, LocallyCompactSpace (N i)] [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

variable (I H Γ N) in
/-- The functions of uniform moderate growth that are **cuspidal** for the family `N`: those whose
constant term along every `N i` vanishes. Each `Γ ∩ N i` is discrete and cocompact in `N i`. -/
def cuspidal : Submodule ℂ (UniformModerateGrowth I H Γ) :=
  (cuspidalFunctions I Γ N).comap (toLeftInvariant I H Γ)

/-- Cuspidality in terms of the underlying left invariant function. -/
theorem toLeftInvariant_mem_cuspidalFunctions_iff {f : UniformModerateGrowth I H Γ} :
    toLeftInvariant I H Γ f ∈ cuspidalFunctions I Γ N ↔ f ∈ cuspidal I H Γ N := by
  rw [cuspidal, Submodule.mem_comap]

/-- Cuspidality in terms of the constant terms in the spaces of uniform moderate growth. -/
@[simp]
theorem mem_cuspidal_iff {f : UniformModerateGrowth I H Γ} :
    f ∈ cuspidal I H Γ N ↔ ∀ i, constantTerm I H Γ (N i) f = 0 := by
  simp [← toLeftInvariant_mem_cuspidalFunctions_iff, UniformModerateGrowth.ext_iff]

/-- An element of a stage is cuspidal in the stage exactly when it is cuspidal in the whole
space. -/
theorem ofStage_mem_cuspidal_iff {J : OpenSubgroup D} {r : ℝ}
    {f : UniformGrowthStage I H Γ J.toSubgroup r} :
    ofStage I H Γ J r f ∈ cuspidal I H Γ N ↔
      f ∈ UniformGrowthStage.cuspidal I H Γ J.toSubgroup r N := by
  simp only [mem_cuspidal_iff, UniformGrowthStage.mem_cuspidal_iff, constantTerm_ofStage]
  exact forall_congr' fun i ↦ map_eq_zero_iff _ ofStage_injective

variable (I H Γ N) in
/-- **The cuspidal functions form a closed subspace** of the functions of uniform moderate
growth. -/
theorem isClosed_cuspidal : IsClosed (cuspidal I H Γ N : Set (UniformModerateGrowth I H Γ)) := by
  have h : cuspidal I H Γ N = ⨅ i, (constantTerm I H Γ (N i)).ker := by
    ext f
    simp
  rw [h, Submodule.coe_iInf]
  exact isClosed_iInter fun i ↦ ContinuousLinearMap.isClosed_ker _

/-- The inclusion for a larger height preserves and reflects cuspidality. -/
theorem inclusion_mem_cuspidal_iff (h : HasModerateGrowth H' H) {f : UniformModerateGrowth I H Γ} :
    inclusion le_rfl h f ∈ cuspidal I H' Γ N ↔ f ∈ cuspidal I H Γ N := by
  simp only [mem_cuspidal_iff, constantTerm_inclusion]
  exact forall_congr' fun i ↦ map_eq_zero_iff _ (inclusion_injective _ _)

variable {f : UniformModerateGrowth I H Γ}

/-- The cuspidal functions are stable under the enveloping algebra. -/
theorem representation_mem_cuspidal (hf : f ∈ cuspidal I H Γ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformModerateGrowth.representation I H Γ u f ∈ cuspidal I H Γ N := by
  rw [← toLeftInvariant_mem_cuspidalFunctions_iff] at hf ⊢
  convert representation_mem_cuspidalFunctions hf u
  simp

/-- The cuspidal functions are stable under right translation by `G × D`. -/
theorem contRepresentation_mem_cuspidal (hf : f ∈ cuspidal I H Γ N) (y : G × D) :
    contRepresentation I H Γ y f ∈ cuspidal I H Γ N := by
  rw [← toLeftInvariant_mem_cuspidalFunctions_iff] at hf ⊢
  convert rightTranslate_mem_cuspidalFunctions hf y
  simp

/-- The cuspidal functions are stable under the finite Hecke operators. -/
theorem finiteHecke_mem_cuspidal [T2Space D] (hf : f ∈ cuspidal I H Γ N)
    (ν : HaarMeasureWithValues ℂ D) (a : compactlySupported ℂ D ℂ) :
    finiteHecke ν a f ∈ cuspidal I H Γ N := by
  rw [← toLeftInvariant_mem_cuspidalFunctions_iff] at hf ⊢
  convert integratedAction_mem_cuspidalFunctions hf ν a
  simp

end Cuspidal

end TauCeti.UniformModerateGrowth
