/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.ConstantTerm
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet

/-!
# Cuspidal functions of uniform moderate growth

Let `G` be the archimedean group, `D` the group of finite adelic points, `H` a height on `G × D` and
`Γ` a subgroup of `G × D`. A function in the space `UniformGrowthStage I H Γ J r` of functions of
level `J` and exponent `r` is *cuspidal* for a family `N` of subgroups of `G × D` if its constant
terms along all `N i` vanish. Since the constant terms are continuous, the cuspidal functions form a
closed subspace. If `J` is open and `G` is finite-dimensional over a boundaryless model with
corners, it is therefore again a Fréchet space. It is stable under the enveloping algebra and the
finite Hecke operators, and right translation maps it to the cuspidal functions of the conjugate
level.

If `Γ` is the group of rational points of a reductive group and the `N i` are the groups of adelic
points of the unipotent radicals of its proper parabolic subgroups, these are the cuspidal functions
of uniform moderate growth in the usual sense, of fixed level and exponent.

## Main definitions

* `TauCeti.UniformGrowthStage.cuspidal I H Γ J r N`: the subspace of cuspidal functions.

## Main results

* `TauCeti.UniformGrowthStage.isClosed_cuspidal`,
  `TauCeti.UniformGrowthStage.completeSpace_cuspidal`: it is closed, and complete for an open
  level if `G` is finite-dimensional over a boundaryless model with corners.
* `TauCeti.UniformGrowthStage.representation_mem_cuspidal`,
  `TauCeti.UniformGrowthStage.rightTranslate_mem_cuspidal`,
  `TauCeti.UniformGrowthStage.finiteHecke_mem_cuspidal`,
  `TauCeti.UniformGrowthStage.heckeAction_mem_cuspidal`: stability under the operators.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.10, p. 19.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
-/

public section

noncomputable section

open Asymptotics LocallyConstant
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.UniformGrowthStage

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {H H' : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J J' : Subgroup D} {r r' : ℝ}
  {ι : Type*} {N : ι → Subgroup (G × D)}
  [∀ i, LocallyCompactSpace (N i)] [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

section CompleteSpace

variable [CompleteSpace E]

variable (I H Γ J r N) in
/-- The functions of uniform moderate growth of level `J` and exponent `r` that are **cuspidal** for
the family `N`: those whose constant term along every `N i` vanishes. -/
def cuspidal : Submodule ℂ (UniformGrowthStage I H Γ J r) :=
  (cuspidalFunctions I Γ N).comap (toLeftInvariant I H Γ J r)

theorem toLeftInvariant_mem_cuspidalFunctions_iff {f : UniformGrowthStage I H Γ J r} :
    toLeftInvariant I H Γ J r f ∈ cuspidalFunctions I Γ N ↔ f ∈ cuspidal I H Γ J r N :=
  Iff.rfl

/-- Cuspidality in terms of the constant terms in the spaces of uniform moderate growth. -/
@[simp]
theorem mem_cuspidal_iff {f : UniformGrowthStage I H Γ J r} :
    f ∈ cuspidal I H Γ J r N ↔ ∀ i, constantTerm I H Γ (N i) J r f = 0 := by
  simp [← toLeftInvariant_mem_cuspidalFunctions_iff, UniformGrowthStage.ext_iff]

/-- A family of subgroups which imposes more conditions on all functions does so on the functions of
uniform moderate growth. -/
theorem cuspidal_le_of_cuspidalFunctions_le {κ : Type*} {N' : κ → Subgroup (G × D)}
    [∀ i, LocallyCompactSpace (N' i)] [∀ i, SecondCountableTopology (N' i)] [∀ i, T2Space (N' i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N' i))] [∀ i, CompactSpace (N' i ⧸ Γ.subgroupOf (N' i))]
    (h : cuspidalFunctions I Γ N ≤ cuspidalFunctions I Γ N') :
    cuspidal I H Γ J r N ≤ cuspidal I H Γ J r N' :=
  fun _ hf ↦ toLeftInvariant_mem_cuspidalFunctions_iff.1
    (h (toLeftInvariant_mem_cuspidalFunctions_iff.2 hf))

variable (I H Γ J r N) in
/-- **The cuspidal functions form a closed subspace** of the functions of uniform moderate growth of
fixed level and exponent. -/
theorem isClosed_cuspidal :
    IsClosed (cuspidal I H Γ J r N : Set (UniformGrowthStage I H Γ J r)) := by
  have h : (cuspidal I H Γ J r N : Set (UniformGrowthStage I H Γ J r)) =
      ⋂ i, constantTerm I H Γ (N i) J r ⁻¹' {0} := by
    ext f
    simp [mem_cuspidal_iff]
  rw [h]
  exact isClosed_iInter fun i ↦
    isClosed_singleton.preimage (constantTerm I H Γ (N i) J r).continuous

/-! ### Stability -/

/-- The inclusions of the spaces which shrink the level and enlarge the growth condition preserve
and reflect cuspidality. -/
theorem inclusion_mem_cuspidal_iff (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ r) =O[⊤] fun x ↦ H' x ^ r') {f : UniformGrowthStage I H Γ J r} :
    inclusion le_rfl hJ h f ∈ cuspidal I H' Γ J' r' N ↔ f ∈ cuspidal I H Γ J r N := by
  simp only [mem_cuspidal_iff, constantTerm_inclusion]
  exact forall_congr' fun i ↦ map_eq_zero_iff _ (inclusion_injective _ _ _)

variable {f : UniformGrowthStage I H Γ J r}

/-- The cuspidal functions are stable under the enveloping algebra. -/
theorem representation_mem_cuspidal (hf : f ∈ cuspidal I H Γ J r N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformGrowthStage.representation I H Γ J r u f ∈ cuspidal I H Γ J r N :=
  mem_cuspidal_iff.2 fun i ↦ by
    rw [constantTerm_representation, mem_cuspidal_iff.1 hf i, map_zero]

/-- Right translation by `y` maps the cuspidal functions of level `J` to those of level
`y_f J y_f⁻¹`. -/
theorem rightTranslate_mem_cuspidal (hf : f ∈ cuspidal I H Γ J r N) (y : G × D) :
    UniformGrowthStage.rightTranslate y f ∈ cuspidal I H Γ (MulAut.conj y.2 • J) r N :=
  mem_cuspidal_iff.2 fun i ↦ by
    rw [constantTerm_rightTranslate, mem_cuspidal_iff.1 hf i, map_zero]

/-- The cuspidal functions are stable under the action of the Hecke algebra of `(D, J)`. -/
theorem heckeAction_mem_cuspidal (hf : f ∈ cuspidal I H Γ J r N) (b : J.HeckeFunctionAlgebra ℂ) :
    heckeAction I H Γ J r b f ∈ cuspidal I H Γ J r N :=
  mem_cuspidal_iff.2 fun i ↦ by
    rw [constantTerm_heckeAction, mem_cuspidal_iff.1 hf i, map_zero]

/-- The finite Hecke operators `R(a)` map cuspidal functions to cuspidal functions. -/
theorem finiteHecke_mem_cuspidal [T2Space D] {J : OpenSubgroup D}
    {f : UniformGrowthStage I H Γ J.toSubgroup r} (hf : f ∈ cuspidal I H Γ J.toSubgroup r N)
    (ν : HaarMeasureWithValues ℂ D) {a : compactlySupported ℂ D ℂ}
    (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a) :
    finiteHecke ν ha f ∈ cuspidal I H Γ J' r N :=
  mem_cuspidal_iff.2 fun i ↦ by
    rw [constantTerm_finiteHecke, mem_cuspidal_iff.1 hf i, map_zero]

end CompleteSpace

/-! ### Completeness -/

/-- **The space of cuspidal functions of fixed open level and fixed exponent is complete**, for a
finite-dimensional Lie group over a boundaryless model with corners. As a subspace of a metrizable
locally convex space it is then a Fréchet space. -/
theorem completeSpace_cuspidal [FiniteDimensional ℝ E] [I.Boundaryless]
    (hJ : IsOpen (J : Set D)) : CompleteSpace (cuspidal I H Γ J r N) :=
  have := completeSpace (I := I) (H := H) (Γ := Γ) (N := r) hJ
  (isClosed_cuspidal I H Γ J r N).completeSpace_coe

end TauCeti.UniformGrowthStage
