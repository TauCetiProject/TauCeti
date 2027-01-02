/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.KFinite
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.RepresentationTheory.Compact.LocallyConvex.GFiniteDensity
import TauCeti.RepresentationTheory.Continuous.Integrated.Garding
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.GFinite

/-!
# Smooth vectors finite under a subgroup

Let `π` be a representation of a Lie group `G` on a Banach space and `K` a subgroup of `G`. The
Lie algebra of `K` preserves every closed subspace that consists of smooth vectors and is stable
under `K`, such as the span of the `K`-orbit of a smooth `K`-finite vector.

If `π` is strongly continuous and `K` is compact, the vectors that are both smooth and `K`-finite
are dense. They are obtained from the Fréchet space of smooth vectors, on which `K` acts
continuously, so that its `K`-finite vectors are dense in it by the Peter–Weyl theorem; and the
smooth vectors are dense by Gårding's theorem.

## Main results

* `ContRepresentation.IsLieSmoothVector.lieDerivative_mem_of_forall_apply_mem`: if a closed subspace
  contains the `K`-orbit of `w`, then it contains `dπ(X) w` for every `X ∈ Lie K`.
* `ContRepresentation.dense_kFiniteSubmodule_inf_lieSmoothVectors`: the smooth `K`-finite vectors
  are dense.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 3.
-/

public section

open TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- If a closed subspace contains the orbit of a smooth vector `w` under a subgroup `K`, then it
contains `dρ(X) w` for every `X` in the Lie algebra of `K`. -/
theorem IsLieSmoothVector.lieDerivative_mem_of_forall_apply_mem {I : ModelWithCorners ℝ E H}
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] {W R : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Ring R] [Module R W] {ρ : ContRepresentation R G W} {K : Subgroup G}
    {X : LeftInvariantDerivation I G}
    (hX : X ∈ Lie.lieSubalgebraOfSubgroup (I := I) K) {w : W} (hw : IsLieSmoothVector I ρ w)
    {S : Submodule ℝ W} (hS : IsClosed (S : Set W)) (h : ∀ g ∈ K, ρ g w ∈ S) :
    lieDerivative ρ X w ∈ S := by
  rw [← LieSubalgebra.mem_toSubmodule, Lie.lieSubalgebraOfSubgroup_toSubmodule] at hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    refine hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (hw.hasDerivAt_lieDerivative X))
      (.of_forall fun t ↦ ?_)
    exact S.smul_mem _ (S.sub_mem (h _ (hX t)) (h _ (hX 0)))
  | zero =>
    have h0 := hw.lieDerivative_smul_left (0 : ℝ) 0
    rw [zero_smul, zero_smul] at h0
    exact h0 ▸ S.zero_mem
  | add X Y _ _ hX hY => exact hw.lieDerivative_add_left X Y ▸ S.add_mem hX hY
  | smul c X _ hX => exact hw.lieDerivative_smul_left c X ▸ S.smul_mem c hX

variable (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V}

/-- **Smooth `K`-finite vectors are dense** in a strongly continuous representation on a Banach
space, for a compact subgroup `K`. -/
theorem dense_kFiniteSubmodule_inf_lieSmoothVectors (hπ : ∀ v, Continuous fun g ↦ π g v)
    {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    Dense ((π.kFiniteSubmodule K ⊓ lieSmoothVectors I π : Submodule ℂ V) : Set V) := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let X := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have hX : Submodule.span ℝ (Set.range X) = ⊤ := X.span_eq
  have := LieSmoothSpace.completeSpace (I := I) hπ hX
  let σ := (LieSmoothSpace.contRepresentation I π X hX).restrict K.subtype
  have hσ : Dense (σ.toRepresentation.gFiniteSubmodule : Set (LieSmoothSpace I π X)) :=
    dense_gFiniteSubmodule_of_locallyConvexSpace σ fun v ↦
      (LieSmoothSpace.continuous_contRepresentation_apply hπ hX v).comp continuous_subtypeVal
  let ι := LieSmoothSpace.inclusion I π X
  have hι : DenseRange ι := by
    refine (dense_lieSmoothVectors (I := I) π hπ).mono fun v hv ↦ ⟨.ofSmooth ⟨v, hv⟩, ?_⟩
    rw [LieSmoothSpace.inclusion_apply]
  refine (hι.dense_image ι.continuous hσ).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨?_, LieSmoothSpace.inclusion_apply v ▸ v.toSmooth.property⟩
  let f := (ι.toLinearMap).intertwiningMap_of_isIntertwiningMap
    (ρ := σ.toRepresentation) (σ := (π.restrict K.subtype).toRepresentation)
    fun g w ↦ by simp [σ, ι, toMonoidHom_apply]
  exact (Representation.mem_gFiniteSubmodule _).2
    (((Representation.mem_gFiniteSubmodule _).1 hv).map f)

end ContRepresentation
