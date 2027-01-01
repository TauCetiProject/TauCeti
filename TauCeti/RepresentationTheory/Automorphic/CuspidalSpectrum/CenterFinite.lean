/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Basic
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.KFinite
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.CenterFinite
import TauCeti.Geometry.Manifold.Topology
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.Unitary.LieSmoothVector.Adelic

/-!
# Smooth vectors of the cuspidal spectrum

Let `G` be a real Lie group and `Gf` a locally profinite group, for instance the archimedean and the
finite adelic points of a reductive group over a number field. Let `Γ` be a closed subgroup of
`G × Gf` and let `ν` be a finite measure on `Γ \ (G × Gf)` invariant under right translation. Let
`W` be a closed subspace of `L²(Γ \ (G × Gf), ν)` invariant under right translation that has
convolution bounds in the sense of `Subgroup.HasConvolutionBounds`. By the theorem of Gelfand and
Piatetski-Shapiro, `W` is then a Hilbert direct sum of irreducible subrepresentations.

This file proves that the vectors of `W` that are smooth and `K`-finite for a compact subgroup `K`
of `G`, fixed by a compact open subgroup of `Gf`, and finite under the centre of the enveloping
algebra of `ℂ ⊗ Lie(G)` are dense in `W`. If `W` is irreducible and `G` has finitely many
components, then a single ideal of finite codimension in the centre kills all the smooth vectors of
`W`.

The case of interest is that of an irreducible summand of the cuspidal subspace, where the bounds
express the decay of cusp forms. They are a hypothesis here. If `Γ \ (G × Gf)` is compact they hold
for every `W`, by `Subgroup.hasConvolutionBounds_of_compactSpace`.

## Main results

In the namespace `Subgroup`:

* `HasConvolutionBounds.dense_centerFiniteVectors_and_isKFinite_and_exists_mem_invariants`:
  the density theorem.
* `HasConvolutionBounds.exists_ideal_forall_centralAction_eq_zero`: the smooth vectors of
  an irreducible `W` are killed by one ideal of finite codimension.
* `HasConvolutionBounds.exists_ideal_centralAction_eq_zero_and_dense_isKFinite_of_le_cuspidalLp`:
  the two statements for an irreducible subrepresentation of the cuspidal subspace.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.6.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
-/

public section

noncomputable section

open ContRepresentation Manifold MeasureTheory Measure MulAction TauCeti
  TauCeti.UniversalEnvelopingAlgebra Topology
open scoped ContDiff Manifold TensorProduct

namespace Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [LocallyCompactSpace Gf]
  [SecondCountableTopology Gf] [T2Space Gf] [MeasurableSpace Gf] [BorelSpace Gf]
  {Γ : Subgroup (G × Gf)} [IsClosed (Γ : Set (G × Gf))]
  {ν : Measure (orbitRel.Quotient Γ (G × Gf))} [IsFiniteMeasure ν]
  [SMulInvariantMeasure (G × Gf)ᵐᵒᵖ (orbitRel.Quotient Γ (G × Gf)) ν]
  {μ : Measure (G × Gf)} [μ.IsHaarMeasure]
  {W : Submodule ℂ (Lp ℂ 2 ν)} [CompleteSpace W]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

attribute [local instance 100] LieRing.ofAssociativeRing

omit [LocallyCompactSpace G] in
/-- **Density of smooth `K`-finite vectors of finite level.** Let `W` be a closed invariant subspace
of `L²(Γ \ (G × Gf), ν)`, for `ν` finite and right invariant, with convolution bounds, and let `K`
be a compact subgroup of `G`. The vectors of `W` that are smooth for `G` and finite under the centre
of the enveloping algebra, `K`-finite, and fixed by a compact open subgroup of `Gf` are dense in
`W`. -/
theorem HasConvolutionBounds.dense_centerFiniteVectors_and_isKFinite_and_exists_mem_invariants
    [NonarchimedeanGroup Gf] (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation (G × Gf) ℂ ℂ 2 ν g u ∈ W)
    (h : Γ.HasConvolutionBounds μ W) (K : Subgroup G) [CompactSpace K] :
    let π := (lpRightTranslation (G × Gf) ℂ ℂ 2 ν).subrepresentation W hinv
    Dense {u : W | u ∈ centerFiniteVectors I (π.restrict (.inl G Gf)) ∧
      (π.restrict (.inl G Gf)).IsKFinite K u ∧
      ∃ J : OpenSubgroup Gf, IsCompact (J : Set Gf) ∧
        u ∈ ((π.restrict (.inr G Gf)).restrict (J : Subgroup Gf).subtype).invariants} :=
  have : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  (isUnitary_lpRightTranslation.subrepresentation hinv
    ).dense_centerFiniteVectors_and_isKFinite_and_exists_mem_invariants
    (continuous_subrepresentation_apply (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top))
    (fun _ ↦ h.exists_isCompactOperator_apply_ne_zero hinv
      ((isOpen_connectedComponent.preimage continuous_fst).mem_nhds mem_connectedComponent)) K

omit [LocallyCompactSpace G] in
/-- **The centre of the enveloping algebra on an irreducible subspace.** Let `W` be a closed
invariant subspace of `L²(Γ \ (G × Gf), ν)`, for `ν` finite and right invariant, that has
convolution bounds and is irreducible, where `G` has finitely many connected components. Then one
ideal of finite codimension in the centre of the enveloping algebra of `ℂ ⊗ Lie(G)` kills all the
smooth vectors of `W`. Here `Gf` need not be locally profinite. -/
theorem HasConvolutionBounds.exists_ideal_forall_centralAction_eq_zero
    [IsTopologicalGroup Gf] [Finite (ConnectedComponents G)]
    (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation (G × Gf) ℂ ℂ 2 ν g u ∈ W)
    (h : Γ.HasConvolutionBounds μ W)
    (hirr : ((lpRightTranslation (G × Gf) ℂ ℂ 2 ν).subrepresentation W
      hinv).IsTopologicallyIrreducible) :
    ∃ J : Ideal (Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G))),
      Module.Finite ℂ (_ ⧸ J) ∧ ∀ z ∈ J, ∀ u : lieSmoothVectors I
        (((lpRightTranslation (G × Gf) ℂ ℂ 2 ν).subrepresentation W hinv).restrict (.inl G Gf)),
          centralAction ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) _ z u = 0 :=
  have : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  (isUnitary_lpRightTranslation.subrepresentation hinv
    ).exists_ideal_forall_centralAction_eq_zero
    (continuous_subrepresentation_apply (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top))
    (fun _ ↦ h.exists_isCompactOperator_apply_ne_zero hinv
      ((isOpen_connectedComponent.preimage continuous_fst).mem_nhds mem_connectedComponent)) hirr

/-- **Smooth vectors of an irreducible summand of the cuspidal spectrum.** Let `ν` be finite
and right invariant. Suppose that the cuspidal subspace of `L²(Γ \ (G × Gf), ν)` has convolution
bounds and that `G` has finitely many connected components. Let `W` be a closed irreducible
subrepresentation of the cuspidal subspace. Then one ideal of finite codimension in the centre of
the enveloping algebra of `ℂ ⊗ Lie(G)` kills all the smooth vectors of `W`, and for every compact
subgroup `K` of `G` the smooth `K`-finite vectors fixed by a compact open subgroup of `Gf` are dense
in `W`. -/
theorem HasConvolutionBounds.exists_ideal_centralAction_eq_zero_and_dense_isKFinite_of_le_cuspidalLp
    [NonarchimedeanGroup Gf] [Finite (ConnectedComponents G)] [NeZero ν]
    {ι : Type*} {N : ι → Subgroup (G × Gf)}
    [∀ i, LocallyCompactSpace (N i)] [∀ i, DiscreteTopology (Γ.subgroupOf (N i))]
    [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
    (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation (G × Gf) ℂ ℂ 2 ν g u ∈ W)
    (h : Γ.HasConvolutionBounds μ (Γ.cuspidalLp ℂ 2 ν N ℂ)) (hW : W ≤ Γ.cuspidalLp ℂ 2 ν N ℂ)
    (hirr : ((lpRightTranslation (G × Gf) ℂ ℂ 2 ν).subrepresentation W
      hinv).IsTopologicallyIrreducible) :
    let π := (lpRightTranslation (G × Gf) ℂ ℂ 2 ν).subrepresentation W hinv
    (∃ J : Ideal (Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G))),
      Module.Finite ℂ (_ ⧸ J) ∧ ∀ z ∈ J, ∀ u : lieSmoothVectors I (π.restrict (.inl G Gf)),
        centralAction ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) _ z u = 0) ∧
    ∀ (K : Subgroup G) [CompactSpace K],
      Dense {u : W | u ∈ lieSmoothVectors I (π.restrict (.inl G Gf)) ∧
        (π.restrict (.inl G Gf)).IsKFinite K u ∧
        ∃ J : OpenSubgroup Gf, IsCompact (J : Set Gf) ∧
          u ∈ ((π.restrict (.inr G Gf)).restrict (J : Subgroup Gf).subtype).invariants} :=
  ⟨(h.mono hW).exists_ideal_forall_centralAction_eq_zero hinv hirr, fun K _ ↦
    ((h.mono hW).dense_centerFiniteVectors_and_isKFinite_and_exists_mem_invariants
      (I := I) hinv K).mono
      (Set.ofPred_subset_ofPred.2 fun _ hu ↦
        hu.imp_left fun h ↦ centerFiniteVectors_le_lieSmoothVectors h)⟩

end Subgroup
