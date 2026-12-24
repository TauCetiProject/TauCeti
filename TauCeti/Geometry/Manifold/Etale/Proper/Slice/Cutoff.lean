/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
public import TauCeti.Geometry.Manifold.Groupoid.Cutoff

/-!
# Cutoff functions of slice presentations

Let a Lie group `G` act continuously and properly on a manifold `M`, and let `σ : X → M` be a
family of slices: its slice map `(g, x) ↦ g • σ x` is a smooth local diffeomorphism `G × X → M`.
The pullback of the action groupoid `G ⋉ M` along `σ` is a proper étale Lie groupoid
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`), so it has a
smooth cutoff function (`TauCeti.Quiver.exists_isCutoff_contMDiff`). Such cutoff functions compute
the weighted integrals over the slice presentation (`TauCeti.Quiver.weightedIntegral`), for
instance orbifold volumes of reduced spaces.

## Main results

* `CategoryTheory.InducedCategory.exists_isCutoff_contMDiff_of_isLocalDiffeomorph_smul`: the
  slice presentation of a proper action has a smooth cutoff function.

## References

* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2, for cutoff functions on proper
  groupoids.
-/

public section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace CategoryTheory.InducedCategory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContinuousSMul G M] [ProperSMul G M]
  [T2Space M] [SecondCountableTopology M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X]
  [SecondCountableTopology X] {σ : X → M}

/-- **Slice presentations of proper actions have smooth cutoff functions.** If `G` acts
continuously and properly on `M` and the slice map `(h, x) ↦ h • σ x` is a smooth local
diffeomorphism `G × X → M`, the pullback of the action groupoid `G ⋉ M` along `σ` has a smooth
cutoff function. -/
theorem exists_isCutoff_contMDiff_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2) :
    ∃ c : InducedCategory (ActionCategory G M) (fun x : X ↦ ActionCategory.objEquiv G M (σ x)) →
      ℝ, Quiver.IsCutoff c ∧ ContMDiff J 𝓘(ℝ) ∞ c := by
  let hloc := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hloc.chartedSpaceComap (H := K)
  have : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
    hloc.isManifold_chartedSpaceComap
  have : IsProperEtaleGroupoid J J
      (InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) :=
    isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hΦ
  have : T2Space (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
    IsProperEtaleGroupoid.t2Space_arrows J J
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional J
  have : SigmaCompactSpace (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) := inferInstanceAs (SigmaCompactSpace X)
  exact Quiver.exists_isCutoff_contMDiff (n := ⊤) (I := J)
    (IsProperEtaleGroupoid.isProperMap_source_target (I := J) (J := J))
    (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := J) (J := J))
    (IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := J) (J := J))

end CategoryTheory.InducedCategory
