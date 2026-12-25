/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.ClosedChamber

import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal.Connected
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Principal

/-!
# Kirwan's convexity theorem

Let a compact connected Lie group `G` act smoothly on a connected symplectic manifold `(M, σ)`, with
equivariant momentum map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant form `B` with
trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i`, and a regular
`X ∈ t`, with closed Weyl chamber `C`. The chamber map `μ₊ : M → C`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`) sends `x` to the point of `C` whose covector lies in
the coadjoint orbit of `μ x`. This file proves Kirwan's convexity theorem: if `μ₊` is proper, as it
is for compact `M`, then

* the image of `μ₊` is convex
  (`TauCeti.IsRootPlaneDecomposition.convex_range_chamberMap`), or equivalently the set of the
  points `q` of the chamber whose covectors `B q` are values of `μ` is convex
  (`TauCeti.IsRootPlaneDecomposition.convex_setOf_mem_closedChamber_apply_mem_range`): the
  intersection `μ(M) ∩ t*₊` is convex;
* the fibres of `μ₊` are preconnected
  (`TauCeti.IsRootPlaneDecomposition.isPreconnected_preimage_chamberMap_singleton_of_isProperMap`).

**The proof.** The principal points of `M`, those near which the orbit type is constant, form a
dense set (`ProperSMul.dense_principalPoints`), which is preconnected since `M` and `G` are
connected (`ProperSMul.isPreconnected_principalPoints`). Around each of them `μ₊` is locally convex
(`exists_isConvexChart_coe_chamberMap_of_mem_principalPoints`), so the principal cross-section
argument applies: the image is convex (`convex_range_chamberMap_of_isConvexChart`), and the fibres
over the open star `W` of the principal face are preconnected
(`isPreconnected_preimage_chamberMap_singleton_of_isConvexChart`). As `μ₊⁻¹(W)` is dense, every
other fibre is a decreasing intersection of compact connected sets, the closures of the preimages of
the convex sets `W ∩ ball q r`, so it is preconnected as well
(`IsProperMap.isPreconnected_preimage_singleton_of_dense`).

The theorems are stated for a proper chamber map on a connected, possibly noncompact, manifold.
For compact `M` properness is `isProperMap_coe_chamberMap`. That the image is a polytope when `M` is
compact is not proved here.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `isProperMap_coe_chamberMap`: on a compact space the chamber map of a continuous map is proper.
* `convex_range_chamberMap`: the image of a proper chamber map is convex.
* `convex_setOf_mem_closedChamber_apply_mem_range`: the intersection of the image of `μ` with the
  closed Weyl chamber is convex.
* `isPreconnected_preimage_chamberMap_singleton_of_isProperMap`: the fibres of a proper chamber map
  are preconnected.

## References

* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Theorem 1.1 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Topology TauCeti.MulAction
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) {M : Type*} [TopologicalSpace M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- **The chamber map of a compact space is proper.** For a continuous map `μ` from a compact space
to `𝔤*`, with its module topology, the chamber map of `μ`, read in `t`, is proper. -/
theorem isProperMap_coe_chamberMap [CompactSpace M]
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (hμ : Continuous μ) :
    IsProperMap fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) := by
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  exact (hD.continuous_chamberMap hT hB hsep hF ht hX hμ).subtypeVal.isProperMap

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] [T2Space M] [PreconnectedSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}

variable (I I') in
include I I' in
omit [T2Space G] [CompleteSpace E] [CompleteSpace E'] in
/-- The principal points of a smooth action of a compact connected Lie group on a connected manifold
form a preconnected set, since the orbit space is connected. -/
private theorem isPreconnected_principalPoints : IsPreconnected (principalPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have : PreconnectedSpace (MulAction.orbitRel.Quotient G M) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quot_mk
  exact ProperSMul.isPreconnected_principalPoints I I'

include hD hT hB hsep hF ht hX in
/-- **Kirwan's convexity theorem.** Let a compact connected Lie group `G` act smoothly on a
connected symplectic manifold `(M, σ)`, with equivariant momentum map `μ`, and let `μ₊` be its
chamber map for a maximal torus `T`, assumed proper, as it is when `M` is compact
(`isProperMap_coe_chamberMap`). Then the image of `μ₊` is a convex subset of `t`. -/
theorem convex_range_chamberMap (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) :
    Convex ℝ (range fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  exact hD.convex_range_chamberMap_of_isConvexChart hT hB hsep hF ht hX h hσ hproper
    (isPreconnected_principalPoints I I')
    (ProperSMul.dense_principalPoints I I') fun _ hx ↦
      hD.exists_isConvexChart_coe_chamberMap_of_mem_principalPoints hT hB hsep hF ht hX h
        hσ.isNondegenerate hx

include hD hT hB hsep hF ht hX in
/-- **Kirwan's convexity theorem for the image of the momentum map.** Let a compact connected Lie
group `G` act smoothly on a connected symplectic manifold `(M, σ)`, with equivariant momentum map
`μ`, and let its chamber map for a maximal torus `T` be proper, as it is when `M` is compact. Then
the points `q` of the closed Weyl chamber whose covectors `B q` are values of `μ` form a convex set:
the intersection of `μ(M)` with the closed Weyl chamber in `t*` is convex. -/
theorem convex_setOf_mem_closedChamber_apply_mem_range (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) :
    Convex ℝ {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ} := by
  convert hD.convex_range_chamberMap hT hB hsep hF ht hX h hσ hproper using 1
  rw [range_comp' Subtype.val, hD.range_chamberMap hT hB hsep hF ht hX h.apply_smul]
  ext q
  simp [and_comm]

include hD hT hB hsep hF ht hX in
/-- **The fibres of the chamber map are preconnected.** Let a compact connected Lie group `G` act
smoothly on a connected symplectic manifold `(M, σ)`, with equivariant momentum map `μ`, and let
`μ₊` be its chamber map for a maximal torus `T`, assumed proper, as it is when `M` is compact. Then
all fibres of `μ₊` are preconnected. -/
theorem isPreconnected_preimage_chamberMap_singleton_of_isProperMap
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (q : t) :
    IsPreconnected
      ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹' {q}) := by
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have hP := isPreconnected_principalPoints I I' (G := G) (M := M)
  have hPd := ProperSMul.dense_principalPoints I I' (G := G) (M := M)
  have hloc := fun x (hx : x ∈ principalPoints G M) ↦
    hD.exists_isConvexChart_coe_chamberMap_of_mem_principalPoints hT hB hsep hF ht hX h
      hσ.isNondegenerate hx
  exact hproper.isPreconnected_preimage_singleton_of_dense
    (hD.convex_range_chamberMap hT hB hsep hF ht hX h hσ hproper) convex_openChamber
    (hD.dense_setOf_chamberMap_mem_openChamber_of_isConvexChart hT hB hsep hF ht hX
      h.toIsMomentMap.continuous hP hPd hloc)
    (fun _ hw ↦ hD.isPreconnected_preimage_chamberMap_singleton_of_isConvexChart hT hB hsep hF ht
      hX h hσ hproper hP hPd hloc hw) q

end TauCeti.IsRootPlaneDecomposition
