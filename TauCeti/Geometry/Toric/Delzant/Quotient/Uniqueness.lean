/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism
public import TauCeti.Geometry.Toric.Delzant.Quotient.ToricOrbifold

import TauCeti.Geometry.Lie.Exponential.DiscreteQuotient
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LocalIsomorphism
import TauCeti.Geometry.Toric.Delzant.Quotient.Gluing
import TauCeti.Geometry.Toric.Delzant.Quotient.Topology
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Connected.TypeTags

/-!
# Every toric orbifold is the orbifold of its labeled polytope

Let `i : N →+ V` be an integral lattice and let `P / K'` be a compact connected symplectic toric
orbifold for the torus `T = V / 2π i(N)`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). Its moment image is a rational simple
polytope `Δ`, and each facet of `Δ` has a label `m j`, the order of the orbifold isotropy groups
over the relative interior of the facet
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.existsUnique_labeledPolytope`). This file proves
that `P / K'` is isomorphic to the toric orbifold `Z / K` which Delzant's construction gives for
the labeled polytope `(Δ, m)`
(`TauCeti.Toric.IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_of_labeledPolytope_eq`).
So a compact connected toric orbifold is reconstructed from its labeled polytope, as Lerman and
Tolman proved.

**The proof.** `Z / K` has the same labeled polytope, so the two orbifolds are isomorphic over a
neighbourhood of every point of `Δ` (`exists_isToricOrbifoldIsoOn_of_labeledPolytope_eq`, in the
namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`),
and a connected toric orbifold which is locally isomorphic to `Z / K` is isomorphic to it
(`TauCeti.Toric.IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_of_forall_exists`).

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorem 1.5 and
  Section 7.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open Module MulAction Set Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosUniqueness : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {J : ModelWithCorners ℝ EG HG} [J.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup J ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [MulAction G P] [ContMDiffSMul J I ∞ G P]
  {σ : SmoothTwoForm I P} {π' : G →* Multiplicative (V ⧸ ((2 * π) • i).range)}
  [CompactSpace (Quotient (orbitRel π'.ker P))] [PreconnectedSpace (Quotient (orbitRel π'.ker P))]

/-- **Reconstruction of a toric orbifold from its labeled polytope** (Lerman–Tolman). Let `(u, c)`
be a rational simple presentation of a polytope `Δ` in an integral lattice `i : N →+ V`, with labels
`m j ≠ 0`, and let `(σ, π', μ)` present a compact connected toric orbifold `P / K'` for the torus
`V / 2π i(N)`. If the image of `μ` is `Δ`, and the orbifold isotropy group at every point over the
relative interior of the facet `j` has order `m j`, then `P / K'` is isomorphic to the toric
orbifold `Z / K` given by Delzant's construction for `(m j • u j, m j * c j)`. -/
theorem IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_of_labeledPolytope_eq
    (hΔ : IsRationalSimple i u c) (hi : IsIntegralLattice i) {m : ι → ℕ} (hm : ∀ j, m j ≠ 0) :
    have hS := fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm
    have hβ := (surjective_linearCombination_real_nsmul_iff hm).2
      hΔ.surjective_linearCombination_real
    letI := delzantLevelChartedSpace hS hβ
    haveI := isManifold_delzantLevel hS hβ ∞
    haveI := hi.discreteTopology_range_smul (2 * π)
    let Z := delzantLevel i (fun j ↦ m j • u j) fun j ↦ m j * c j
    let σΔ := SmoothForm.mpullback ((↑) : Z → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (contMDiff_coe_delzantLevel hS hβ) stdSymplecticForm.constSmooth
    let πΔ := AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π))
    let μΔ := fun z : Z ↦ (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap
    ∀ {μ : P → Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative (V ⧸ ((2 * π) • i).range)))},
    σ.IsToricOrbifoldPresentation J π' μ →
    facetPolyhedron i u c =
      range (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ V)) →
    (∀ y j, activeSet (facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ V) = {j} →
        Nat.card (stabilizer π'.ker y) = m j) →
    ∃ φ : Quotient (orbitRel πΔ.ker Z) ≃ Quotient (orbitRel π'.ker P),
      SmoothTwoForm.IsToricOrbifoldIso (IT := 𝓘(ℝ, V)) σΔ πΔ μΔ σ π' μ φ := by
  intro hS hβ
  let _ := delzantLevelChartedSpace hS hβ
  have := isManifold_delzantLevel hS hβ ∞
  have := contMDiffVAdd_delzantLevel hS hβ
  have := hi.discreteTopology_range_smul (2 * π)
  intro Z _ πΔ μΔ μ h hrange hlabel
  have hZ := hΔ.isToricOrbifoldPresentation_delzantLevel hi hm
  have : CompactSpace (Multiplicative (V ⧸ ((2 * π) • i).range)) :=
    hZ.surjective_hom.compactSpace hZ.contMDiff_hom.continuous
  -- `Z / K` is the Delzant quotient, which is compact and connected.
  have hpoly := facetPolyhedron_nsmul (i := i) (u := u) (c := c) hm
  have hne : (facetPolyhedron i u c).Nonempty :=
    (hΔ.exists_activeSet_eq_empty hi.injective).imp fun _ ↦ And.left
  have := compactSpace_delzantQuotient (hpoly ▸ hΔ.isBounded)
  have := DelzantQuotient.connectedSpace hβ (hpoly ▸ hΔ.isBounded) (hpoly ▸ hne)
  let e : DelzantQuotient i (fun j ↦ m j • u j) (fun j ↦ m j * c j) ≃ₜ
      Quotient (orbitRel πΔ.ker Z) := DelzantQuotient.homeomorphOrbitRelQuotient i _ _
  have : CompactSpace (Quotient (orbitRel πΔ.ker Z)) := e.compactSpace
  have : PreconnectedSpace (Quotient (orbitRel πΔ.ker Z)) :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  have hμΔ (z) : (LinearMap.toContinuousLinearMap (μΔ z) : StrongDual ℝ V) =
      DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z) :=
    LinearMap.toContinuousLinearMap_coe _
  -- The labeled polytope of `Z / K` is the given one.
  have hrangeΔ : facetPolyhedron i u c =
      range fun z ↦ (LinearMap.toContinuousLinearMap (μΔ z) : StrongDual ℝ V) := by
    rw [funext hμΔ, ← hΔ.range_reducedMomentMap_nsmul hm]
    exact (DelzantQuotient.mk_surjective.range_comp _).symm
  have hT (τ : V) : mulInvariantExp (I := 𝓘(ℝ, V))
      (G := Multiplicative (V ⧸ ((2 * π) • i).range)) ((2 * π) • τ) = 1 ↔ τ ∈ range i := by
    refine (Eq.congr_left (AddSubgroup.mulInvariantExp_quotient _ _)).trans ?_
    rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]
    exact exists_congr fun n ↦ (smul_right_injective V two_pi_pos.ne').eq_iff
  refine hΔ.exists_isToricOrbifoldIso_delzantLevel_of_forall_exists hi hm h fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ := hrangeΔ ▸ hy
  obtain ⟨x, hx⟩ := hrange ▸ hy
  obtain ⟨U, φ, ψ, hU, hzU, hφ, -⟩ := hZ.exists_isToricOrbifoldIsoOn_of_labeledPolytope_eq h hi hT
    hΔ hrangeΔ hrange
    (fun z j hj ↦ hΔ.natCard_stabilizer_ker_of_activeSet_eq_singleton hi hm z (hμΔ z ▸ hj)) hlabel
    (LinearMap.toContinuousLinearMap.injective hx.symm)
  -- `toContinuousLinearMap` is the inverse of the coercion to linear maps.
  refine ⟨U, φ, ψ, hU, hzU, hφ.isToricOrbifoldMapOn, hφ.isToricOrbifoldMapOn_inv,
    fun z hz ↦ hφ.left_inv ⟨_, hz, rfl⟩, fun p hp ↦ hφ.right_inv ⟨_, hp, rfl⟩⟩

end TauCeti.Toric
