/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LocalMorphism
public import TauCeti.Geometry.Toric.Delzant.Quotient.ToricOrbifold

import TauCeti.Geometry.Lie.Exponential.DiscreteQuotient
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Gluing
import TauCeti.Geometry.Toric.Delzant.Quotient.Automorphism
import TauCeti.Geometry.Toric.Delzant.Quotient.Topology
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Connected.TypeTags

/-!
# Toric orbifolds locally isomorphic to the orbifold of a labeled polytope

Let `i : N →+ V` be an integral lattice and `Δ ⊆ V*` a rational simple polytope with a label
`m j ≠ 0` on each facet. Delzant's construction gives a compact connected symplectic toric orbifold
`Z / K` for the torus `T = V / 2π i(N)`, with moment polytope `Δ` and labels `m j`
(`TauCeti.Toric.IsRationalSimple.isToricOrbifoldPresentation_delzantLevel`).

This file proves that every connected symplectic toric orbifold `P / K'` for `T` which is isomorphic
to `Z / K` over a neighbourhood of each point of `Δ` is isomorphic to `Z / K`
(`TauCeti.Toric.IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_of_forall_exists`). So
`P / K'` is compact, with moment polytope `Δ`. This is the step from local to global in the theorem
of Lerman and Tolman that a compact connected toric orbifold is determined by its labeled polytope.
The manifold `P` and the group acting on it are arbitrary, so this covers all presentations of toric
orbifolds, not only those by levels in `ℂ^ι`.

**The proof.** Local isomorphisms of toric orbifolds glue if the automorphisms of the orbifold over
open sets of moment values are locally moment twists by gradients
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIso_of_forall_exists`),
and the automorphisms of `Z / K` have this property
(`TauCeti.Toric.exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn`).

## Main results

* `TauCeti.Toric.exists_isToricOrbifoldIso_delzantLevel_of_forall_exists`: a connected toric
  orbifold which is locally isomorphic to the toric orbifold of a simple presentation of a polytope
  is isomorphic to it.
* `TauCeti.Toric.IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_of_forall_exists`: the same
  for the toric orbifold of a labeled polytope.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open Module MulAction Set Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosGluing : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {J : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup J ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [MulAction G P] [ContMDiffSMul J I ∞ G P]
  {σ : SmoothTwoForm I P} {π' : G →* Multiplicative (V ⧸ ((2 * π) • i).range)}
  [PreconnectedSpace (Quotient (orbitRel π'.ker P))]

/-- **Toric orbifolds locally isomorphic to that of a simple presentation.** Let `(u, c)` be a facet
presentation in an integral lattice `i : N →+ V` of a bounded polyhedron `Δ`, with linearly
independent active real normals at each point of `Δ`, real normals spanning `V`, and a point of `Δ`
on no facet. Let `Z / K` be the toric orbifold of Delzant's construction for `(u, c)`, and let
`(σ, π', μ)` present a connected toric orbifold `P / K'` for the same torus `V / 2π i(N)`. If each
point of `Δ` has an open neighbourhood `U` with morphisms of toric orbifolds `Z / K → P / K'` and
`P / K' → Z / K` over `U`, inverse to each other over `U`, then `Z / K` and `P / K'` are isomorphic
toric orbifolds. -/
theorem exists_isToricOrbifoldIso_delzantLevel_of_forall_exists
    (hΔ : ∀ y ∈ facetPolyhedron i u c,
      LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (hi : IsIntegralLattice i)
    (hne : ∃ y ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c y = ∅)
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) :
    letI := delzantLevelChartedSpace hΔ hβ
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := hi.discreteTopology_range_smul (2 * π)
    let σΔ := SmoothForm.mpullback
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth
    let πΔ := AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π))
    let μΔ := fun z : delzantLevel i u c ↦
      (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap
    ∀ {μ : P → Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative (V ⧸ ((2 * π) • i).range)))},
    σ.IsToricOrbifoldPresentation J π' μ →
    (∀ y ∈ facetPolyhedron i u c, ∃ (U : Set (StrongDual ℝ V))
      (φ : Quotient (orbitRel πΔ.ker (delzantLevel i u c)) → Quotient (orbitRel π'.ker P))
      (ψ : Quotient (orbitRel π'.ker P) → Quotient (orbitRel πΔ.ker (delzantLevel i u c))),
      IsOpen U ∧ y ∈ U ∧
      SmoothTwoForm.IsToricOrbifoldMapOn (IT := 𝓘(ℝ, V)) σΔ πΔ μΔ σ π' μ
        (ContinuousLinearMap.toLinearMap '' U) φ ∧
      SmoothTwoForm.IsToricOrbifoldMapOn (IT := 𝓘(ℝ, V)) σ π' μ σΔ πΔ μΔ
        (ContinuousLinearMap.toLinearMap '' U) ψ ∧
      (∀ z, DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z) ∈ U →
        ψ (φ (Quotient.mk _ z)) = Quotient.mk _ z) ∧
      ∀ p, LinearMap.toContinuousLinearMap (μ p) ∈ U →
        φ (ψ (Quotient.mk _ p)) = Quotient.mk _ p) →
    ∃ φ : Quotient (orbitRel πΔ.ker (delzantLevel i u c)) ≃ Quotient (orbitRel π'.ker P),
      SmoothTwoForm.IsToricOrbifoldIso (IT := 𝓘(ℝ, V)) σΔ πΔ μΔ σ π' μ φ := by
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffVAdd_delzantLevel hΔ hβ
  have := hi.discreteTopology_range_smul (2 * π)
  intro σΔ πΔ μΔ μ h hloc
  have hZ := isToricOrbifoldPresentation_delzantLevel hΔ hβ hi hne
  -- The torus is a continuous image of `(ℝ / 2πℤ)^ι`.
  have hπ : Continuous πΔ := hZ.contMDiff_hom.continuous
  have : CompactSpace (Multiplicative (V ⧸ ((2 * π) • i).range)) :=
    hZ.surjective_hom.compactSpace hπ
  have : PreconnectedSpace (Multiplicative (V ⧸ ((2 * π) • i).range)) :=
    hZ.surjective_hom.denseRange.preconnectedSpace hπ
  -- The orbifold is the Delzant quotient, which is compact and connected.
  have hne' : (facetPolyhedron i u c).Nonempty := hne.imp fun _ ↦ And.left
  have := compactSpace_delzantQuotient (i := i) (u := u) (c := c) hb
  have := DelzantQuotient.connectedSpace hβ hb hne'
  -- The kernel of `πΔ` is the kernel torus, by definition (`MonoidHom.coe_toMultiplicative_ker`).
  let e : DelzantQuotient i u c ≃ₜ Quotient (orbitRel πΔ.ker (delzantLevel i u c)) :=
    DelzantQuotient.homeomorphOrbitRelQuotient i u c
  have : CompactSpace (Quotient (orbitRel πΔ.ker (delzantLevel i u c))) := e.compactSpace
  have : PreconnectedSpace (Quotient (orbitRel πΔ.ker (delzantLevel i u c))) :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  have : Nonempty (delzantLevel i u c) :=
    (DelzantQuotient.mk_surjective (Classical.arbitrary (DelzantQuotient i u c))).nonempty
  have hμΔ (z) : (LinearMap.toContinuousLinearMap (μΔ z) : StrongDual ℝ V) =
      DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z) :=
    LinearMap.toContinuousLinearMap_coe _
  -- `hmem` applies to `hZ` as the Lie algebra `GroupLieAlgebra 𝓘(ℝ, V) _` is `V` by definition.
  have hmem {z} {O : Set (StrongDual ℝ V)} : LinearMap.toContinuousLinearMap (μΔ z) ∈ O ↔
      DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z) ∈ O := by rw [hμΔ]
  refine hZ.exists_isToricOrbifoldIso_of_forall_exists h (fun W α hW hα z hz ↦ ?_) fun z ↦ ?_
  · -- Automorphisms over an open set are locally gradient twists.
    obtain ⟨O, k, f, hO, hzO, -, hk, -, hf, hαk⟩ :=
      exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn hΔ hβ hi hW hα (hmem.1 hz)
    refine ⟨O, hO, hmem.2 hzO, k, f, hk, hf, fun z' hz' ↦ ?_⟩
    obtain ⟨t, ht⟩ := hβ (k (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z')))
    have hπt : πΔ (Multiplicative.ofAdd fun j ↦ (t j : AddCircle (2 * π))) =
        mulInvariantExp (I := 𝓘(ℝ, V)) (G := Multiplicative (V ⧸ ((2 * π) • i).range))
          (k (LinearMap.toContinuousLinearMap (μΔ z'))) := by
      rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, facetTorusHom_coe, ht, hμΔ,
        AddSubgroup.mulInvariantExp_quotient]
    rw [hαk z' (hmem.1 hz') t (by rw [← ht, Fintype.linearCombination_apply])]
    exact (hZ.momentTwist_mk hπt).symm
  · obtain ⟨U, φ, ψ, hU, hzU, hφ, hψ, hl, hr⟩ :=
      hloc _ (DelzantQuotient.reducedMomentMap_mem_facetPolyhedron hβ (DelzantQuotient.mk z))
    exact ⟨U, φ, ψ, hU, hmem.2 hzU, hφ, hψ, fun y hy ↦ hl y (hmem.1 hy), hr⟩

/-- **Toric orbifolds locally isomorphic to that of a labeled polytope.** Let `(u, c)` be a rational
simple presentation of a polytope `Δ` in an integral lattice `i : N →+ V`, with labels `m j ≠ 0`.
Let `Z / K` be the toric orbifold of this labeled polytope, given by Delzant's construction for
`(m j • u j, m j * c j)`, and let `(σ, π', μ)` present a connected toric orbifold `P / K'` for the
same torus `V / 2π i(N)`. If each point of `Δ` has an open neighbourhood `U` with morphisms of toric
orbifolds `Z / K → P / K'` and `P / K' → Z / K` over `U`, inverse to each other over `U`, then
`Z / K` and `P / K'` are isomorphic toric orbifolds. -/
theorem IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_of_forall_exists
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
    (∀ y ∈ facetPolyhedron i u c, ∃ (U : Set (StrongDual ℝ V))
      (φ : Quotient (orbitRel πΔ.ker Z) → Quotient (orbitRel π'.ker P))
      (ψ : Quotient (orbitRel π'.ker P) → Quotient (orbitRel πΔ.ker Z)),
      IsOpen U ∧ y ∈ U ∧
      SmoothTwoForm.IsToricOrbifoldMapOn (IT := 𝓘(ℝ, V)) σΔ πΔ μΔ σ π' μ
        (ContinuousLinearMap.toLinearMap '' U) φ ∧
      SmoothTwoForm.IsToricOrbifoldMapOn (IT := 𝓘(ℝ, V)) σ π' μ σΔ πΔ μΔ
        (ContinuousLinearMap.toLinearMap '' U) ψ ∧
      (∀ z, DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z) ∈ U →
        ψ (φ (Quotient.mk _ z)) = Quotient.mk _ z) ∧
      ∀ p, LinearMap.toContinuousLinearMap (μ p) ∈ U →
        φ (ψ (Quotient.mk _ p)) = Quotient.mk _ p) →
    ∃ φ : Quotient (orbitRel πΔ.ker Z) ≃ Quotient (orbitRel π'.ker P),
      SmoothTwoForm.IsToricOrbifoldIso (IT := 𝓘(ℝ, V)) σΔ πΔ μΔ σ π' μ φ := by
  intro hS hβ Z σΔ πΔ μΔ μ h hloc
  rw [← facetPolyhedron_nsmul hm] at hloc
  refine Toric.exists_isToricOrbifoldIso_delzantLevel_of_forall_exists hS hβ hi ?_ ?_ h hloc
  · simp only [facetPolyhedron_nsmul hm, activeSet_nsmul hm]
    exact hΔ.exists_activeSet_eq_empty hi.injective
  · rw [facetPolyhedron_nsmul hm]
    exact hΔ.isBounded

end TauCeti.Toric
