/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic

import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Tangent.Quotient
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Label
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.TorusEquiv
import TauCeti.Geometry.Toric.Delzant.Quotient.Uniqueness

/-!
# Toric orbifolds are determined by their labeled polytopes

Let `(σ₁, π₁ : G₁ → T, μ₁)` and `(σ₂, π₂ : G₂ → T, μ₂)` present two compact connected symplectic
toric orbifolds `P₁ / K₁` and `P₂ / K₂` for the same compact Lie group `T`, where `Kᵢ` is the kernel
of `πᵢ` (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). This file proves the uniqueness
theorem of Lerman and Tolman: if the two orbifolds have the same moment polytope, with the same
labels on its facets, then they are isomorphic, by an equivariant symplectic bijection which matches
the moment maps. The groups `G₁` and `G₂` need not be related, and `P₁` and `P₂` can have different
dimensions.

The labeled polytope can be replaced by data which do not mention the facets: the two orbifolds are
isomorphic exactly when `μ₁` and `μ₂` have the same image and the orbifold isotropy groups over each
point of this image have the same order.

**The proof.** Let `i : N →+ 𝔱` be the integral lattice of `T`. The group `T` is connected, so it is
isomorphic to `𝔱 / 2π i(N)`, by an isomorphism whose differential is the identity. Read over this
torus, both orbifolds are isomorphic to the one given by Delzant's construction for the labeled
polytope
(`TauCeti.Toric.IsRationalSimple.exists_isToricOrbifoldIso_delzantLevel_of_labeledPolytope_eq`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `exists_isToricOrbifoldIso_of_labeledPolytope_eq`: toric orbifolds with the same labeled polytope
  are isomorphic.
* `exists_isToricOrbifoldIso_iff`: toric orbifolds are isomorphic exactly when they have the same
  moment image and the same orders of isotropy groups over it.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorem 1.5.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339 (the case of manifolds).
-/

public section

noncomputable section

open Function Module MulAction Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

local instance instFactTwoPiPosLabeledUniqueness : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  [CompactSpace T]
  {EG₁ HG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
  [TopologicalSpace HG₁] {J₁ : ModelWithCorners ℝ EG₁ HG₁} [J₁.Boundaryless]
  {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup J₁ ∞ G₁]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁] [ContMDiffSMul J₁ I₁ ∞ G₁ P₁]
  {EG₂ HG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
  [TopologicalSpace HG₂] {J₂ : ModelWithCorners ℝ EG₂ HG₂} [J₂.Boundaryless]
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [Group G₂] [LieGroup J₂ ∞ G₂]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂] [ContMDiffSMul J₂ I₂ ∞ G₂ P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {σ₂ : SmoothTwoForm I₂ P₂}

/-- Toric orbifolds for the torus `V / 2π i(N)` with the same labeled polytope are isomorphic, since
both are isomorphic to the orbifold of Delzant's construction. -/
private theorem exists_isToricOrbifoldIso_quotient_of_labeledPolytope_eq {N V ι : Type*}
    [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite ι]
    {i : N →+ V} {u : ι → N} {c : ι → ℝ} {m : ι → ℕ}
    [DiscreteTopology ((2 * Real.pi) • i).range]
    {π₁ : G₁ →* Multiplicative (V ⧸ ((2 * Real.pi) • i).range)}
    {π₂ : G₂ →* Multiplicative (V ⧸ ((2 * Real.pi) • i).range)}
    {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative (V ⧸ ((2 * Real.pi) • i).range)))}
    {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative (V ⧸ ((2 * Real.pi) • i).range)))}
    [CompactSpace (Quotient (orbitRel π₁.ker P₁))]
    [PreconnectedSpace (Quotient (orbitRel π₁.ker P₁))]
    [CompactSpace (Quotient (orbitRel π₂.ker P₂))]
    [PreconnectedSpace (Quotient (orbitRel π₂.ker P₂))]
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    (hi : Toric.IsIntegralLattice i) (hS : Toric.IsRationalSimple i u c) (hm : ∀ j, m j ≠ 0)
    (hΔ₁ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ V))
    (hΔ₂ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ V))
    (hm₁ : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ V) = {j} →
        Nat.card (stabilizer π₁.ker y) = m j)
    (hm₂ : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ V) = {j} →
        Nat.card (stabilizer π₂.ker y) = m j) :
    ∃ φ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ := by
  have := Fintype.ofFinite ι
  have hS' (ν : StrongDual ℝ V) := hS.linearIndepOn_real_activeSet_nsmul hi hm (x := ν)
  have hβ := (Toric.surjective_linearCombination_real_nsmul_iff hm).2
    hS.surjective_linearCombination_real
  let _ := Toric.delzantLevelChartedSpace hS' hβ
  have := Toric.isManifold_delzantLevel hS' hβ ∞
  have := Toric.contMDiffVAdd_delzantLevel hS' hβ
  obtain ⟨φ₁, hφ₁⟩ :=
    hS.exists_isToricOrbifoldIso_delzantLevel_of_labeledPolytope_eq hi hm h₁ hΔ₁ hm₁
  obtain ⟨φ₂, hφ₂⟩ :=
    hS.exists_isToricOrbifoldIso_delzantLevel_of_labeledPolytope_eq hi hm h₂ hΔ₂ hm₂
  have hZ := hS.isToricOrbifoldPresentation_delzantLevel hi hm
  exact ⟨_, (hφ₁.symm hZ h₁).trans hφ₂ hZ.surjective_hom⟩

variable {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}
  [CompactSpace (Quotient (orbitRel π₁.ker P₁))] [PreconnectedSpace (Quotient (orbitRel π₁.ker P₁))]
  [CompactSpace (Quotient (orbitRel π₂.ker P₂))] [PreconnectedSpace (Quotient (orbitRel π₂.ker P₂))]

/-- **Toric orbifolds with the same labeled moment polytope are isomorphic** (Lerman–Tolman). Let
`(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for `i = 1, 2`, present compact connected symplectic toric orbifolds
`Pᵢ / Kᵢ` for the same compact torus `T`, with integral lattice `i : N →+ 𝔱`. Suppose that they have
the same moment polytope, given by a rational simple presentation `(u, c)`, and the same labels
`m j`, the orders of the orbifold isotropy groups over the relative interiors of the facets. Then
there is a symplectic `T`-equivariant bijection `P₁ / K₁ ≃ P₂ / K₂` which matches the moment maps.

The extensions `G₁` and `G₂` of `T` are arbitrary, and so are the dimensions of `P₁` and `P₂`. -/
theorem exists_isToricOrbifoldIso_of_labeledPolytope_eq [T2Space T] {N ι : Type*}
    [AddCommGroup N] [Finite ι] {i : N →+ ET} {u : ι → N} {c : ι → ℝ} {m : ι → ℕ}
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    (hi : Toric.IsIntegralLattice i)
    (hT : ∀ τ : ET, mulInvariantExp (I := IT) (G := T) ((2 * Real.pi) • τ) = 1 ↔ τ ∈ range i)
    (hS : Toric.IsRationalSimple i u c)
    (hΔ₁ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET))
    (hΔ₂ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET))
    (hm₁ : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π₁.ker y) = m j)
    (hm₂ : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π₂.ker y) = m j) :
    ∃ φ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ := by
  have : IsMulCommutative T := ⟨⟨mul_comm⟩⟩
  -- The labels are positive, since each facet has a point of `P₁` over its relative interior.
  have hm (j) : m j ≠ 0 := by
    obtain ⟨ν, hν, hνj⟩ := hS.irredundant j
    obtain ⟨y, rfl⟩ := hΔ₁ ▸ hν
    have := h₁.finite_stabilizer_ker y
    exact hm₁ y j hνj ▸ Nat.card_pos.ne'
  have : Nonempty P₁ := range_nonempty_iff_nonempty.1 <| hΔ₁ ▸
    (hS.exists_activeSet_eq_empty hi.injective).imp fun _ ↦ And.left
  have := h₁.preconnectedSpace_torus
  -- Read both orbifolds over the torus `𝔱 / 2π i(N)`, through an isomorphism `κ` with `dκ = 1`.
  have hL (v : ET) : mulInvariantExp (I := IT) (G := T) (v : GroupLieAlgebra IT T) = 1 ↔
      v ∈ ((2 * Real.pi) • i).range := by
    have hv := hT ((2 * Real.pi)⁻¹ • v)
    rw [smul_inv_smul₀ Real.two_pi_pos.ne'] at hv
    exact hv.trans (exists_congr fun n ↦ eq_inv_smul_iff₀ Real.two_pi_pos.ne')
  have := hi.discreteTopology_range_smul (2 * Real.pi)
  obtain ⟨κ, hκ⟩ := exists_continuousMulEquiv_quotient_apply_mulInvariantExp (I := IT) hL
  let κ' : T →* Multiplicative (ET ⧸ ((2 * Real.pi) • i).range) := κ
  have hdκ := groupLieAlgebraMap_apply_eq_self_of_forall_apply_mulInvariantExp (I := IT) (κ := κ')
    κ.continuous hκ
  have hker₁ : (κ'.comp π₁).ker = π₁.ker := MonoidHom.ker_comp_of_injective _ _ κ.injective
  have hker₂ : (κ'.comp π₂).ker = π₂.ker := MonoidHom.ker_comp_of_injective _ _ κ.injective
  -- The Lie algebras of `T` and of `𝔱 / 2π i(N)` are both the model space `ET` by definition, so
  -- `μ₁` and `μ₂` are also moment maps for `𝔱 / 2π i(N)`. This is why the compatibility of the
  -- moment maps in `exists_of_comp` below is `id`.
  have h₁' := h₁.comp_continuousMulEquiv (IT' := 𝓘(ℝ, ET)) (μ' := μ₁) κ
    fun x ↦ LinearMap.ext fun v ↦ congrArg (μ₁ x) (hdκ v)
  have h₂' := h₂.comp_continuousMulEquiv (IT' := 𝓘(ℝ, ET)) (μ' := μ₂) κ
    fun x ↦ LinearMap.ext fun v ↦ congrArg (μ₂ x) (hdκ v)
  have : CompactSpace (Quotient (orbitRel (κ'.comp π₁).ker P₁)) := by rwa [hker₁]
  have : PreconnectedSpace (Quotient (orbitRel (κ'.comp π₁).ker P₁)) := by rwa [hker₁]
  have : CompactSpace (Quotient (orbitRel (κ'.comp π₂).ker P₂)) := by rwa [hker₂]
  have : PreconnectedSpace (Quotient (orbitRel (κ'.comp π₂).ker P₂)) := by rwa [hker₂]
  obtain ⟨φ, hφ⟩ := exists_isToricOrbifoldIso_quotient_of_labeledPolytope_eq h₁' h₂' hi hS hm
    hΔ₁ hΔ₂ (by rwa [hker₁]) (by rwa [hker₂])
  exact IsToricOrbifoldIso.exists_of_comp (IT := IT) (IT' := 𝓘(ℝ, ET)) (κ := κ') κ.injective
    (fun _ _ ↦ id) hφ

/-- **The classification of toric orbifolds by moment data** (Lerman–Tolman). Two compact connected
symplectic toric orbifolds `P₁ / K₁` and `P₂ / K₂` for the same compact torus `T` are isomorphic
exactly when their moment maps have the same image and, over each point of this image, their
orbifold isotropy groups have the same order. -/
theorem exists_isToricOrbifoldIso_iff
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂) :
    (∃ φ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ) ↔
    range μ₁ = range μ₂ ∧ ∀ x₁ x₂, μ₁ x₁ = μ₂ x₂ →
      Nat.card (stabilizer π₁.ker x₁) = Nat.card (stabilizer π₂.ker x₂) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨hφ.range_eq, fun x₁ x₂ hx ↦ ?_⟩, fun ⟨hrange, hcard⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Quotient.exists_rep (φ (Quotient.mk _ x₁))
    rw [hφ.natCard_stabilizer_ker_eq h₁ h₂ hy.symm]
    exact h₂.natCard_stabilizer_ker_eq ((hφ.apply_eq hy.symm).symm.trans hx)
  rcases isEmpty_or_nonempty P₁ with hP₁ | hP₁
  · have hP₂ : IsEmpty P₂ := range_eq_empty_iff.1 (hrange ▸ range_eq_empty μ₁)
    have : IsEmpty (Quotient (orbitRel π₁.ker P₁)) := Quotient.mk_surjective.isEmpty
    have : IsEmpty (Quotient (orbitRel π₂.ker P₂)) := Quotient.mk_surjective.isEmpty
    exact ⟨Equiv.equivOfIsEmpty _ _, ⟨isOrbitSpaceSymplecticMap_iff.2 fun x ↦ hP₁.elim x,
      fun _ x ↦ hP₁.elim x, fun {x} ↦ hP₁.elim x⟩⟩
  have : T2Space T := IT.t2Space_of_lieGroup ∞
  have : IsMulCommutative T := ⟨⟨mul_comm⟩⟩
  have : IsTopologicalGroup T := topologicalGroup_of_lieGroup IT ∞
  -- The facets and labels of the first orbifold are those of the second.
  obtain ⟨F, ⟨hF, hS, hΔ, m, ⟨-, hm⟩, -⟩, -⟩ := h₁.existsUnique_labeledPolytope
  have := hF.to_subtype
  have hrange' : range (fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET)) =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET) :=
    (range_comp _ μ₁).trans ((congrArg _ hrange).trans (range_comp _ μ₂).symm)
  refine h₁.exists_isToricOrbifoldIso_of_labeledPolytope_eq h₂
    (isIntegralLattice_periodLatticeMap IT T) (mulInvariantExp_two_pi_smul_eq_one_iff IT T) hS hΔ
    (hΔ.trans hrange') (fun y j ↦ hm j y) fun y j hj ↦ ?_
  obtain ⟨x, hx⟩ := hrange ▸ mem_range_self (f := μ₂) y
  rw [← hcard x y hx]
  exact hm j x (by rwa [hx])

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
