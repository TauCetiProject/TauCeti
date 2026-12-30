/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.WeightBasis
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LabeledLattice
import TauCeti.Topology.Algebra.ContinuousMonoidHom.EquivOfKerEq

/-!
# Comparing the isotropy groups of two toric orbifolds with the same labelled polytope

Consider two presentations of symplectic toric orbifolds
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`) for the same compact torus `T`: extensions
`π : G → T` and `π' : G' → T`, acting on manifolds `P` and `P'` with moment maps `μ` and `μ'`.
Suppose that both orbifolds are compact and connected, and that they have the same moment polytope,
with the same labels on its facets. This file proves that if `μ x = μ' x'`, then the stabilizers
`G_x` and `G'_{x'}` are isomorphic as topological groups over `T`. The groups `G` and `G'`
themselves need not be isomorphic.

An isomorphism of the stabilizers over `T` is needed to compare the slice representations at `x` and
`x'`, and so to show that the two orbifolds are locally isomorphic over the polytope, in the
uniqueness theorem of Lerman and Tolman.

## The proof

The isotropy algebras `𝔤_x` and `𝔤'_{x'}` are both mapped isomorphically onto the span of the
normals of the facets through `μ x`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_linearEquiv_isotropy_span`). The
resulting isomorphism between them preserves the period lattices, which are both given by the
labelled normals
(see `TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LabeledLattice`),
and `G_x` and `G'_{x'}` are the quotients of their Lie algebras by these lattices
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isOpenQuotientMap_isotropy`), so they
are identified by `ContinuousAddEquiv.ofSurjectiveOfKerEq`.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_continuousMulEquiv_stabilizer`: the
  isomorphism of stabilizers over `T`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 6
  and 7.
-/

public section

noncomputable section

open Filter Function Module MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  [CompactSpace T] [T2Space T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {EP' HP' : Type*} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [FiniteDimensional ℝ EP']
  [TopologicalSpace HP'] {IP' : ModelWithCorners ℝ EP' HP'} [IP'.Boundaryless]
  {P' : Type*} [TopologicalSpace P'] [ChartedSpace HP' P'] [IsManifold IP' ∞ P']
  [MulAction G' P'] [ContMDiffSMul I' IP' ∞ G' P']
  {σ' : SmoothTwoForm IP' P'} {π' : G' →* T} {μ' : P' → Dual ℝ (GroupLieAlgebra IT T)}

variable [CompactSpace (Quotient (orbitRel π'.ker P'))]
  [PreconnectedSpace (Quotient (orbitRel π'.ker P'))]
  [CompactSpace (Quotient (orbitRel π.ker P))]
  [PreconnectedSpace (Quotient (orbitRel π.ker P))]
  {N ι : Type*} [AddCommGroup N] {i : N →+ ET} {u : ι → N} {c : ι → ℝ} {m : ι → ℕ}

/-- **The isotropy groups of a toric orbifold are determined by its labelled moment polytope.** Let
two toric orbifold presentations, by extensions `π : G → T` and `π' : G' → T` of the same compact
torus acting on manifolds `P` and `P'`, have compact and connected orbifolds and the same moment
polytope, with the same labels. If `μ x = μ' x'`, then the stabilizers `G_x` and `G'_{x'}` are
isomorphic as topological groups over `T`. -/
theorem exists_continuousMulEquiv_stabilizer [Finite ι]
    (h : σ.IsToricOrbifoldPresentation I π μ) (h' : σ'.IsToricOrbifoldPresentation I' π' μ')
    (hi : Toric.IsIntegralLattice i)
    (hT : ∀ τ : ET, mulInvariantExp (I := IT) (G := T) ((2 * Real.pi) • τ) = 1 ↔ τ ∈ range i)
    (hS : Toric.IsRationalSimple i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))
    (hΔ' : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ' y) : StrongDual ℝ ET))
    (hm : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π.ker y) = m j)
    (hm' : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ' y) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π'.ker y) = m j)
    {x : P} {x' : P'} (hx : μ x = μ' x') :
    ∃ θ : stabilizer G x ≃ₜ* stabilizer G' x', ∀ g, π' (θ g : G') = π (g : G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space G' := I'.t2Space_of_lieGroup ∞
  obtain ⟨Φ, hΦ, hΦe⟩ := h.exists_isOpenQuotientMap_isotropy x
  obtain ⟨Φ', hΦ', hΦe'⟩ := h'.exists_isOpenQuotientMap_isotropy x'
  -- Both isotropy algebras are mapped onto the span of the normals of the facets through `μ x`.
  obtain ⟨e, he⟩ := h.exists_linearEquiv_isotropy_span hΔ x
  obtain ⟨e', he'⟩ := h'.exists_linearEquiv_isotropy_span hΔ' x'
  let φ : (InfinitesimalAction.fundamental I G IP P).isotropy x ≃ₗ[ℝ]
      (InfinitesimalAction.fundamental I' G' IP' P').isotropy x' :=
    (e.trans (LinearEquiv.ofEq _ _ (by rw [hx]))).trans e'.symm
  -- `GroupLieAlgebra IT T` is `ET` by definition.
  have hφ (ξ) : (π'.groupLieAlgebraMap I' IT (φ ξ) : ET) = π.groupLieAlgebraMap I IT ξ :=
    (he' _).symm.trans ((congrArg Subtype.val (e'.apply_symm_apply _)).trans (he ξ))
  -- `Φ' ∘ φ` is an open quotient map with the same kernel as `Φ`: both kernels are given by the
  -- labelled lattice.
  let Ψ := Φ'.comp φ.toLinearMap.toAddMonoidHom
  have hΨe (ξ) : Ψ ξ = Φ' (φ ξ) := by
    rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap]
  have hΨ : IsOpenQuotientMap Ψ :=
    hΦ'.comp φ.toContinuousLinearEquiv.toHomeomorph.isOpenQuotientMap
  have hker : Φ.ker = Ψ.ker := by
    ext ξ
    obtain ⟨η, rfl⟩ : ∃ η, (2 * Real.pi) • η = ξ := ⟨_, smul_inv_smul₀ Real.two_pi_pos.ne' ξ⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hΨe, map_smul φ,
      h.map_two_pi_smul_eq_zero_iff_mem_labeledActiveLattice hi hT hS hΔ hm hΦe,
      h'.map_two_pi_smul_eq_zero_iff_mem_labeledActiveLattice hi hT hS hΔ' hm' hΦe', hφ, hx]
  let θ := ContinuousAddEquiv.ofSurjectiveOfKerEq Φ Ψ (hΦ.isOpenMap.isStrictMap hΦ.continuous)
    hΦ.surjective (hΨ.isOpenMap.isStrictMap hΨ.continuous) hΨ.surjective hker
  -- `Additive (stabilizer G x)` is `stabilizer G x` as a topological space.
  refine ⟨{ MulEquiv.toAdditive.symm θ.toAddEquiv with
    continuous_toFun := θ.continuous
    continuous_invFun := θ.symm.continuous }, fun g ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := hΦ.surjective (Additive.ofMul g)
  have hθ : θ (Φ ξ) = Φ' (φ ξ) :=
    (ContinuousAddEquiv.ofSurjectiveOfKerEq_apply _ _ _ _ _ _ _ ξ).trans (hΨe ξ)
  -- The isomorphism of stabilizers is `θ`, read multiplicatively.
  change π' ((θ (Φ ξ)).toMul : G') = π ((Φ ξ).toMul : G)
  rw [hθ, hΦe, hΦe', π.map_mulInvariantExp h.contMDiff_hom, π'.map_mulInvariantExp h'.contMDiff_hom]
  -- `GroupLieAlgebra IT T` is `ET` by definition.
  exact congrArg _ (hφ ξ)

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
