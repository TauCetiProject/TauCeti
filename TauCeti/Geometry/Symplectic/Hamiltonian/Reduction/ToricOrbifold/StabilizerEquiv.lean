/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Polytope
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.WeightBasis
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LabeledLattice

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
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isOpenQuotientMap_isotropy`).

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
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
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
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G'] [T2Space G']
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

/-- Two open quotient homomorphisms whose kernels correspond under an isomorphism `φ` of their
sources have isomorphic targets. -/
private theorem exists_continuousMulEquiv_of_isOpenQuotientMap {V V' A A' : Type*}
    [AddCommGroup V] [TopologicalSpace V] [AddCommGroup V'] [TopologicalSpace V']
    [Group A] [TopologicalSpace A] [Group A'] [TopologicalSpace A']
    {Φ : V →+ Additive A} {Φ' : V' →+ Additive A'} (hΦ : IsOpenQuotientMap Φ)
    (hΦ' : IsOpenQuotientMap Φ') (φ : V ≃+ V') (hφ : Continuous φ) (hφ' : Continuous φ.symm)
    (hker : ∀ v, Φ v = 0 ↔ Φ' (φ v) = 0) :
    ∃ θ : A ≃ₜ* A', ∀ v, θ (Φ v).toMul = (Φ' (φ v)).toMul := by
  have hmap : Φ.ker.map (φ : V →+ V') = Φ'.ker := by
    ext v'
    obtain ⟨v, rfl⟩ := φ.surjective v'
    simp [hker]
  let θ : Additive A ≃+ Additive A' :=
    (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ.surjective).symm.trans
      ((QuotientAddGroup.congr _ _ φ hmap).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective Φ' hΦ'.surjective))
  have hθ (v) : θ (Φ v) = Φ' (φ v) := by
    have hv : (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ.surjective).symm (Φ v) =
      (v : V ⧸ Φ.ker) := (AddEquiv.symm_apply_eq _).2 rfl
    simp only [θ, AddEquiv.trans_apply, hv]
    rfl
  have hθc : Continuous θ := hΦ.isQuotientMap.continuous_iff.2 <|
    (hΦ'.continuous.comp hφ).congr fun v ↦ (hθ v).symm
  have hθc' : Continuous θ.symm := hΦ'.isQuotientMap.continuous_iff.2 <|
    (hΦ.continuous.comp hφ').congr fun v ↦ by
      rw [comp_apply, comp_apply, eq_comm, AddEquiv.symm_apply_eq, hθ, φ.apply_symm_apply]
  exact ⟨{ MulEquiv.toAdditive.symm θ with
    continuous_toFun := hθc
    continuous_invFun := hθc' }, hθ⟩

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
  obtain ⟨Φ, hΦ, hΦe⟩ := h.exists_isOpenQuotientMap_isotropy x
  obtain ⟨Φ', hΦ', hΦe'⟩ := h'.exists_isOpenQuotientMap_isotropy x'
  -- Both isotropy algebras are mapped onto the span of the normals of the facets through `μ x`.
  obtain ⟨e, he⟩ := h.exists_linearEquiv_isotropy_span hΔ x
  obtain ⟨e', he'⟩ := h'.exists_linearEquiv_isotropy_span hΔ' x'
  let φ : (InfinitesimalAction.fundamental I G IP P).isotropy x ≃ₗ[ℝ]
      (InfinitesimalAction.fundamental I' G' IP' P').isotropy x' :=
    (e.trans (LinearEquiv.ofEq _ _ (by rw [hx]))).trans e'.symm
  have hφ (ξ) : (π'.groupLieAlgebraMap I' IT (φ ξ) : ET) = π.groupLieAlgebraMap I IT ξ :=
    (he' _).symm.trans ((congrArg Subtype.val (e'.apply_symm_apply _)).trans (he ξ))
  -- The kernels of both exponential maps are given by the labelled lattice.
  have hker (ξ) : Φ ξ = 0 ↔ Φ' (φ ξ) = 0 := by
    obtain ⟨η, rfl⟩ : ∃ η, (2 * Real.pi) • η = ξ := ⟨_, smul_inv_smul₀ Real.two_pi_pos.ne' ξ⟩
    have h1 : Φ ((2 * Real.pi) • η) = 0 ↔
        (π.groupLieAlgebraMap I IT η : ET) ∈ i '' Toric.labeledActiveLattice i u c m
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) := by
      rw [← toMul_eq_one, ← Subtype.val_injective.eq_iff]
      exact (Eq.congr_left (hΦe _)).trans
        (h.mulInvariantExp_two_pi_smul_eq_one_iff_mem_labeledActiveLattice hi hT hS hΔ hm
          η.property)
    have h2 : Φ' ((2 * Real.pi) • φ η) = 0 ↔
        (π'.groupLieAlgebraMap I' IT (φ η) : ET) ∈ i '' Toric.labeledActiveLattice i u c m
        (LinearMap.toContinuousLinearMap (μ' x') : StrongDual ℝ ET) := by
      rw [← toMul_eq_one, ← Subtype.val_injective.eq_iff]
      exact (Eq.congr_left (hΦe' _)).trans
        (h'.mulInvariantExp_two_pi_smul_eq_one_iff_mem_labeledActiveLattice hi hT hS hΔ' hm'
          (φ η).property)
    rw [map_smul φ, h1, h2, hφ, hx]
  obtain ⟨θ, hθ⟩ := exists_continuousMulEquiv_of_isOpenQuotientMap hΦ hΦ' φ.toAddEquiv
    φ.toContinuousLinearEquiv.continuous φ.toContinuousLinearEquiv.symm.continuous hker
  refine ⟨θ, fun g ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hΦ.surjective (Additive.ofMul g)
  obtain rfl : (Φ ξ).toMul = g := congrArg Additive.toMul hξ
  rw [hθ, hΦe, hΦe', π.map_mulInvariantExp h.contMDiff_hom, π'.map_mulInvariantExp h'.contMDiff_hom]
  exact congrArg _ (hφ ξ)

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
