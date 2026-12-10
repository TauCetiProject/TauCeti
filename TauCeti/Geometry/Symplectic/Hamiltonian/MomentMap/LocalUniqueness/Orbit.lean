/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LinearNormalForm
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Orbit
import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Hamiltonian actions are locally determined by their linear data at an orbit

Let a compact Lie group `G` act on two symplectic manifolds `(M₁, σ₁)` and `(M₂, σ₂)`, preserving
the forms, with coadjoint-equivariant moment maps `μ₁` and `μ₂`. The linear data of a point
`x ∈ M_j` are its stabilizer `K = G_x`, its moment value `μ_j(x)` and the representation of `K` on
its symplectic slice `V = W^σ ⧸ (W ∩ W^σ)`, where `W = 𝔤 · x` is the orbit tangent space
(`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice`). This file proves that these data
determine the action near the orbit (`exists_partialDiffeomorph_apply_eq_of_symplecticSlice`, in
the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`): if `x₁ ∈ M₁` and `x₂ ∈ M₂` have the
same stabilizer and the same moment value, and their slices are identified by a `K`-equivariant
linear symplectomorphism, then a `G`-equivariant symplectomorphism `Φ` from a `G`-invariant
neighbourhood of `x₁` into `M₂`, with `Φ x₁ = x₂`, intertwines the moment maps: `μ₂ ∘ Φ = μ₁`.

This is the uniqueness statement behind the local normal form of Marle and of Guillemin and
Sternberg, and the form in which local models of Hamiltonian spaces are compared, for instance
over the faces of the moment polytope of a symplectic toric manifold. The proof has three steps.

* **Linear comparison.** The equivariant linear normal forms at `x₁` and `x₂` give a linear
  symplectomorphism `A : T_{x₁} M₁ ≃ T_{x₂} M₂` sending each orbit direction `ξ_{M₁}(x₁)` to
  `ξ_{M₂}(x₂)` and intertwining the tangent representations of `K`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousLinearEquiv_of_symplecticSlice`).
* **Moser's argument along the orbit.** Such an `A` is the differential at `x₁` of a
  `G`-equivariant symplectomorphism between invariant neighbourhoods of the two orbits
  (`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq`), built from a linear
  slice at `x₁` as in the tubular comparison of orbits. Here `K` is a compact Lie group by Cartan's
  closed-subgroup theorem, and the linear slice is a `K`-invariant complement `V` of the orbit
  tangent space (`TauCeti.exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer`),
  on which `K` acts smoothly since continuous representations of Lie groups are smooth
  (`ContRepresentation.contMDiff_apply`).
* **Matching the moment maps.** `μ₂ ∘ Φ` and `μ₁` are equivariant moment maps of the same action
  for `σ₁` which agree at `x₁`, so `Φ` restricts to an invariant neighbourhood of the orbit of
  `x₁` on which they agree
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_restrOpen_apply_eq`).

## Main results

* `exists_partialDiffeomorph_apply_eq_of_symplecticSlice`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: points with the same stabilizer, moment value
  and slice representation have equivariantly symplectomorphic neighbourhoods, by a map
  intertwining the moment maps.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin and S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics* (S. Sternberg, ed.), Reidel, 1984, 161–175.
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 7.2.
-/

public section

open Function MulAction Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [LieGroup I ∞ G] [CompactSpace G]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]

/-- **Points with the same linear data have isomorphic Hamiltonian neighbourhoods.** Let a compact
Lie group `G` act smoothly on boundaryless Hausdorff manifolds `M₁` and `M₂` with symplectic forms
`σ₁` and `σ₂`, preserving them, with coadjoint-equivariant moment maps `μ₁` and `μ₂`. Let
`x₁ ∈ M₁` and `x₂ ∈ M₂` have the same stabilizer `K` and the same moment value
`μ₁(x₁) = μ₂(x₂)`, and let `B` be a `K`-equivariant linear symplectomorphism between their
symplectic slices. Then there is a `G`-equivariant partial diffeomorphism `Φ` from a `G`-invariant
neighbourhood of `x₁` into `M₂`, with `Φ x₁ = x₂`, which pulls `σ₂` back to `σ₁` and satisfies
`μ₂ ∘ Φ = μ₁` on its source. -/
theorem exists_partialDiffeomorph_apply_eq_of_symplecticSlice
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    {μ₁ : M₁ → Dual ℝ (GroupLieAlgebra I G)} {μ₂ : M₂ → Dual ℝ (GroupLieAlgebra I G)}
    (hμ₁ : σ₁.IsEquivariantMomentMap μ₁) (hμ₂ : σ₂.IsEquivariantMomentMap μ₂)
    (hσ₁c : σ₁.IsClosed) (hσ₂c : σ₂.IsClosed) (hσ₁ : σ₁.IsNondegenerate)
    (hσ₂ : σ₂.IsNondegenerate)
    (hG₁ : ∀ g : G, SmoothForm.mpullback (fun x : M₁ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₁ = σ₁)
    (hG₂ : ∀ g : G, SmoothForm.mpullback (fun x : M₂ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₂ = σ₂)
    {x₁ : M₁} {x₂ : M₂} (hstab : stabilizer G x₁ = stabilizer G x₂) (hμ : μ₁ x₁ = μ₂ x₂)
    (B : hσ₁.SymplecticSlice (InfinitesimalAction.fundamental I G I₁ M₁) x₁ ≃ₗ[ℝ]
      hσ₂.SymplecticSlice (InfinitesimalAction.fundamental I G I₂ M₂) x₂)
    (hB : SymplecticForm.IsSymplectomorphism ((hσ₁.symplecticFormAt x₁).reduction
      ((hσ₁.symplecticFormAt x₁).orthogonal
        ((InfinitesimalAction.fundamental I G I₁ M₁).orbitTangent x₁)))
      ((hσ₂.symplecticFormAt x₂).reduction ((hσ₂.symplecticFormAt x₂).orthogonal
        ((InfinitesimalAction.fundamental I G I₂ M₂).orbitTangent x₂))) B)
    (hBK : ∀ (g : G) (hg₁ : g ∈ stabilizer G x₁) (hg₂ : g ∈ stabilizer G x₂) v,
      B (hσ₁.symplecticSliceRepresentation (fun g _ ↦ hG₁ g) ⟨g, hg₁⟩ v) =
        hσ₂.symplecticSliceRepresentation (fun g _ ↦ hG₂ g) ⟨g, hg₂⟩ (B v)) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
        σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M₁ := ContMDiffSMul.continuousSMul (I := I) (I' := I₁) ∞
  set K := stabilizer G x₁
  have hx : IsCompact (K : Set G) :=
    (isClosed_stabilizer (continuous_id.smul continuous_const)).isCompact
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hx.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞ K G :=
    d.contMDiffSMul
  have hF : finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule =
      finrank ℝ ((InfinitesimalAction.fundamental I G I₁ M₁).isotropy x₁) :=
    Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := I₁)
      BoundarylessManifold.isInteriorPoint x₁
  -- The linear slice: a `K`-invariant complement `V` of the orbit tangent space, on which `K` acts
  -- smoothly and linearly by the restricted tangent representation `ρV`.
  obtain ⟨V, ρV, hρV, hVc, hρVk⟩ :=
    exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer (I' := I₁) I hx
  let _ : DistribMulAction K V := DistribMulAction.compHom V ρV.toMonoidHom
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) 𝓘(ℝ, V) ∞
      K V := ⟨ρV.contMDiff_apply hρV⟩
  -- The linear comparison of the tangent spaces.
  obtain ⟨A, hA, hAG, hAK⟩ := hσ₁.exists_continuousLinearEquiv_of_symplecticSlice
    (fun g _ ↦ hG₁ g) (hμ₁.momentCocycle_eq_zero x₁) hx hσ₂ (fun g _ ↦ hG₂ g)
    (hμ₂.momentCocycle_eq_zero x₂) hstab hμ B hB fun k v ↦ by
      simpa using hBK k k.property (hstab ▸ k.property) v
  -- Moser's argument along the orbit realizes `A`.
  obtain ⟨Ψ, hΨx, hΨx₁, hΨG, hΨσ, -⟩ := exists_equivariant_partialDiffeomorph_mfderiv_eq hσ₁c hσ₂c
    hG₁ hG₂ (hσ₁.nondegenerate_bilinFormAt x₁) rfl (congrArg _ hstab) hF V.subtypeL
    Subtype.val_injective ((Submodule.range_subtype V).symm ▸ hVc) (fun k z ↦ hρVk k z) A
    (fun k v ↦ hAK k k.property v) hAG hA
  -- Restrict to where the moment maps agree.
  obtain ⟨Φ, hΦ0, hΦ, hΦs, hΦG, hΦμ⟩ :=
    hμ₂.exists_restrOpen_apply_eq hμ₁ Ψ hΨG hΨσ hΨx (by rw [hΨx₁, hμ])
  refine ⟨Φ, by simpa using hΦ0 1, by rw [hΦ, hΨx₁], fun g x hx ↦ ⟨hΦG g x hx, ?_⟩,
    fun x hx v w ↦ ?_, hΦμ⟩
  · rw [hΦ]
    exact (hΨG g x (hΦs hx)).2
  · rw [hΦ]
    exact hΨσ x (hΦs hx) v w

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
