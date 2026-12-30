/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Presymplectic.Orbit

/-!
# Local uniqueness of moment maps for degenerate two-forms

Let a compact Lie group `G` act on manifolds `M₁` and `M₂` preserving closed two-forms `σ₁` and
`σ₂`, with coadjoint-equivariant moment maps `μ₁` and `μ₂`. The forms may be degenerate, with null
directions along the orbits: there is a subspace `𝔨 ≤ 𝔤`, stable under the adjoint action, whose
fundamental vector fields are null directions, and at the points considered there are no others.
This is the situation on the total space of a principal bundle over a symplectic base, or of its
orbifold analogue, for instance on a level of a moment map.

This file proves that such an action is determined near an orbit by linear data at one point
(`exists_partialDiffeomorph_apply_eq_of_ker_le`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). The data of `x ∈ M_j` are its stabilizer, its
moment value, and the tangent space `T_x M_j` with the bilinear form `σ_j`, the tangent
representation of the stabilizer and the orbit directions `ξ_{M_j}(x)`, `ξ ∈ 𝔤`. If a linear
isomorphism `T_{x₁} M₁ ≃ T_{x₂} M₂` matches these data, then a `G`-equivariant diffeomorphism from
an invariant neighbourhood of `x₁` onto an open subset of `M₂` sends `x₁` to `x₂` and matches the
forms and the moment maps.

The proof combines Moser's argument along the orbit for forms with null directions along the orbits
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_apply_eq_of_ker_le`) with the
restriction to the invariant open set where the moment maps agree
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_restrOpen_apply_eq`).

For symplectic forms the linear isomorphism can be constructed from the symplectic slices; this is
the uniqueness part of the local normal form of Marle and of Guillemin and Sternberg,
`exists_partialDiffeomorph_apply_eq_of_symplecticSlice` in the same namespace.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin and S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics* (S. Sternberg, ed.), Reidel, 1984, 161–175.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 3.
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

/-- **Points with the same linear data have isomorphic neighbourhoods, for degenerate forms.** Let a
compact Lie group `G` act smoothly on boundaryless Hausdorff manifolds `M₁` and `M₂`, preserving
closed two-forms `σ₁` and `σ₂`, with coadjoint-equivariant moment maps `μ₁` and `μ₂`. Let `𝔨` be a
subspace of `𝔤`, stable under the adjoint action, whose fundamental vector fields are null
directions of `σ₁` and of `σ₂`. Let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same stabilizer and the same
moment value, and let the null directions of `σ₁` at `x₁` all come from `𝔨`. Let
`A : T_{x₁} M₁ ≃ T_{x₂} M₂` be a linear isomorphism which sends `ξ_{M₁}(x₁)` to `ξ_{M₂}(x₂)`,
intertwines the tangent representations of the stabilizer, and pulls `σ₂` back to `σ₁`. Then there
is a `G`-equivariant partial diffeomorphism `Φ` from a `G`-invariant neighbourhood of `x₁` into
`M₂`, with `Φ x₁ = x₂`, which pulls `σ₂` back to `σ₁` and satisfies `μ₂ ∘ Φ = μ₁` on its source.

For `𝔨 = 0` the forms are nondegenerate at `x₁` and `x₂`. -/
theorem exists_partialDiffeomorph_apply_eq_of_ker_le
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    {μ₁ : M₁ → Dual ℝ (GroupLieAlgebra I G)} {μ₂ : M₂ → Dual ℝ (GroupLieAlgebra I G)}
    (hμ₁ : σ₁.IsEquivariantMomentMap μ₁) (hμ₂ : σ₂.IsEquivariantMomentMap μ₂)
    (hσ₁ : σ₁.IsClosed) (hσ₂ : σ₂.IsClosed)
    (hG₁ : ∀ g : G, SmoothForm.mpullback (fun x : M₁ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₁ = σ₁)
    (hG₂ : ∀ g : G, SmoothForm.mpullback (fun x : M₂ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₂ = σ₂)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨 : ∀ (g : G), ∀ ξ ∈ 𝔨, Lie.adjointContinuousLinearMap g ξ ∈ 𝔨)
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₁ M₁ ξ x ∈
      LinearMap.ker (σ₁.bilinFormAt x))
    (h𝔨₂ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₂ M₂ ξ x ∈
      LinearMap.ker (σ₂.bilinFormAt x)) {x₁ : M₁} {x₂ : M₂}
    (hker : LinearMap.ker (σ₁.bilinFormAt x₁) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G I₁ M₁).eval x₁))
    (hstab : stabilizer G x₁ = stabilizer G x₂) (hμ : μ₁ x₁ = μ₂ x₂)
    (A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂)
    (hAK : ∀ g ∈ stabilizer G x₁, ∀ v,
      A (mfderiv I₁ I₁ (fun y : M₁ ↦ g • y) x₁ v) = mfderiv I₂ I₂ (fun y : M₂ ↦ g • y) x₂ (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ M₁ ξ x₁) =
      InfinitesimalAction.fundamental I G I₂ M₂ ξ x₂)
    (hA : ∀ v w : TangentSpace I₁ x₁, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source ∧ ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  -- Moser's argument along the orbit matches the forms.
  obtain ⟨Ψ, hΨx, hΨx₁, hΨG, hΨσ⟩ := exists_equivariant_partialDiffeomorph_apply_eq_of_ker_le hσ₁
    hσ₂ (fun g ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hG₁ g)))
    (fun g ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hG₂ g)))
    h𝔨 h𝔨₁ h𝔨₂ hker hstab A hAK hAG hA
  -- Restrict to where the moment maps agree.
  obtain ⟨Φ, hΦ0, hΦ, hΦs, hΦG, hΦμ⟩ :=
    hμ₂.exists_restrOpen_apply_eq hμ₁ Ψ hΨG (isSymplecticMapOn_iff.1 hΨσ) hΨx (by rw [hΨx₁, hμ])
  refine ⟨Φ, by simpa using hΦ0 1, by rw [hΦ, hΨx₁], fun g x hx ↦ ⟨hΦG g x hx, ?_⟩, ?_, hΦμ⟩
  · rw [hΦ]
    exact (hΨG g x (hΦs hx)).2
  · rw [hΦ]
    exact hΨσ.mono hΦs

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
