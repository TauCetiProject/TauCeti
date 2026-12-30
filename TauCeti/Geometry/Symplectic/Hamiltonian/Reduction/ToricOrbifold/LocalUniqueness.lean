/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Presymplectic

/-!
# Local uniqueness of symplectic toric orbifolds

Let `P₁` and `P₂` present symplectic toric orbifolds `P₁ / K` and `P₂ / K` of a torus `T`, for the
same extension `π : G → T` with kernel `K`, as in
`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`. This file proves that the two presentations are
isomorphic near points `x₁` and `x₂` with the same linear data
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_partialDiffeomorph_apply_eq`): if `x₁`
and `x₂` have the same stabilizer in `G` and the same moment value, and a linear isomorphism of
their tangent spaces matches the two-forms, the tangent representations of the stabilizer and the
orbit directions, then a `G`-equivariant diffeomorphism from an invariant neighbourhood of `x₁` onto
an open subset of `P₂` sends `x₁` to `x₂` and matches the two-forms and the moment maps. This is a
statement about the presentations: the map which it induces between open subsets of the orbifolds
is not considered here.

This is a local step in the theorem of Lerman and Tolman that a compact connected symplectic toric
orbifold is determined by its labelled moment polytope: isomorphisms over small open subsets of the
polytope are obtained at the points of each fibre of the moment map, and are then glued.

The forms on `P₁` and `P₂` are degenerate, with the orbit directions of `K` as null directions, so
the comparison is that of moment maps for degenerate forms
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_partialDiffeomorph_apply_eq_of_ker_le`) for
the kernel of `dπ`, which is stable under the adjoint action. The group `G` is assumed to be
compact, as for the torus `(S¹)^ι` of Delzant's construction and for `U(n) × T` acting on the bundle
of unitary frames.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008.
-/

public section

open Function MulAction Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G P₁] [ContMDiffSMul I I₁ ∞ G P₁]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G P₂] [ContMDiffSMul I I₂ ∞ G P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {σ₂ : SmoothTwoForm I₂ P₂} {π : G →* T}
  {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}

omit [FiniteDimensional ℝ ET] in
/-- **Local uniqueness of toric orbifold presentations.** Let a compact Lie group `G` with a
homomorphism `π` onto a torus `T` act on `P₁` and `P₂`, and let `(σ₁, μ₁)` and `(σ₂, μ₂)` make them
presentations of symplectic toric orbifolds. Let `x₁ ∈ P₁` and `x₂ ∈ P₂` have the same stabilizer in
`G` and the same moment value, and let `A : T_{x₁} P₁ ≃ T_{x₂} P₂` be a linear isomorphism which
sends `ξ_{P₁}(x₁)` to `ξ_{P₂}(x₂)` for every `ξ ∈ 𝔤`, intertwines the tangent representations of the
stabilizer, and pulls `σ₂` back to `σ₁`. Then there is a `G`-equivariant partial diffeomorphism `Φ`
from a `G`-invariant neighbourhood of `x₁` into `P₂`, with `Φ x₁ = x₂`, which pulls `σ₂` back to
`σ₁` and satisfies `μ₂ ∘ Φ = μ₁` on its source. -/
theorem exists_partialDiffeomorph_apply_eq [I.Boundaryless] [CompactSpace G] [I₁.Boundaryless]
    [I₂.Boundaryless]
    (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂)
    {x₁ : P₁} {x₂ : P₂} (hstab : stabilizer G x₁ = stabilizer G x₂) (hμ : μ₁ x₁ = μ₂ x₂)
    (A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂)
    (hAK : ∀ g ∈ stabilizer G x₁, ∀ v,
      A (mfderiv I₁ I₁ (fun y : P₁ ↦ g • y) x₁ v) = mfderiv I₂ I₂ (fun y : P₂ ↦ g • y) x₂ (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ P₁ ξ x₁) =
      InfinitesimalAction.fundamental I G I₂ P₂ ξ x₂)
    (hA : ∀ v w : TangentSpace I₁ x₁, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ P₁ P₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source ∧ ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  -- The kernel of `π` acts properly, so `P₁` and `P₂` are Hausdorff.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := h₁.properSMul_ker
  have := h₂.properSMul_ker
  have : T2Space P₁ := t2Space_of_properSMul_of_t1Group (G := π.ker)
  have : T2Space P₂ := t2Space_of_properSMul_of_t1Group (G := π.ker)
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  have : LieGroup IT 1 T := .of_le (n := ∞) (by simp)
  -- The kernel of `dπ` is stable under the adjoint action, as `dπ ∘ Ad_g = Ad_{π g} ∘ dπ`.
  have hAd (g : G) (ξ : GroupLieAlgebra I G)
      (hξ : ξ ∈ LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap) :
      Lie.adjointContinuousLinearMap g ξ ∈
        LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ ⊢
    rw [π.groupLieAlgebraMap_adjointContinuousLinearMap (I := IT) (J := I), hξ, map_zero]
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦμ⟩ :=
    h₁.isEquivariantMomentMap.exists_partialDiffeomorph_apply_eq_of_ker_le
      h₂.isEquivariantMomentMap h₁.isClosed h₂.isClosed h₁.mpullback_smul h₂.mpullback_smul hAd
      (fun ξ hξ x ↦ (h₁.ker_bilinFormAt x).ge ⟨ξ, hξ, InfinitesimalAction.eval_apply _ _ _⟩)
      (fun ξ hξ x ↦ (h₂.ker_bilinFormAt x).ge ⟨ξ, hξ, InfinitesimalAction.eval_apply _ _ _⟩)
      (h₁.ker_bilinFormAt_le x₁) hstab (by rw [hμ]) A hAK hAG hA
  -- `dπ` is surjective, so the moment maps agree when their pullbacks along `dπ` do.
  exact ⟨Φ, hx, hΦx, hΦG, hΦσ, fun x hx ↦
    (LinearMap.cancel_right h₁.surjective_groupLieAlgebraMap).1 (hΦμ x hx)⟩

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
