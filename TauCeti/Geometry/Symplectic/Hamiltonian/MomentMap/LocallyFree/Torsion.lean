/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer.Torsion
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Topology.Maps.Proper.DualBasis

/-!
# Characters are torsion on the stabilizers of a regular level

Let a compact Lie group `G` act smoothly on a manifold `M` with a moment map `μ : M → 𝔤*` which is
proper when read in a basis of `𝔤`, and let `c₀` be a regular value of `μ`. The level `μ⁻¹(c₀)` is
compact, and the action on it is locally free
(`TauCeti.SmoothTwoForm.IsMomentMap.isotropy_fundamental_eq_bot_of_forall_differential_surjective`),
so its stabilizers are finite and every continuous character `χ : G → U(1)` has a nonzero power
trivial on all of them. This is the hypothesis under which the orbifold line bundle of `χ` over the
reduced space `μ⁻¹(c₀) ⧸ G` has a rational first Chern class
(`TauCeti.OrbitCircle.rationalFirstChernClass`).

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.isTorsionOnStabilizers_of_differential_surjective`: every
  character is torsion on the stabilizers of a regular level of a proper moment map.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀]

/-- **Characters are torsion on the stabilizers of a regular level.** Let `c₀` be a regular value of
a moment map which is proper when read in a basis of `𝔤`, and let the equivariant smooth embedding
`i₀ : P₀ → M` present the level `μ⁻¹(c₀)`. The action on the compact manifold `P₀` is locally free,
so every continuous character of `G` has a nonzero power trivial on all stabilizers of `P₀`, and
hence a rational first Chern class over the reduced orbifold `P₀ ⧸ G`. -/
theorem isTorsionOnStabilizers_of_differential_surjective
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) {κ : Type*}
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x = c₀ → Surjective (h.differential x)) {i₀ : P₀ → M}
    (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
    (hi₀μ : range i₀ = μ ⁻¹' {c₀}) (χ : G →ₜ* Circle) : IsTorsionOnStabilizers P₀ χ := by
  have := hi₀.isEmbedding.t2Space
  have : CompactSpace P₀ :=
    b.compactSpace_of_isInducing_of_range_eq hμp hi₀.isEmbedding.isInducing hi₀μ
  exact .of_isotropy_eq_bot I I' (h.isotropy_fundamental_eq_bot_of_forall_differential_surjective
    (hi₀.contMDiff.mdifferentiable (by simp)) hi₀G
      fun p ↦ hreg _ (hi₀μ.subset (mem_range_self p))) χ

end TauCeti.SmoothTwoForm.IsMomentMap
