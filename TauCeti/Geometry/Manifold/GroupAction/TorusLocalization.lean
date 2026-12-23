/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Localization

/-!
# The localization theorem for smooth torus actions

Let the torus `T = (S¹)^ι` act smoothly on a compact Hausdorff boundaryless manifold `N`, and let
`ETₙ ×_T N → (CPⁿ)^ι` be its `n`-th finite Borel construction
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). The torus acts trivially on its fixed locus `N^T`
(`SubMulAction.fixedPoints`), whose Borel construction is the product `(CPⁿ)^ι × N^T`, and the
inclusion of `N^T` induces the restriction

`ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)`.

This file proves the localization theorem of Atiyah–Bott and Quillen for `ρ`: there are finitely
many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, with product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral
cohomology ring of `(CPⁿ)^ι`, such that for every `n` the kernel and the cokernel of `ρ` are killed
by `e`. The theorem is, in the namespace `TauCeti.ComplexProjectiveSpace`,
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul'`:

* if `ρ y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T N → (CPⁿ)^ι`;
* every class `z` of `(CPⁿ)^ι × N^T` has `pr₁^* e * z` in the image of `ρ`.

The weights do not depend on `n`. Here `c ∈ H²(CPⁿ; ℤ)` is the first Chern class of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`) and `pᵢ : (CPⁿ)^ι → CPⁿ` are the
projections, so `∑ᵢ aᵢ pᵢ^* c` is the first Chern class of the line of the character
`t ↦ ∏ᵢ tᵢ ^ aᵢ`. The statement is integral and holds at each finite stage. It is the
finite-stage form of localization: at each stage `e` is nilpotent (when there is a nonzero weight),
and only after passing to the limit over `n` does inverting the weights identify the equivariant
cohomology of `N` with that of `N^T`. This file does not construct that limit (the stable
equivariant cohomology) or its localization at the weights.

It is the case `K = T` of the theorem for a torus acting through the smooth action of a compact
Lie group `K`, from which it is deduced; that theorem is, in the same namespace,
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul`.

The theorem for a continuous action of `T` on a compact Hausdorff space
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
namespace `TauCeti.ComplexProjectiveSpace`) asks for an invariant open neighbourhood `V` of the
fixed locus with an equivariant deformation retraction onto a space `F` with trivial action. For a
smooth action the fixed locus `F = N^T` itself has one: the normal exponential map of `N^T` for an
invariant Riemannian metric, obtained by averaging over the compact group `T`, gives an invariant
tube around `N^T` whose fibre scaling commutes with the action
(`TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`). The fixed locus may have
components of different dimensions.

The smooth structure on `T` is any one for which `T` is a manifold and the action is smooth, such
as the product of the circles `sphere (0 : ℂ) 1`. The Borel construction only uses the continuity
of the action, which smoothness implies (`ContMDiffSMul.continuousSMul`).

## Main results

*
  `exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul'`,
  in the namespace `TauCeti.ComplexProjectiveSpace`: the localization theorem for a smooth torus
  action on a compact manifold, relative to its fixed locus, at the finite Borel stages.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter VI, §2 (equivariant tubular neighbourhoods).
-/

public section

noncomputable section

open Bundle ContinuousMap Manifold Metric TauCeti.AssociatedBundle
open scoped ContDiff

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [ChartedSpace HT (ι → sphere (0 : ℂ) 1)]
  [IsManifold IT ∞ (ι → sphere (0 : ℂ) 1)]
  [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]

variable (IT I) in
include IT I in
/-- **The localization theorem for smooth torus actions.** Let the torus `T = (S¹)^ι` act smoothly
on a compact Hausdorff boundaryless manifold `N`, and let `N^T` be its fixed locus. Then there are
finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, with product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the
integral cohomology ring of `(CPⁿ)^ι`, such that for every `n` the restriction
`ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)` along the map of Borel constructions
`(CPⁿ)^ι × N^T → ETₙ ×_T N` has kernel and cokernel killed by `e`:

* if `ρ y = 0`, then `π^* e * y = 0`;
* for every class `z` of `(CPⁿ)^ι × N^T`, the product `pr₁^* e * z` lies in the image of `ρ`.

The weights do not depend on `n`. The continuity of the action, needed to form the Borel
construction, follows from its smoothness (`ContMDiffSMul.continuousSMul`). This is the case
`K = T` of the theorem for a torus acting through a compact Lie group `K`,
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul`.
-/
theorem
exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul'
    [ContMDiffSMul IT I ∞ (ι → sphere (0 : ℂ) 1) N] :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      let ρ := TopCat.singularCohomologyAlgHom (k := ℤ)
        (TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n))
            (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype ∘
            (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n))
              SubMulAction.fixedPoints.smul_eq_self).symm,
          (continuous_totalSpaceMap _ continuous_subtypeVal).comp (Homeomorph.continuous _)⟩)
      (∀ y, ρ y = 0 →
        TopCat.singularCohomologyAlgHom
          (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) N)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, ρ y = TopCat.singularCohomologyAlgHom
          (TopCat.ofHom (ContinuousMap.fst : C((ι → ComplexProjectiveSpace n) ×
            SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N, _)))
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                2 (hopfLineFirstChernClass n)))).prod * z :=
  exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul
    I IT (N := N) (K := ι → sphere (0 : ℂ) 1) id (fun _ _ ↦ rfl) subset_rfl

end TauCeti.ComplexProjectiveSpace
