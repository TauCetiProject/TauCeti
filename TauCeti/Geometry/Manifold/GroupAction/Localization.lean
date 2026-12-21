/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract
public import TauCeti.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization.FixedLocus

/-!
# The localization theorem for smooth torus actions at the finite Borel stages

Let the torus `T = (S¹)^ι` act smoothly on a compact boundaryless manifold `N`, and let
`ETₙ ×_T N → (CPⁿ)^ι` be the `n`-th finite Borel construction
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). The fixed locus `N^T` carries the trivial action
(`SubMulAction.fixedPoints`), so its Borel construction is the product `(CPⁿ)^ι × N^T`, and the
inclusion `N^T → N` induces the restriction

`ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)`.

This file proves the localization theorem of Atiyah–Bott and Quillen for `ρ`: there are finitely
many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, independent of `n`, whose product
`e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι` kills the kernel and the
cokernel of `ρ` (`exists_forall_ne_zero_mul_eq_zero_and_exists_eq_fst_mul_of_contMDiffSMul`, in the
namespace `TauCeti.ComplexProjectiveSpace`):

* if `ρ y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T N → (CPⁿ)^ι`;
* every class `z` of `(CPⁿ)^ι × N^T` has `pr₁^* e * z` in the image of `ρ`.

Here `c ∈ H²(CPⁿ; ℤ)` is the first Chern class of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`) and `pᵢ : (CPⁿ)^ι → CPⁿ` are the
projections, so `∑ᵢ aᵢ pᵢ^* c` is the first Chern class of the line of the character
`t ↦ ∏ᵢ tᵢ ^ aᵢ`. The statement is integral and holds at each finite stage; the stable equivariant
cohomology and its localization at the weights are not constructed here.

The torus may carry any smooth structure making its action on `N` smooth; no metric on `N` is
given. The fixed locus may have components of different dimensions.

The theorem for an arbitrary compact Hausdorff `T`-space holds once the fixed locus is an
equivariant deformation retract of an invariant open neighbourhood
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
namespace `TauCeti.ComplexProjectiveSpace`). For a smooth action of a compact Lie group, the
normal exponential of the fixed locus for an invariant metric supplies such a neighbourhood
(`TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`), and this file feeds the one
into the other.

## Main results

* `exists_forall_ne_zero_mul_eq_zero_and_exists_eq_fst_mul_of_contMDiffSMul`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: the localization theorem at the finite Borel stages for a
  smooth torus action on a compact manifold, relative to its fixed locus.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter VI, §2.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric TauCeti.AssociatedBundle
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (ι → sphere (0 : ℂ) 1)]
  [IsManifold IK ∞ (ι → sphere (0 : ℂ) 1)]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [MulAction (ι → sphere (0 : ℂ) 1) N]
  [ContMDiffSMul IK I ∞ (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]

include IK I in
/-- **The localization theorem for smooth torus actions at the finite Borel stages.** Let the
torus `T = (S¹)^ι` act smoothly on a compact boundaryless manifold `N`, with fixed locus `N^T`.
Then there are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, with product
`e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι`, such that for every `n` the
restriction `ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)` along the map of Borel constructions
`(CPⁿ)^ι × N^T → ETₙ ×_T N` of the inclusion of the fixed locus has kernel and cokernel killed
by `e`:

* if `ρ y = 0`, then `π^* e * y = 0`;
* for every class `z` of `(CPⁿ)^ι × N^T`, the product `pr₁^* e * z` lies in the image of `ρ`.

The weights do not depend on `n`. The continuity of the action follows from its smoothness
(`ContMDiffSMul.continuousSMul`); it is a separate instance argument because the Borel
constructions in the statement are formed from it. -/
theorem exists_forall_ne_zero_mul_eq_zero_and_exists_eq_fst_mul_of_contMDiffSMul :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n))
              (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
                (SubMulAction.smul_fixedPoints (M := ι → sphere (0 : ℂ) 1) (α := N))).symm,
            (by exact (continuous_totalSpaceMap _ continuous_subtypeVal).comp
                  (Homeomorph.continuous _))⟩) y = 0 →
        TopCat.singularCohomologyAlgHom
          (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) N)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n))
              (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
                (SubMulAction.smul_fixedPoints (M := ι → sphere (0 : ℂ) 1) (α := N))).symm,
            (by exact (continuous_totalSpaceMap _ continuous_subtypeVal).comp
                  (Homeomorph.continuous _))⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst : C((ι → ComplexProjectiveSpace n) ×
              SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  set F := SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N
  -- An invariant open neighbourhood `W` of the fixed locus with an equivariant deformation
  -- retraction onto it, from the normal exponential of an invariant metric.
  obtain ⟨W, hWo, -, hWK, hFW, r, hr, Γ, hΓ⟩ :=
    exists_deformation_fixedPoints_subset_of_compactSpace I IK (K := ι → sphere (0 : ℂ) 1)
      (O := Set.univ (α := N)) isOpen_univ (Set.subset_univ _)
  have hF (x : F) : (x : N) ∈ MulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N :=
    MulAction.mem_fixedPoints.2 (SubMulAction.mem_fixedPoints.1 x.property)
  let V : SubMulAction (ι → sphere (0 : ℂ) 1) N := ⟨W, fun t y hy ↦ (hWK t y).2 hy⟩
  -- The inclusion `i : F → V` and the retraction `r' : V → F` are equivariant: the action on `F`
  -- is trivial, and `r` commutes with the action because the deformation does at time `0`.
  let i : F →[ι → sphere (0 : ℂ) 1] V :=
    { toFun x := ⟨x, hFW (hF x)⟩
      map_smul' t x := by
        rw [SubMulAction.smul_fixedPoints]
        exact Subtype.ext (SubMulAction.mem_fixedPoints.1 x.property t).symm }
  have hr0 (w : W) : (r w : N) = Γ (0, w) := by
    rw [Γ.apply_zero]
    rfl
  let r' : V →[ι → sphere (0 : ℂ) 1] F :=
    { toFun w := ⟨r w, SubMulAction.mem_fixedPoints.2 (MulAction.mem_fixedPoints.1 (r w).property)⟩
      map_smul' t w := by
        rw [SubMulAction.smul_fixedPoints]
        refine Subtype.ext ((hr0 _).trans ((hΓ 0 t w ((hWK t w).2 w.property)).trans ?_))
        rw [← hr0]
        exact MulAction.mem_fixedPoints.1 (r w).property t }
  have hri (x : F) : (r ⟨x, hFW (hF x)⟩ : N) = x := congrArg Subtype.val (hr ⟨x, hF x⟩)
  exact exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul V hWo
    (fun v hv ↦ hFW hv) SubMulAction.smul_fixedPoints i r' (continuous_subtypeVal.subtype_mk _)
    ((continuous_subtypeVal.comp r.continuous).subtype_mk _) (fun x ↦ Subtype.ext (hri x))
    (Γ.toHomotopy.cast (ContinuousMap.ext fun _ ↦ rfl) rfl) fun s t w ↦ Subtype.ext (hΓ s t w _)

end TauCeti.ComplexProjectiveSpace
