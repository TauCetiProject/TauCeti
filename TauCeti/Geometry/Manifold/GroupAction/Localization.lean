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
(`FixedPoints.subMulAction`), so its Borel construction is the product `(CPⁿ)^ι × N^T`, and the
inclusion `N^T → N` induces the restriction

`ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)`.

This file proves the localization theorem of Atiyah–Bott and Quillen for `ρ`: there are finitely
many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, independent of `n`, whose product
`e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι` kills the kernel and the
cokernel of `ρ`. This is
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul`
in the namespace `TauCeti.ComplexProjectiveSpace`:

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

* The localization theorem at the finite Borel stages for a smooth torus action on a compact
  manifold, relative to its fixed locus, in the namespace `TauCeti.ComplexProjectiveSpace`:
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul`.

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
theorem
  exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul
    : ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n))
              (FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
                (FixedPoints.smul_subMulAction (M := ι → sphere (0 : ℂ) 1) (α := N))).symm,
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
              (FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
                (FixedPoints.smul_subMulAction (M := ι → sphere (0 : ℂ) 1) (α := N))).symm,
            (by exact (continuous_totalSpaceMap _ continuous_subtypeVal).comp
                  (Homeomorph.continuous _))⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst : C((ι → ComplexProjectiveSpace n) ×
              FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) N, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  set F := FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) N
  -- An invariant open neighbourhood `W` of `N^T`, retracting onto it by an equivariant deformation.
  obtain ⟨W, hWo, -, hWK, hFW, r, hr, Γ, hΓ⟩ :=
    exists_deformation_fixedPoints_subset_of_compactSpace I IK (K := ι → sphere (0 : ℂ) 1)
      (O := Set.univ (α := N)) isOpen_univ (Set.subset_univ _)
  have hF (x : F) : (x : N) ∈ MulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N :=
    MulAction.mem_fixedPoints.2 (FixedPoints.mem_subMulAction.1 x.property)
  -- `V` is `W` as an invariant subset: its carrier is `W`, so `↥V` and `↥W` agree by definition,
  -- and `r`, `Γ` and `inclusion hFW`, given on `W`, are applied to points of `V` directly.
  let V : SubMulAction (ι → sphere (0 : ℂ) 1) N := ⟨W, fun t y hy ↦ (hWK t y).2 hy⟩
  -- The inclusion `i : F → V` and the retraction `r' : V → F` are equivariant: the action on `F`
  -- is trivial, and `r` commutes with the action because the deformation does at time `0`.
  let i : F →[ι → sphere (0 : ℂ) 1] V :=
    { toFun x := ⟨x, hFW (hF x)⟩
      map_smul' t x := by
        rw [FixedPoints.smul_subMulAction]
        exact Subtype.ext (FixedPoints.mem_subMulAction.1 x.property t).symm }
  have hr0 (w : W) : (r w : N) = Γ (0, w) := by
    rw [Γ.apply_zero, ContinuousMap.comp_apply, ContinuousMap.inclusion_apply_coe]
  let r' : V →[ι → sphere (0 : ℂ) 1] F :=
    { toFun w := ⟨r w, FixedPoints.mem_subMulAction.2 (MulAction.mem_fixedPoints.1 (r w).property)⟩
      map_smul' t w := by
        rw [FixedPoints.smul_subMulAction]
        refine Subtype.ext ((hr0 _).trans ((hΓ 0 t w ((hWK t w).2 w.property)).trans ?_))
        rw [← hr0]
        exact MulAction.mem_fixedPoints.1 (r w).property t }
  -- On underlying points of `N`, `i` is the identity and `r'` is `r`, by definition.
  have hi (x : F) : (i x : N) = x := rfl
  have hr' (w : V) : (r' w : N) = r w := rfl
  have hic : Continuous i := continuous_subtypeVal.subtype_mk _
  have hr'c : Continuous r' := (continuous_subtypeVal.comp r.continuous).subtype_mk _
  have hiV : V.subtype.comp i = F.subtype := MulActionHom.ext fun x ↦ hi x
  have hir : (ContinuousMap.inclusion hFW).comp r = (⟨i ∘ r', hic.comp hr'c⟩ : C(V, V)) :=
    ContinuousMap.ext fun w ↦ Subtype.ext <| by
      simp only [ContinuousMap.comp_apply, ContinuousMap.inclusion_apply_coe,
        ContinuousMap.coe_mk, Function.comp_apply, hi, hr']
  have hri (x : F) : r' (i x) = x :=
    Subtype.ext ((hr' _).trans (congrArg Subtype.val (hr ⟨x, hF x⟩)))
  -- The deformation `Γ`, read on `V`, joins `i ∘ r'` to the identity and commutes with the action.
  let Γ' : Homotopy (⟨i ∘ r', hic.comp hr'c⟩ : C(V, V)) (ContinuousMap.id V) :=
    Γ.toHomotopy.cast hir rfl
  have hΓ' (p : unitInterval × V) : (Γ' p : N) = Γ p :=
    congrArg Subtype.val (ContinuousMap.Homotopy.cast_apply _ hir rfl p)
  have hΓV (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (w : V) :
      Γ' (s, t • w) = t • Γ' (s, w) :=
    Subtype.ext <| by rw [SubMulAction.val_smul, hΓ', hΓ']; exact hΓ s t w _
  -- The result is stated with `V.subtype.comp i`, which is the inclusion `F.subtype`.
  simpa only [hiV] using
    exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul V hWo
      (fun v hv ↦ hFW hv) FixedPoints.smul_subMulAction i r' hic hr'c hri Γ' hΓV

end TauCeti.ComplexProjectiveSpace
