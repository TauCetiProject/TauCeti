/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.VectorBundle.Associated.Basic

/-!
# Smoothness of sections under maps of associated bundles over a change of structure group

Let `φ : P → Q` be a smooth map of fibres from a principal `G`-bundle to a principal `H`-bundle, and
let `L : F ≃ F'` be a `𝕜`-linear equivalence of model fibres. Suppose that a family of maps
`Ψ : P ×_G F → Q ×_H F'` is given in frames by `Ψ [p, v] = [φ p, L v]`. Then a section `σ` of
`P ×_G F` is smooth at a point exactly when `Ψ σ` is
(`TauCeti.AssociatedBundle.contMDiffAt_comp_iff_of_apply_mk_eq_mk`).

For `𝕜 = ℝ` only real linearity of `L` is used, so this covers conjugate-linear maps of complex
bundles such as charge conjugation of spinors, `[p, ψ] ↦ [[p, 1], j ψ]`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §10.
-/

public section

open Bundle Filter Manifold MulOpposite TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap homeomorph fiberwiseMap_homeomorph)
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {n : ℕ∞ω} {𝕜 B G H F F' : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners 𝕜 EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH n H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [DistribMulAction G F] [ContinuousSMul G F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [DistribMulAction H F'] [ContinuousSMul H F']
  [ContMDiffSMul IH 𝓘(𝕜, F') n H F']

/-- **Smoothness of sections is invariant under maps of associated bundles.** Let `φ : P → Q` be a
`C^n` map of fibres of principal bundles and `L : F ≃ F'` a linear equivalence. If
`Ψ [p, v] = [φ p, L v]`, then the section `Ψ σ` is `C^n` at `x` if and only if `σ` is. -/
theorem contMDiffAt_comp_iff_of_apply_mk_eq_mk
    {φ : ∀ b, P b → Q b}
    (hφ : ContMDiff (IB.prod IG) (IB.prod IH) n (fiberwiseMap (F := G) (F' := H) φ))
    (L : F ≃L[𝕜] F') {Ψ : ∀ b, AssociatedBundle G P F b → AssociatedBundle H Q F' b}
    (hΨ : ∀ b (p : P b) (v : F), Ψ b (mk G p v) = mk H (φ b p) (L v))
    {σ : ∀ b, AssociatedBundle G P F b} {x : B} :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F')) n (fun b ↦ TotalSpace.mk' F' b (Ψ b (σ b))) x ↔
      ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun b ↦ TotalSpace.mk' F b (σ b)) x := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  -- Near `x`, `σ = [s, w]` with `s` the preferred section of `P` at `x`, and `Ψ σ = [φ s, L w]`
  -- has coordinate `h • L w`, with `h` the coordinate of `φ s`.
  set w : B → F := fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2
  set h : B → H := fun y ↦
    (trivializationAt H Q x ⟨y, φ y ((trivializationAt G P x).symm y 1)⟩).2
  have hh : ContMDiffAt IB IH n h x :=
    (ManifoldTotalSpace.contMDiffAt_iff.1 (((hφ _).comp x
      (ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm x 1)).congr_of_eventuallyEq
        (.of_forall fun y ↦ (fiberwiseMap_homeomorph φ _).symm))).2
  have hcoord : (fun y ↦ (trivializationAt F' (AssociatedBundle H Q F') x ⟨y, Ψ y (σ y)⟩).2) =ᶠ[𝓝 x]
      fun y ↦ h y • L (w y) := by
    filter_upwards [eventually_eq_mk_symm_one_trivializationAt_snd
      (mem_baseSet_trivializationAt G P x) σ, (trivializationAt H Q x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt H Q x)] with y hy hyQ
    rw [hy, hΨ, trivializationAt_mk_snd hyQ]
  rw [contMDiffAt_section_iff, contMDiffAt_section_iff, hcoord.contMDiffAt_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ hh.smul (L.contDiff.contMDiff.contMDiffAt.comp x hw)⟩
  refine (L.symm.contDiff.contMDiff.contMDiffAt.comp x (hh.inv.smul hw)).congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)
  simp [w]

end TauCeti.AssociatedBundle
