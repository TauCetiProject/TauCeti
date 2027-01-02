/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Classification
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Lift
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension

/-!
# Lifting a principal bundle by lifting its transition cocycle

Let `φ : G →* H` be a smooth homomorphism of Lie groups and `P` a smooth principal `H`-bundle. If
the transition functions of `P` on an open cover are the images under `φ` of a smooth `G`-valued
cocycle, then `P` lifts along `φ` (`TauCeti.PrincipalBundle.LiftsAlong.of_cocycle`): the principal
`G`-bundle glued from the cocycle has extension of structure group along `φ` with the same
transition functions as `P`, so the two are isomorphic.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.2 and Corollary 10.8 (principal bundles are described by cocycles, and isomorphic bundles by
  cohomologous cocycles).
-/

public section

open Bundle Manifold MulOpposite Set
open TauCeti.ManifoldTotalSpace
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

universe u

variable {B H : Type*} {G : Type u}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [ContinuousMul G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H] [ContinuousMul H]
  {P : B → Type*} [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
  [ContMDiffFiberBundle ∞ H P IB IH]

/-- **A principal bundle lifts as soon as its transition cocycle does.** Let `P` be a principal
`H`-bundle trivialized over the members of an open cover `U` of the base, and let `φ : G →* H` be a
smooth homomorphism. If the transition functions of `P` are the images under `φ` of a smooth
`G`-valued cocycle on `U`, then `P` lifts along `φ`: the lift is glued from that cocycle. -/
theorem LiftsAlong.of_cocycle {ι : Type*} {U : ι → Set B} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ b, ∃ i, b ∈ U i) (e : ι → Trivialization H (π H P))
    [∀ i, MemTrivializationAtlas (e i)] (heU : ∀ i, U i ⊆ (e i).baseSet)
    {φ : G →* H} (hφ : ContMDiff IG IH ∞ φ) {d : ι → ι → B → G}
    (hd : IsContMDiffGroupCocycle IB IG ∞ U d)
    (hde : ∀ i j, ∀ b ∈ U i ∩ U j, φ (d i j b) = (e i).coordChange (e j) b 1) :
    LiftsAlong IB IG IH P φ := by
  choose indexAt hindex using hcov
  let Z := fiberBundleCoreOfGroupCocycle U d hd.mul_eq G hU indexAt hindex hd.continuousOn
  have := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IB IG G U d hd.mul_eq hU indexAt
    hindex hd.continuousOn hd.contMDiffOn
  have hφc : Continuous φ := hφ.continuous
  have := Extend.contMDiffFiberBundle (n := ∞) (P := Z.Fiber) (IB := IB) (hρ := hφc) IG hφ
  -- Over the cover by the `U (indexAt b)`, the extension of `Z` along `φ` and `P` have the same
  -- transition cocycle.
  let V (b : B) : Set B := U (indexAt b)
  have hVP (b : B) : V b ⊆ (e (indexAt b)).baseSet := heU _
  have hVZ (b : B) : V b ⊆ (trivializationAt H (Extend Z.Fiber φ hφc) b).baseSet := by
    simp [V, Z]
  obtain ⟨ψ, hψ, hψs⟩ := (NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant
    (IB := IB) (IG := IH) (n := ∞) (fun b ↦ trivializationAt H (Extend Z.Fiber φ hφc) b) hVZ
    (fun b ↦ hU (indexAt b)) (fun b ↦ e (indexAt b)) hVP fun b ↦ ⟨b, hindex b⟩).1 <|
      NonabelianCechH1.mk_eq_mk_iff.2 (.of_eqOn fun b b' x hx ↦ by
        rw [Extend.coordChange_trivializationAt φ hφc (by simpa [Z] using hx.1)
          (by simpa [Z] using hx.2), mul_one, ← hde _ _ x hx]
        congr 1
        rw [trivializationAt_fiberBundleCoreOfGroupCocycle,
          trivializationAt_fiberBundleCoreOfGroupCocycle,
          fiberBundleCoreOfGroupCocycle_localTriv_coordChange U d hd.mul_eq G hU indexAt hindex
            hd.continuousOn _ _ hx, smul_eq_mul, mul_one])
  refine liftsAlong_iff.2 ⟨Z.Fiber, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    fiberwiseMap (F := G) (F' := H) fun b p ↦ ψ b (Extend.inl φ hφc p), ?_, ?_, ?_⟩
  · exact (hψs.comp (Extend.contMDiff_inl hφc hφ)).congr <|
      congrFun (fiberwiseMap_comp (F' := H) (fun b ↦ ψ b) fun b p ↦ Extend.inl φ hφc p)
  · exact fun g x ↦ fiberwiseMap_smul (f := fun g : Gᵐᵒᵖ ↦ op (φ g.unop))
      (fun b p g ↦ by rw [← op_unop g, Extend.inl_smul, hψ, unop_op]) (op g) x
  · exact proj_fiberwiseMap _

end TauCeti.PrincipalBundle
