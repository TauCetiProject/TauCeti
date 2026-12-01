/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quotient.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Determinant

/-!
# Compatibility of quotient bundle descent with determinants

For vector bundles over `M ⧸ G`, quotient descent preserves `C^m` regularity (`m ≤ n`) of
scalar endomorphism determinants (`ContMDiff.orbitRelQuotientLift_det`), characterizes
automorphisms of finite-rank bundles
(`TauCeti.exists_bundleDiffeomorph_orbitRelQuotientRec_iff_contMDiff_and_det_ne_zero`), and
commutes with `TauCeti.DetBundle.map` between equal-rank bundles
(`TauCeti.DetBundle.map_orbitRelQuotientRec`,
`ContMDiff.section_detBundle_map_orbitRelQuotientRec`,
`ContMDiff.totalSpaceMap_detBundle_map_orbitRelQuotientRec`).

## References
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapters 14 and 21.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

section Manifold

variable {G M 𝕜 E H : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M] {m n : ℕ∞ω} [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold I n M] [ContMDiffConstSMul I n G M] [CompleteSpace 𝕜] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : MulAction.orbitRel.Quotient G M → Type*}
  [∀ q, AddCommGroup (V q)] [∀ q, Module 𝕜 (V q)] [∀ q, TopologicalSpace (V q)]
  [∀ q, IsTopologicalAddGroup (V q)] [∀ q, ContinuousSMul 𝕜 (V q)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {φ : ∀ x : M, V (Quotient.mk (MulAction.orbitRel G M) x) →L[𝕜]
    V (Quotient.mk (MulAction.orbitRel G M) x)}

/-- Over a complete field, if an invariant endomorphism family `φ` is `C^m` upstairs (`m ≤ n`), the
scalar descent of `x ↦ (φ x).det` is a `C^m` function on `M ⧸ G`. -/
theorem _root_.ContMDiff.orbitRelQuotientLift_det
    (hφ_smooth : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] F)) m (fun x ↦ TotalSpace.mk' (F →L[𝕜] F)
      (E := fun q ↦ V q →L[𝕜] V q) (Quotient.mk (MulAction.orbitRel G M) x) (φ x)))
    (hφ : ∀ (g : G) (x : M), φ (g • x) ≍ φ x) (hm : m ≤ n) :
    ContMDiff I 𝓘(𝕜) m (MulAction.orbitRelQuotientLift (fun x ↦ (φ x).det)
      (MulAction.apply_smul_eq (fun _ (A : _ →L[𝕜] _) ↦ A.det) hφ)) :=
  (contMDiff_orbitRelQuotientLift_iff hm).2 hφ_smooth.clm_bundle_det

/-- For a finite-rank vector bundle over `M ⧸ G`, `MulAction.orbitRelQuotientRec φ hφ` underlies a
`C^m` automorphism of `TotalSpace F V` (`m ≤ n`) iff `φ` is a `C^m` section of the pulled-back
endomorphism bundle and `(φ x).det ≠ 0` for every `x : M`. -/
theorem exists_bundleDiffeomorph_orbitRelQuotientRec_iff_contMDiff_and_det_ne_zero
    [FiniteDimensional 𝕜 F] {hφ : ∀ (g : G) (x : M), φ (g • x) ≍ φ x} (hm : m ≤ n) :
    (∃ Φ : TotalSpace F V ≃ₘ^m⟮I.prod 𝓘(𝕜, F), I.prod 𝓘(𝕜, F)⟯ TotalSpace F V,
        ⇑Φ = fun p ↦ TotalSpace.mk' F p.proj
          (MulAction.orbitRelQuotientRec (V := fun q ↦ V q →L[𝕜] V q) φ hφ p.proj p.snd)) ↔
      ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] F)) m (fun x ↦ (TotalSpace.mk' (F →L[𝕜] F) x (φ x) :
          TotalSpace (F →L[𝕜] F) (⇑(⟨Quotient.mk _, continuous_quotient_mk'⟩ :
            C(M, MulAction.orbitRel.Quotient G M)) *ᵖ (fun q ↦ V q →L[𝕜] V q)))) ∧
        ∀ x : M, (φ x).det ≠ 0 := by
  rw [exists_bundleDiffeomorph_iff_contMDiff_and_det_ne_zero,
    contMDiff_totalSpaceMap_orbitRelQuotientRec_iff hm]
  exact and_congr_right fun _ ↦
    MulAction.forall_orbitRelQuotientRec_iff (ht := hφ) (fun q (T : V q →L[𝕜] V q) ↦ T.det ≠ 0)

end Manifold

section DetBundleMap

section Pure

variable {G X 𝕜 F₁ F₂ : Type*} [Group G] [MulAction G X] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₁ V₂ : MulAction.orbitRel.Quotient G X → Type*}
  [∀ q, AddCommGroup (V₁ q)] [∀ q, Module 𝕜 (V₁ q)] [∀ q, TopologicalSpace (V₁ q)]
  [∀ q, AddCommGroup (V₂ q)] [∀ q, Module 𝕜 (V₂ q)] [∀ q, TopologicalSpace (V₂ q)]

/-- `TauCeti.DetBundle.map`, the induced map on degree-`r` exterior powers
(`r = Module.finrank 𝕜 F₁`), commutes with quotient descent `MulAction.orbitRelQuotientRec`. When
`V₁` and `V₂` are vector bundles with finite-dimensional model fibres `F₁` and `F₂`, `r` is their
common finite fibre rank and this is functoriality of determinant lines under descent. -/
theorem DetBundle.map_orbitRelQuotientRec (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    {φ : ∀ x : X, V₁ (Quotient.mk (MulAction.orbitRel G X) x) →L[𝕜]
      V₂ (Quotient.mk (MulAction.orbitRel G X) x)}
    (hφ : ∀ (g : G) (x : X), φ (g • x) ≍ φ x) (q : MulAction.orbitRel.Quotient G X) :
    DetBundle.map hr (MulAction.orbitRelQuotientRec (V := fun q ↦ V₁ q →L[𝕜] V₂ q) φ hφ q) =
      MulAction.orbitRelQuotientRec
        (V := fun q ↦ DetBundle 𝕜 F₁ V₁ q →L[𝕜] DetBundle 𝕜 F₂ V₂ q)
        (fun x ↦ DetBundle.map hr (φ x))
        (MulAction.apply_smul_heq (fun q (A : V₁ q →L[𝕜] V₂ q) ↦ DetBundle.map hr A) hφ) q :=
  MulAction.apply_orbitRelQuotientRec (fun q (A : V₁ q →L[𝕜] V₂ q) ↦ DetBundle.map hr A) hφ q

end Pure

variable {G M 𝕜 E H : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M] {m n : ℕ∞ω} [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold I n M] [ContMDiffConstSMul I n G M] [CompleteSpace 𝕜] {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {V₁ V₂ : MulAction.orbitRel.Quotient G M → Type*}
  [∀ q, AddCommGroup (V₁ q)] [∀ q, Module 𝕜 (V₁ q)] [∀ q, TopologicalSpace (V₁ q)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [∀ q, AddCommGroup (V₂ q)] [∀ q, Module 𝕜 (V₂ q)] [∀ q, TopologicalSpace (V₂ q)]
  [∀ q, IsTopologicalAddGroup (V₂ q)] [∀ q, ContinuousSMul 𝕜 (V₂ q)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]

/-- If an invariant Hom-bundle family `φ` between equal-rank bundles is `C^m` upstairs (`m ≤ n`),
the descent of `x ↦ DetBundle.map hr (φ x)` is a `C^m` Hom-bundle section between the determinant
line bundles over `M ⧸ G`. -/
theorem _root_.ContMDiff.section_detBundle_map_orbitRelQuotientRec
    (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    {φ : ∀ x : M, V₁ (Quotient.mk (MulAction.orbitRel G M) x) →L[𝕜]
      V₂ (Quotient.mk (MulAction.orbitRel G M) x)}
    (hφ_smooth : ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) m (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun q ↦ V₁ q →L[𝕜] V₂ q) (Quotient.mk (MulAction.orbitRel G M) x) (φ x)))
    (hφ : ∀ (g : G) (x : M), φ (g • x) ≍ φ x) (hm : m ≤ n) :
    ContMDiff I (I.prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) m (fun q ↦ TotalSpace.mk' (𝕜 →L[𝕜] 𝕜)
      (E := fun q ↦ DetBundle 𝕜 F₁ V₁ q →L[𝕜] DetBundle 𝕜 F₂ V₂ q) q
      (MulAction.orbitRelQuotientRec
        (V := fun q ↦ DetBundle 𝕜 F₁ V₁ q →L[𝕜] DetBundle 𝕜 F₂ V₂ q)
        (fun x ↦ DetBundle.map hr (φ x))
        (MulAction.apply_smul_heq (fun q (A : V₁ q →L[𝕜] V₂ q) ↦ DetBundle.map hr A) hφ) q)) :=
  (contMDiff_section_orbitRelQuotientRec_iff hm).2 (hφ_smooth.detBundle_map hr)

/-- If an invariant Hom-bundle family `φ` between equal-rank bundles is `C^m` upstairs (`m ≤ n`),
the descent of `x ↦ DetBundle.map hr (φ x)` induces a `C^m` map of determinant total spaces over
`M ⧸ G`. -/
theorem _root_.ContMDiff.totalSpaceMap_detBundle_map_orbitRelQuotientRec
    (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    {φ : ∀ x : M, V₁ (Quotient.mk (MulAction.orbitRel G M) x) →L[𝕜]
      V₂ (Quotient.mk (MulAction.orbitRel G M) x)}
    (hφ_smooth : ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) m (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun q ↦ V₁ q →L[𝕜] V₂ q) (Quotient.mk (MulAction.orbitRel G M) x) (φ x)))
    (hφ : ∀ (g : G) (x : M), φ (g • x) ≍ φ x) (hm : m ≤ n) :
    ContMDiff (I.prod 𝓘(𝕜)) (I.prod 𝓘(𝕜)) m
      (fun p : TotalSpace 𝕜 (DetBundle 𝕜 F₁ V₁) ↦ TotalSpace.mk' 𝕜 p.proj
        (MulAction.orbitRelQuotientRec
          (V := fun q ↦ DetBundle 𝕜 F₁ V₁ q →L[𝕜] DetBundle 𝕜 F₂ V₂ q)
          (fun x ↦ DetBundle.map hr (φ x))
          (MulAction.apply_smul_heq (fun q (A : V₁ q →L[𝕜] V₂ q) ↦ DetBundle.map hr A) hφ)
          p.proj p.snd)) :=
  (contMDiff_hom_bundle_iff (IB := I) _).1
    (hφ_smooth.section_detBundle_map_orbitRelQuotientRec hr hφ hm)

end DetBundleMap

end TauCeti
