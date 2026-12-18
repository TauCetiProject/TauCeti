/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Map
public import TauCeti.Topology.VectorBundle.Associated.LinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Smooth linear maps of associated bundles

The continuous linear map of associated fibres descended from an equivariant continuous linear map
of the models (`TauCeti.AssociatedBundle.continuousLinearMap`) preserves `C^n` families in the
associated total spaces (`ContMDiff.associatedBundleContinuousLinearMap`), so it acts on smooth
sections. For associated vector bundles it is a `C^n` section of the Hom bundle
(`TauCeti.AssociatedBundle.contMDiff_continuousLinearMap`), for every `n`: in the preferred charts
it is the constant model map. In particular multiplication by a fixed scalar of a larger field
acting linearly on the model, such as multiplication by `i` on a complex associated bundle, is a
`C^n` endomorphism field (`TauCeti.AssociatedBundle.contMDiff_of_apply_eq_smul`).

These statements compare the existing bundle charts; smoothness of the associated bundles
themselves is supplied separately by smooth principal transitions and smooth actions.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, §10.7.
-/

public section

open Bundle TauCeti TauCeti.AssociatedBundle
open scoped Manifold ContDiff

variable {n : ℕ∞ω} {𝕜 B G F₁ F₂ M : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [DistribMulAction G F₁] [SMulCommClass G 𝕜 F₁] [ContinuousSMul G F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [DistribMulAction G F₂] [SMulCommClass G 𝕜 F₂] [ContinuousSMul G F₂]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  (L : F₁ →L[𝕜] F₂) (hL : ∀ (g : G) v, L (g • v) = g • L v)
  {f : M → B} {v : ∀ x, AssociatedBundle G P F₁ (f x)} {s : Set M} {x₀ : M}

namespace TauCeti.AssociatedBundle

variable [VectorBundle 𝕜 F₁ (AssociatedBundle G P F₁)]
  [VectorBundle 𝕜 F₂ (AssociatedBundle G P F₂)]

/-- The descended linear maps form a `C^n` section of the Hom bundle. -/
theorem contMDiff_continuousLinearMap :
    ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun b ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) b (continuousLinearMap (P := P) L hL b)) :=
  TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ L) fun _ _ hb _ ↦
      inCoordinates_continuousLinearMap L hL (by simpa only [baseSet_trivializationAt] using hb)

/-- **Multiplication by a scalar is a smooth endomorphism field.** If `G` acts on `F₁` linearly over
a normed `𝕜`-algebra `𝕜'`, as on a complex representation with `𝕜 = ℝ` and `𝕜' = ℂ`, then a field
of `𝕜`-linear maps of the associated fibres acting by multiplication by a fixed `c : 𝕜'` is a `C^n`
section of the Hom bundle: it is the descent of multiplication by `c` on the model. -/
theorem contMDiff_of_apply_eq_smul {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F₁] [IsScalarTower 𝕜 𝕜' F₁] [SMulCommClass G 𝕜' F₁] (c : 𝕜')
    {J : ∀ b, AssociatedBundle G P F₁ b →L[𝕜] AssociatedBundle G P F₁ b}
    (hJ : ∀ b v, J b v = c • v) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₁)) n
      (fun b ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁) b (J b)) := by
  let L : F₁ →L[𝕜] F₁ := (c • ContinuousLinearMap.id 𝕜' F₁).restrictScalars 𝕜
  have hL (g : G) (w : F₁) : L (g • w) = g • L w := by
    simp [L, smul_comm g c w]
  -- `J` is the descent of `L`: both act by `c` on the classes `[p, w]`.
  have hJL : J = continuousLinearMap (P := P) L hL := by
    funext b
    ext v
    obtain ⟨p, w, rfl⟩ := exists_mk v
    rw [hJ, continuousLinearMap_mk, ← mk_smul_scalar]
    simp [L]
  rw [hJL]
  exact contMDiff_continuousLinearMap L hL

end TauCeti.AssociatedBundle

/-- A descended linear map preserves families `C^n` within a set at a point. -/
theorem ContMDiffWithinAt.associatedBundleContinuousLinearMap
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))) s x₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
        TotalSpace F₂ (AssociatedBundle G P F₂))) s x₀ := by
  simpa only [coe_continuousLinearMap] using
    (hv.associatedBundleMap ⟨L, hL⟩ L.contDiff.contMDiff.contMDiffAt)

/-- A descended linear map preserves families `C^n` at a point. -/
theorem ContMDiffAt.associatedBundleContinuousLinearMap
    (hv : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))) x₀) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
        TotalSpace F₂ (AssociatedBundle G P F₂))) x₀ := by
  simpa only [coe_continuousLinearMap] using
    (ContMDiffAt.associatedBundleMap ⟨L, hL⟩ L.contDiff.contMDiff.contMDiffAt hv)

/-- A descended linear map preserves families `C^n` on a set. -/
theorem ContMDiffOn.associatedBundleContinuousLinearMap
    (hv : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
        TotalSpace F₂ (AssociatedBundle G P F₂))) s := by
  simpa only [coe_continuousLinearMap] using
    (hv.associatedBundleMap ⟨L, hL⟩ L.contDiff.contMDiff)

/-- A descended linear map preserves `C^n` families, including smooth sections. -/
theorem ContMDiff.associatedBundleContinuousLinearMap
    (hv : ContMDiff IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁)))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
        TotalSpace F₂ (AssociatedBundle G P F₂))) := by
  simpa only [coe_continuousLinearMap] using
    (ContMDiff.associatedBundleMap ⟨L, hL⟩ L.contDiff.contMDiff hv)
