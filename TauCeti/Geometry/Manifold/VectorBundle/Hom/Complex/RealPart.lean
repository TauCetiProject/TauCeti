/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Basic
public import TauCeti.Topology.Algebra.Module.Complexification.RealPart
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The bundle of complex-linear maps into a complexified real bundle

Let `V` be a complex vector bundle and `L` a real vector bundle over the same real manifold. The
complex vector bundle `Hom_ℂ(V, ℂ ⊗ L)` with fibres `V x →L[ℂ] ℂ ⊗[ℝ] L x` is a smooth real vector
bundle (`TauCeti.instContMDiffVectorBundleHomComplexification`), and taking real parts of the
values,

`Hom_ℂ(V, ℂ ⊗ L) ≅ Hom_ℝ(V, L)`, `ℓ ↦ Re ∘ ℓ`,

fibrewise the isomorphism `TauCeti.homRealPartEquiv`, is a smooth isomorphism of real vector
bundles (`TauCeti.contMDiff_homRealPartEquiv`, `TauCeti.contMDiff_homRealPartEquiv_symm`): in the
preferred frames it is constant. For `L` the density line it identifies the real-linear dual
densities of a complex bundle with the complex-linear ones.

## Main declarations

* `TauCeti.instContMDiffVectorBundleHomComplexification`: `Hom_ℂ(V, ℂ ⊗ L)` is a smooth real vector
  bundle.
* `TauCeti.contMDiff_homRealPartEquiv`, `TauCeti.contMDiff_homRealPartEquiv_symm`: taking real
  parts is a smooth isomorphism from `Hom_ℂ(V, ℂ ⊗ L)` onto `Hom_ℝ(V, L)`.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

variable {B F G : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V L : B → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)] [∀ x, TopologicalSpace (L x)]
  [TopologicalSpace (TotalSpace G L)] [FiberBundle G L] [VectorBundle ℝ G L]
  [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] L x)] [∀ x, IsComplexificationTopology (L x)]

/-- The bundle `Hom_ℂ(V, ℂ ⊗ L)` is a real vector bundle, by restriction of scalars. -/
instance instVectorBundleRealHomComplexification :
    VectorBundle ℝ (F →L[ℂ] Complexification G) (fun x ↦ V x →L[ℂ] ℂ ⊗[ℝ] L x) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] {n : ℕ∞ω}

/-- The bundle `Hom_ℂ(V, ℂ ⊗ L)` is a `C^n` real vector bundle when `V` and `L` are. -/
instance instContMDiffVectorBundleHomComplexification
    [ContMDiffVectorBundle n F V IB] [ContMDiffVectorBundle n G L IB] :
    ContMDiffVectorBundle n (F →L[ℂ] Complexification G) (fun x ↦ V x →L[ℂ] ℂ ⊗[ℝ] L x) IB :=
  ContMDiffVectorBundle.continuousLinearMap_restrictScalars

section Smooth

variable [∀ x, ContinuousSMul ℂ (V x)]

variable (F G) in
/-- The model of taking real parts: `ℓ ↦ re ∘ ℓ` on the model fibres. -/
private def homReModel : (F →L[ℂ] Complexification G) ≃L[ℝ] (F →L[ℝ] G) :=
  let : TopologicalSpace (ℂ ⊗[ℝ] G) := complexificationTopology G
  let e : (F →L[ℂ] Complexification G) ≃L[ℂ] (F →L[ℂ] ℂ ⊗[ℝ] G) :=
    (ContinuousLinearEquiv.refl ℂ F).arrowCongr (tensorContinuousLinearEquivComplexification G).symm
  (e.restrictScalars' ℝ).trans homRealPartEquiv

private theorem homReModel_apply (ℓ : F →L[ℂ] Complexification G) (v : F) :
    homReModel F G ℓ v = Complexification.reCLM G (ℓ v) := by
  let : TopologicalSpace (ℂ ⊗[ℝ] G) := complexificationTopology G
  simp [homReModel]

/-- In the preferred frames, taking real parts is the constant map `ℓ ↦ re ∘ ℓ`. -/
private theorem homRealPartEquiv_inFrame {a x : B}
    (hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt G L a).baseSet)
    (ℓ : V x →L[ℂ] ℂ ⊗[ℝ] L x) :
    (trivializationAt (F →L[ℝ] G) (fun x ↦ V x →L[ℝ] L x) a ⟨x, homRealPartEquiv ℓ⟩).2 =
      homReModel F G ((trivializationAt (F →L[ℂ] Complexification G)
        (fun x ↦ V x →L[ℂ] ℂ ⊗[ℝ] L x) a ⟨x, ℓ⟩).2) := by
  ext v
  rw [homReModel_apply, hom_trivializationAt_apply, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates_eq hx.1 hx.2,
    ContinuousLinearMap.inCoordinates_eq hx.1
      (by simpa only [baseSet_trivializationAt_complexification] using hx.2)]
  simp [trivializationAt_complexification, Trivialization.coe_linearMapAt_of_mem _ hx.2]

/-- **Taking real parts is smooth**: `ℓ ↦ Re ∘ ℓ` is a `C^n` map from the total space of
`Hom_ℂ(V, ℂ ⊗ L)` to that of `Hom_ℝ(V, L)`, for every `n`. -/
theorem contMDiff_homRealPartEquiv :
    ContMDiff (IB.prod 𝓘(ℝ, F →L[ℂ] Complexification G)) (IB.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun p : TotalSpace (F →L[ℂ] Complexification G) (fun x ↦ V x →L[ℂ] ℂ ⊗[ℝ] L x) ↦
        TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] L x) p.proj
          (homRealPartEquiv p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun _ ↦ homRealPartEquiv)
    (homReModel F G : (F →L[ℂ] Complexification G) →L[ℝ] F →L[ℝ] G) fun _ _ hx ℓ ↦
      homRealPartEquiv_inFrame (by simpa only [hom_trivializationAt_baseSet,
        baseSet_trivializationAt_complexification] using hx.1) ℓ

/-- **The complex-linear map with a given real part depends smoothly on it**: the inverse
`r ↦ (v ↦ 1 ⊗ r v - i ⊗ r (i v))` of taking real parts is a `C^n` map from the total space of
`Hom_ℝ(V, L)` to that of `Hom_ℂ(V, ℂ ⊗ L)`, for every `n`. -/
theorem contMDiff_homRealPartEquiv_symm :
    ContMDiff (IB.prod 𝓘(ℝ, F →L[ℝ] G)) (IB.prod 𝓘(ℝ, F →L[ℂ] Complexification G)) n
      (fun p : TotalSpace (F →L[ℝ] G) (fun x ↦ V x →L[ℝ] L x) ↦
        TotalSpace.mk' (F →L[ℂ] Complexification G) (E := fun x ↦ V x →L[ℂ] ℂ ⊗[ℝ] L x) p.proj
          (homRealPartEquiv.symm p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun _ ↦ homRealPartEquiv.symm)
    ((homReModel F G).symm : (F →L[ℝ] G) →L[ℝ] F →L[ℂ] Complexification G) fun _ _ hx r ↦ by
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.eq_symm_apply,
        ← homRealPartEquiv_inFrame (by simpa only [hom_trivializationAt_baseSet,
          baseSet_trivializationAt_complexification] using hx.2),
        ContinuousLinearEquiv.apply_symm_apply]

end Smooth

end TauCeti
