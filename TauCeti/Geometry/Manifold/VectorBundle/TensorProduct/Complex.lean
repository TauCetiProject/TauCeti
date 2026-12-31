/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars

/-!
# Smooth complex tensor products over a real base

Let `E₁` and `E₂` be finite-rank complex vector bundles over a real manifold `B` whose underlying
real bundles are `C^n`. Their complex tensor product `x ↦ E₁ x ⊗[ℂ] E₂ x`, with its real structure
obtained by restricting scalars, is a `C^n` vector bundle in its usual tensor-product atlas
(`ContMDiffVectorBundle.tensorProduct_restrictScalars`), and the pointwise pure tensor of two `C^n`
sections is a `C^n` section of it (`ContMDiffWithinAt.tmul_section_complex` and its variants).

The `C^n` tensor-product bundle `ContMDiffVectorBundle.tensorProduct` requires the fibres to be
vector spaces over the field of the base model, so over a real base it only covers real tensor
products. A complex vector bundle over a real manifold, such as a Hermitian bundle on which a
complex elliptic operator acts, is instead read as a real `C^n` bundle whose fibres also carry a
complex structure with complex-linear transitions, as for the complex Hom bundle
(`ContMDiffVectorBundle.continuousLinearMap_restrictScalars`). This file supplies the tensor
products of such bundles.

The complex coordinate changes of such a bundle are `C^n` as maps into the complex-linear
operators of the model fibre (`contMDiffOn_coordChangeL_complex`). The coordinate changes of
the tensor product are the projective tensor products of these
(`Bundle.Pretrivialization.tensorProductCoordChange`), a bounded complex-bilinear and hence real
analytic operation on pairs of operators
(`ContinuousLinearMap.bilinearRestrictScalars`), so they are `C^n` as well
(`TauCeti.contMDiffOn_tensorProductCoordChange_complex`). Pure tensors of sections are read
in the same way in the tensor-product charts, so their regularity needs no real structure on the
two bundles.

The real vector space structure of `E₁ x ⊗[ℂ] E₂ x` given by `TensorProduct.leftModule`, by real
scalars acting on the first factor, makes the complex tensor product bundle a real vector bundle
(`TauCeti.instVectorBundleProjectiveTensorComplex`). It is `C^n` when `E₁` and `E₂` are, by the
instance `ContMDiffVectorBundle.tensorProduct_restrictScalars`, which holds for every real vector
bundle structure on the complex tensor product.

## Main results

* `TauCeti.contMDiffOn_tensorProductCoordChange_complex`: the complex tensor-product coordinate
  changes of two `C^n` complex bundles over a real base are `C^n`.
* `ContMDiffVectorBundle.tensorProduct_restrictScalars`: the complex tensor product of two `C^n`
  complex bundles over a real base is a `C^n` vector bundle.
* `ContMDiffWithinAt.tmul_section_complex`, `ContMDiffAt.tmul_section_complex`,
  `ContMDiffOn.tmul_section_complex`, `ContMDiff.tmul_section_complex`: pure tensors of `C^n`
  sections are `C^n`. `MDifferentiableAt.tmul_section_complex` is the version for differentiability.

## References

* J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Chapter 10 (tensor products of vector
  bundles).
* R. O. Wells, *Differential Analysis on Complex Manifolds* (3rd ed.), Chapter I, §2 (complex
  vector bundles over real manifolds).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff TensorProduct Topology

variable {B EB HB : Type*} [TopologicalSpace B] [TopologicalSpace HB] [ChartedSpace HB B]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] {IB : ModelWithCorners ℝ EB HB}
  {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℂ F₂ E₂]

local notation "PF" => TauCeti.ProjectiveTensor ℂ F₁ F₂
local notation "TE" => fun x : B ↦ E₁ x ⊗[ℂ] E₂ x

section RealStructure

variable [∀ x, Module ℝ (E₁ x)] [VectorBundle ℝ F₁ E₁]

variable [∀ x, Module ℝ (E₂ x)] [VectorBundle ℝ F₂ E₂] [FiniteDimensional ℂ F₁]

namespace TauCeti

/-- For complex bundles over a real base whose underlying real bundles are `C^n`, the complex
tensor-product transition operator `Bundle.Pretrivialization.tensorProductCoordChange` is `C^n`, as
a map into the complex-linear operators of the model fibre, on the common base set of the four
factor trivializations. -/
theorem contMDiffOn_tensorProductCoordChange_complex
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]
    {e₁ e₁' : Trivialization F₁ (π F₁ E₁)} {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] :
    ContMDiffOn IB 𝓘(ℝ, PF →L[ℂ] PF) n
      (Pretrivialization.tensorProductCoordChange ℂ e₁ e₁' e₂ e₂')
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
  let s := e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)
  have h₁ := (contMDiffOn_coordChangeL_complex (IB := IB) (n := n) e₁ e₁').mono
    fun (_ : B) (hb : _ ∈ s) ↦ ⟨hb.1.1, hb.2.1⟩
  have h₂ := (contMDiffOn_coordChangeL_complex (IB := IB) (n := n) e₂ e₂').mono
    fun (_ : B) (hb : _ ∈ s) ↦ ⟨hb.1.2, hb.2.2⟩
  -- The projective tensor product of operators is complex bilinear and bounded, hence real
  -- bilinear and bounded, and so real analytic as a map of pairs of operators.
  have hB : IsBoundedBilinearMap ℝ fun p : (F₁ →L[ℂ] F₁) × (F₂ →L[ℂ] F₂) ↦
      ProjectiveTensor.mapL p.1 p.2 := by
    simpa using ((ProjectiveTensor.mapLBilinear ℂ F₁ F₁ F₂ F₂).bilinearRestrictScalars
      ℝ ℝ).isBoundedBilinearMap
  have hc : ContDiff ℝ n fun p : (F₁ →L[ℂ] F₁) × (F₂ →L[ℂ] F₂) ↦
      ProjectiveTensor.mapL p.1 p.2 := hB.contDiff
  have hL : ContMDiffOn IB 𝓘(ℝ, PF →L[ℂ] PF) n
      (fun b ↦ ProjectiveTensor.mapL (e₁.coordChangeL ℂ e₁' b : F₁ →L[ℂ] F₁)
        (e₂.coordChangeL ℂ e₂' b : F₂ →L[ℂ] F₂)) s := fun b hb ↦
    hc.comp_contMDiffWithinAt ((h₁ b hb).prodMk_space (h₂ b hb))
  exact hL.congr fun b _ ↦ Pretrivialization.tensorProductCoordChange_eq ℂ e₁ e₁' e₂ e₂' b

end TauCeti

variable [FiniteDimensional ℂ F₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℂ] E₂ x)] [∀ x, IsModuleTopology ℂ (E₁ x ⊗[ℂ] E₂ x)]
  [∀ x, Module ℝ (E₁ x ⊗[ℂ] E₂ x)]
  [VectorBundle ℝ (TauCeti.ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x)]

namespace ContMDiffVectorBundle

/-- **The complex tensor product of `C^n` complex bundles over a real base is `C^n`.** For two
finite-rank complex vector bundles over a real manifold whose underlying real bundles are `C^n`,
the complex tensor-product bundle `x ↦ E₁ x ⊗[ℂ] E₂ x`, with any real vector bundle structure on
the same total space, such as the one obtained by restricting scalars, is a `C^n` vector bundle in
its usual tensor-product atlas. -/
instance tensorProduct_restrictScalars [ContMDiffVectorBundle n F₁ E₁ IB]
    [ContMDiffVectorBundle n F₂ E₂ IB] : ContMDiffVectorBundle n PF TE IB := by
  refine ContMDiffVectorBundle.mk ?_
  -- The tensor-product atlas consists of the charts `e₁.tensorProduct ℂ e₂` induced by pairs of
  -- factor trivializations.
  intro _ _ he he'
  obtain ⟨e₁, e₂, _, _, rfl⟩ :=
    Bundle.TensorProduct.exists_eq_tensorProduct_of_memTrivializationAtlas he
  obtain ⟨e₁', e₂', _, _, rfl⟩ :=
    Bundle.TensorProduct.exists_eq_tensorProduct_of_memTrivializationAtlas he'
  rw [Trivialization.baseSet_tensorProduct, Trivialization.baseSet_tensorProduct]
  -- The real coordinate changes restrict the scalars of the complex ones, which are the tensor
  -- products of the factor coordinate changes.
  refine ((ContinuousLinearMap.restrictScalarsL ℂ PF PF ℝ ℝ).contMDiff.comp_contMDiffOn
    (TauCeti.contMDiffOn_tensorProductCoordChange_complex (e₁ := e₁) (e₁' := e₁') (e₂ := e₂)
      (e₂' := e₂'))).congr fun b hb ↦ ?_
  simp [← Trivialization.restrictScalars_coordChangeL ℝ ℂ,
    Trivialization.coordChangeL_tensorProduct (hb := hb),
    Pretrivialization.tensorProductCoordChange_eq]

end ContMDiffVectorBundle

end RealStructure

section Instances

variable [∀ x, Module ℝ (E₁ x)] [∀ x, IsScalarTower ℝ ℂ (E₁ x)]
  [FiniteDimensional ℂ F₁] [FiniteDimensional ℂ F₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℂ] E₂ x)] [∀ x, IsModuleTopology ℂ (E₁ x ⊗[ℂ] E₂ x)]

namespace TauCeti

/-- The complex tensor product of two complex vector bundles is a real vector bundle, for the real
structure of `TensorProduct.leftModule`. -/
instance instVectorBundleProjectiveTensorComplex : VectorBundle ℝ PF TE :=
  VectorBundle.restrictScalars ℝ ℂ _ _

end TauCeti

end Instances

section PureTensor

variable [FiniteDimensional ℂ F₁] [FiniteDimensional ℂ F₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℂ] E₂ x)] [∀ x, IsModuleTopology ℂ (E₁ x ⊗[ℂ] E₂ x)]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {v : ∀ m, E₁ (b m)} {w : ∀ m, E₂ (b m)} {s : Set M} {x : M}

/-- The pointwise pure tensor of two sections along `b` of complex bundles over a real base that
are `C^n` within `s` at `x` is `C^n` within `s` at `x`, as a section of their complex tensor
product. -/
theorem ContMDiffWithinAt.tmul_section_complex
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) s x)
    (hw : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, PF)) n
      (fun m ↦ TotalSpace.mk' PF (E := TE) (b m) (v m ⊗ₜ[ℂ] w m)) s x := by
  rw [contMDiffWithinAt_totalSpace_iff] at hv hw ⊢
  refine ⟨hv.1, ?_⟩
  -- Near `x` the coordinates of `v ⊗ w` are the pure tensors of the coordinates of `v` and `w`,
  -- a bounded complex-bilinear and hence real analytic function of these.
  have hB : IsBoundedBilinearMap ℝ fun p : F₁ × F₂ ↦ (⟨p.1 ⊗ₜ[ℂ] p.2⟩ : PF) := by
    simpa using
      ((TauCeti.ProjectiveTensor.tmulL ℂ F₁ F₂).bilinearRestrictScalars ℝ ℝ).isBoundedBilinearMap
  have hc : ContDiff ℝ n fun p : F₁ × F₂ ↦ (⟨p.1 ⊗ₜ[ℂ] p.2⟩ : PF) := hB.contDiff
  have hb := hv.1.continuousWithinAt
  have h₁ : ∀ᶠ m in 𝓝[s] x, b m ∈ (trivializationAt F₁ E₁ (b x)).baseSet :=
    hb ((trivializationAt F₁ E₁ (b x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F₁ E₁ (b x)))
  have h₂ : ∀ᶠ m in 𝓝[s] x, b m ∈ (trivializationAt F₂ E₂ (b x)).baseSet :=
    hb ((trivializationAt F₂ E₂ (b x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F₂ E₂ (b x)))
  refine (hc.comp_contMDiffWithinAt (hv.2.prodMk_space hw.2)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [h₁, h₂] with m hm₁ hm₂
    simp [TauCeti.tensorProduct_trivializationAt_apply,
      TensorProduct.inCoordinates_tmul_of_mem hm₁ hm₂]
  · simp [TauCeti.tensorProduct_trivializationAt_apply, TensorProduct.inCoordinates_tmul_of_mem
      (mem_baseSet_trivializationAt F₁ E₁ (b x)) (mem_baseSet_trivializationAt F₂ E₂ (b x))]

/-- The pointwise pure tensor of two sections along `b` of complex bundles over a real base that
are `C^n` at `x` is `C^n` at `x`. -/
theorem ContMDiffAt.tmul_section_complex
    (hv : ContMDiffAt IM (IB.prod 𝓘(ℝ, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) x)
    (hw : ContMDiffAt IM (IB.prod 𝓘(ℝ, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) x) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, PF)) n
      (fun m ↦ TotalSpace.mk' PF (E := TE) (b m) (v m ⊗ₜ[ℂ] w m)) x :=
  ContMDiffWithinAt.tmul_section_complex hv hw

/-- The pointwise pure tensor of two sections along `b` of complex bundles over a real base that
are differentiable at `x` is differentiable at `x`. -/
theorem MDifferentiableAt.tmul_section_complex
    (hv : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F₁)) (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) x)
    (hw : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F₂)) (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) x) :
    MDifferentiableAt IM (IB.prod 𝓘(ℝ, PF))
      (fun m ↦ TotalSpace.mk' PF (E := TE) (b m) (v m ⊗ₜ[ℂ] w m)) x := by
  rw [mdifferentiableAt_totalSpace_iff] at hv hw ⊢
  refine ⟨hv.1, ?_⟩
  -- Near `x` the coordinates of `v ⊗ w` are the pure tensors of the coordinates of `v` and `w`.
  let T : F₁ →L[ℝ] F₂ →L[ℝ] PF :=
    (TauCeti.ProjectiveTensor.tmulL ℂ F₁ F₂).bilinearRestrictScalars ℝ ℝ
  have hb := hv.1.continuousAt
  refine ((T.mdifferentiableAt.comp x hv.2).clm_apply hw.2).congr_of_eventuallyEq ?_
  filter_upwards [hb ((trivializationAt F₁ E₁ (b x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F₁ E₁ (b x))),
    hb ((trivializationAt F₂ E₂ (b x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F₂ E₂ (b x)))] with m hm₁ hm₂
  simp [T, TauCeti.tensorProduct_trivializationAt_apply,
    TensorProduct.inCoordinates_tmul_of_mem hm₁ hm₂]

/-- The pointwise pure tensor of two sections along `b` of complex bundles over a real base that
are `C^n` on `s` is `C^n` on `s`. -/
theorem ContMDiffOn.tmul_section_complex
    (hv : ContMDiffOn IM (IB.prod 𝓘(ℝ, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) s)
    (hw : ContMDiffOn IM (IB.prod 𝓘(ℝ, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) s) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, PF)) n
      (fun m ↦ TotalSpace.mk' PF (E := TE) (b m) (v m ⊗ₜ[ℂ] w m)) s :=
  fun m hm ↦ (hv m hm).tmul_section_complex (hw m hm)

/-- The pointwise pure tensor of two `C^n` sections along `b` of complex bundles over a real base
is `C^n`. -/
theorem ContMDiff.tmul_section_complex
    (hv : ContMDiff IM (IB.prod 𝓘(ℝ, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)))
    (hw : ContMDiff IM (IB.prod 𝓘(ℝ, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, PF)) n
      (fun m ↦ TotalSpace.mk' PF (E := TE) (b m) (v m ⊗ₜ[ℂ] w m)) :=
  fun m ↦ (hv m).tmul_section_complex (hw m)

end PureTensor
