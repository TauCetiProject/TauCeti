/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.TensorProduct.Operations
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Smooth tensor products of finite-rank vector bundles

For `C^n` vector bundles `E₁` and `E₂` over a manifold `B` with finite-dimensional model fibres
`F₁` and `F₂` over a complete nontrivially normed field `𝕜`, the topological tensor-product vector
bundle `fun x ↦ E₁ x ⊗[𝕜] E₂ x` is a `C^n` vector bundle (`ContMDiffVectorBundle.tensorProduct`).
This file also establishes chart and coordinate smoothness criteria, `C^n` regularity and
differentiability of pure tensors (`ContMDiffWithinAt.tmul_section`,
`MDifferentiableWithinAt.tmul_section`, `ContMDiffSection.tmul`), the `C^n` universal property
(`TauCeti.contMDiff_bundleTensorLift_iff`), functoriality, symmetry, and associativity
diffeomorphisms (`TauCeti.bundleTensorCongrDiffeomorph`, `TauCeti.bundleTensorCommDiffeomorph`,
`TauCeti.bundleTensorAssocDiffeomorph`), and the dual-tensor-Hom diffeomorphism
(`TauCeti.bundleDualTensorHomDiffeomorph`) together with the induced `𝕜`-linear equivalence
`ContMDiffSection.dualTensorHomEquiv` on bundled `C^n` sections.
For real bundles, smooth covector fields `ε` of `E₁` and `φ` of `E₂` have a smooth tensor product
`ε ⊗ φ : v ⊗ w ↦ ε v * φ w`, a covector field of `E₁ ⊗ E₂` (`TauCeti.bundleTensorCovector`,
`TauCeti.contMDiff_bundleTensorCovector`).

The coordinate-change smoothness proof and `IsContMDiff` construction follow Mathlib's
`Mathlib.Geometry.Manifold.VectorBundle.Hom` by Floris van Doorn and Heather Macbeth.

## References
* J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Chapters 10 and 12.
-/

public section
noncomputable section
open Bundle Set OpenPartialHomeomorph Pretrivialization
open scoped Manifold Bundle Topology ContDiff TensorProduct

section ManifoldBundles
variable {𝕜 B M EB : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] {n : WithTop ℕ∞}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
local notation "PF₁F₂" => TauCeti.ProjectiveTensor 𝕜 F₁ F₂
local notation "TE₁E₂" => fun x : B ↦ E₁ x ⊗[𝕜] E₂ x

namespace TauCeti
section SmoothPrebundle
variable {e₁ e₁' : Trivialization F₁ (π F₁ E₁)} {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}

/-- For `C^n` vector bundles `E₁` and `E₂`, the tensor-product transition operator
`tensorProductCoordChange` is `C^n` on the common base set of the four factor trivializations. -/
theorem contMDiffOn_tensorProductCoordChange
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] :
    ContMDiffOn IB 𝓘(𝕜, PF₁F₂ →L[𝕜] PF₁F₂) n (tensorProductCoordChange 𝕜 e₁ e₁' e₂ e₂')
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
  let s := e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)
  have h₁ := (contMDiffOn_coordChangeL (IB := IB) e₁ e₁' (n := n)).mono
    fun (_ : B) (hb : _ ∈ s) ↦ ⟨hb.1.1, hb.2.1⟩
  have h₂ := (contMDiffOn_coordChangeL (IB := IB) e₂ e₂' (n := n)).mono
    fun (_ : B) (hb : _ ∈ s) ↦ ⟨hb.1.2, hb.2.2⟩
  exact ContMDiffOn.congr (fun b hb ↦
    ((ProjectiveTensor.mapLBilinear 𝕜 F₁ F₁ F₂ F₂).contDiff.comp_contMDiffWithinAt
      (h₁ b hb)).clm_apply (h₂ b hb)) fun _ _ ↦ by simp [tensorProductCoordChange_eq]

/-- For `C^1` vector bundles `E₁` and `E₂`, the tensor-product transition operator
`tensorProductCoordChange` is differentiable on the common base set of the four factor
trivializations. -/
theorem mdifferentiableOn_tensorProductCoordChange
    [ContMDiffVectorBundle 1 F₁ E₁ IB] [ContMDiffVectorBundle 1 F₂ E₂ IB]
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] :
    MDifferentiableOn IB 𝓘(𝕜, PF₁F₂ →L[𝕜] PF₁F₂) (tensorProductCoordChange 𝕜 e₁ e₁' e₂ e₂')
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) :=
  (contMDiffOn_tensorProductCoordChange (IB := IB) (n := 1)).mdifferentiableOn one_ne_zero
end SmoothPrebundle
end TauCeti

variable [FiniteDimensional 𝕜 F₂]
section FiniteRankCharts
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

namespace TauCeti

/-- Manifold chart of the total space of `E₁ ⊗ E₂` at `y₀`, given in the fibre component by
`TensorProduct.inCoordinates`. -/
@[simp] theorem chartAt_tensorProduct (y₀ y : TotalSpace PF₁F₂ TE₁E₂) :
    chartAt (ModelProd HB PF₁F₂) y₀ y =
      (chartAt HB y₀.proj y.proj, TensorProduct.inCoordinates F₁ E₁ F₂ E₂ y₀.proj y.proj y₀.proj
          y.proj y.snd) := by
  rw [FiberBundle.chartedSpace_chartAt, trans_apply, OpenPartialHomeomorph.prod_apply,
    Trivialization.coe_coe, OpenPartialHomeomorph.refl_apply, Function.id_def,
    tensorProduct_trivializationAt_apply]

/-- A map into the total space of `E₁ ⊗ E₂` is `C^n` within `s` at `x₀` if and only if its base
projection and its coordinate expression `TensorProduct.inCoordinates` are `C^n` within `s` at
`x₀`. -/
theorem contMDiffWithinAt_tensorProduct_bundle (f : M → TotalSpace PF₁F₂ TE₁E₂) {s : Set M}
    {x₀ : M} : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, PF₁F₂)) n f s x₀ ↔
      ContMDiffWithinAt IM IB n (fun x ↦ (f x).proj) s x₀ ∧ ContMDiffWithinAt IM 𝓘(𝕜, PF₁F₂) n
        (fun x ↦ TensorProduct.inCoordinates F₁ E₁ F₂ E₂ (f x₀).proj (f x).proj (f x₀).proj
            (f x).proj (f x).snd)
        s x₀ := by
  simpa only [tensorProduct_trivializationAt_apply] using
    contMDiffWithinAt_totalSpace_iff (IB := IB) (IM := IM) (n := n) (F := PF₁F₂) (E := TE₁E₂)
      (f := f) (s := s) (x₀ := x₀)

/-- A map into the total space of `E₁ ⊗ E₂` is `C^n` at `x₀` if and only if its base projection
and its coordinate expression `TensorProduct.inCoordinates` are `C^n` at `x₀`. -/
theorem contMDiffAt_tensorProduct_bundle (f : M → TotalSpace PF₁F₂ TE₁E₂) {x₀ : M} :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, PF₁F₂)) n f x₀ ↔
      ContMDiffAt IM IB n (fun x ↦ (f x).proj) x₀ ∧ ContMDiffAt IM 𝓘(𝕜, PF₁F₂) n
        (fun x ↦ TensorProduct.inCoordinates F₁ E₁ F₂ E₂ (f x₀).proj (f x).proj (f x₀).proj
            (f x).proj (f x).snd)
        x₀ := by
  simpa only [← contMDiffWithinAt_univ] using
    contMDiffWithinAt_tensorProduct_bundle (IB := IB) (IM := IM) (n := n) f (s := univ) (x₀ := x₀)

/-- A map into the total space of `E₁ ⊗ E₂` is differentiable within `s` at `x₀` if and only if its
base projection and its coordinate expression `TensorProduct.inCoordinates` are differentiable
within `s` at `x₀`. -/
theorem mdifferentiableWithinAt_tensorProduct_bundle (f : M → TotalSpace PF₁F₂ TE₁E₂) {s : Set M}
    {x₀ : M} : MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, PF₁F₂)) f s x₀ ↔
      MDifferentiableWithinAt IM IB (fun x ↦ (f x).proj) s x₀ ∧ MDifferentiableWithinAt IM 𝓘(𝕜,
          PF₁F₂)
        (fun x ↦ TensorProduct.inCoordinates F₁ E₁ F₂ E₂ (f x₀).proj (f x).proj (f x₀).proj
            (f x).proj (f x).snd)
        s x₀ := by
  simpa only [tensorProduct_trivializationAt_apply] using
    mdifferentiableWithinAt_totalSpace_iff IB (IM := IM) (F := PF₁F₂) (E := TE₁E₂) f (s := s)
      (x₀ := x₀)

/-- A map into the total space of `E₁ ⊗ E₂` is differentiable at `x₀` if and only if its base
projection and its coordinate expression `TensorProduct.inCoordinates` are differentiable at
`x₀`. -/
theorem mdifferentiableAt_tensorProduct_bundle (f : M → TotalSpace PF₁F₂ TE₁E₂) {x₀ : M} :
    MDifferentiableAt IM (IB.prod 𝓘(𝕜, PF₁F₂)) f x₀ ↔
      MDifferentiableAt IM IB (fun x ↦ (f x).proj) x₀ ∧ MDifferentiableAt IM 𝓘(𝕜, PF₁F₂)
        (fun x ↦ TensorProduct.inCoordinates F₁ E₁ F₂ E₂ (f x₀).proj (f x).proj (f x₀).proj
            (f x).proj (f x).snd)
        x₀ := by
  simpa only [← mdifferentiableWithinAt_univ] using
    mdifferentiableWithinAt_tensorProduct_bundle (IB := IB) (IM := IM) f (s := univ) (x₀ := x₀)

end TauCeti

section IsContMDiff
variable [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]

/-- For finite-rank `C^n` vector bundles `E₁` and `E₂`, the tensor-product prebundle
`Bundle.TensorProduct.vectorPrebundle` has `C^n` coordinate changes. -/
instance Bundle.TensorProduct.vectorPrebundle.isContMDiff :
    (Bundle.TensorProduct.vectorPrebundle 𝕜 F₁ E₁ F₂ E₂).IsContMDiff IB n where
  exists_contMDiffCoordChange := by
    intro _ he _ he'
    rcases (Bundle.TensorProduct.mem_pretrivializationAtlas_iff 𝕜 F₁ E₁ F₂ E₂).1 he with
      ⟨e₁, e₂, _, _, rfl⟩
    rcases (Bundle.TensorProduct.mem_pretrivializationAtlas_iff 𝕜 F₁ E₁ F₂ E₂).1 he' with
      ⟨e₁', e₂', _, _, rfl⟩
    exact ⟨tensorProductCoordChange 𝕜 e₁ e₁' e₂ e₂',
      by simpa only [Pretrivialization.tensorProduct_baseSet] using
        TauCeti.contMDiffOn_tensorProductCoordChange (IB := IB) (n := n)
          (e₁ := e₁) (e₁' := e₁') (e₂ := e₂) (e₂' := e₂'),
      by simpa only [Pretrivialization.tensorProduct_baseSet] using
        tensorProductCoordChange_apply 𝕜 e₁ e₁' e₂ e₂'⟩

/-- `ContMDiffVectorBundle` structure on `fun x ↦ E₁ x ⊗[𝕜] E₂ x` modelled on
`ProjectiveTensor 𝕜 F₁ F₂` for finite-rank `C^n` vector bundles `E₁` and `E₂` whose tensor fibres
carry the `𝕜`-module topology. -/
instance ContMDiffVectorBundle.tensorProduct : ContMDiffVectorBundle n PF₁F₂ TE₁E₂ IB :=
  (Bundle.TensorProduct.vectorPrebundle 𝕜 F₁ E₁ F₂ E₂).contMDiffVectorBundle IB
end IsContMDiff
end FiniteRankCharts

section PureTensorSmooth
variable [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

/-- The fibrewise pure-tensor map `bundleTmul` forms a `C^n` section of the iterated Hom bundle
`E₁ →L E₂ →L (E₁ ⊗ E₂)`. -/
theorem TauCeti.contMDiff_bundleTmul :
    ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] PF₁F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] PF₁F₂)
        (E := fun y ↦ E₁ y →L[𝕜] E₂ y →L[𝕜] TE₁E₂ y) x (TauCeti.bundleTmul F₁ F₂ x)) :=
  TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ TauCeti.ProjectiveTensor.tmulL 𝕜 F₁ F₂)
    fun a x hx₁ hx₂ ↦ TauCeti.bundleTmul_inCoordinates a x hx₁
      (by rw [hom_trivializationAt_baseSet] at hx₂; exact hx₂.1)

variable {b : M → B} {v : ∀ m, E₁ (b m)} {w : ∀ m, E₂ (b m)} {s : Set M} {x : M}

/-- The pointwise pure tensor of two sections along `b` that are `C^n` within `s` at `x` is `C^n`
within `s` at `x`. -/
theorem ContMDiffWithinAt.tmul_section
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) s x)
    (hw : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, PF₁F₂)) n
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) s x := by
  have hb := (contMDiffAt_proj E₁).comp_contMDiffWithinAt x hv
  have htmul := (TauCeti.contMDiff_bundleTmul (IB := IB) (n := n) (F₁ := F₁) (F₂ := F₂)
    (E₁ := E₁) (E₂ := E₂) (b x)).comp_contMDiffWithinAt x hb
  simpa only [TauCeti.bundleTmul_apply] using htmul.clm_bundle_apply₂ (F₁ := F₁) (F₂ := F₂)
    (F₃ := PF₁F₂) (E₁ := E₁) (E₂ := E₂) (E₃ := TE₁E₂) hv hw

/-- The pointwise pure tensor of two sections along `b` that are `C^n` at `x` is `C^n` at `x`. -/
theorem ContMDiffAt.tmul_section
    (hv : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) x)
    (hw : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, PF₁F₂)) n
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) x := by
  rw [← contMDiffWithinAt_univ] at hv hw ⊢; exact hv.tmul_section hw

/-- The pointwise pure tensor of two sections along `b` that are `C^n` on `s` is `C^n` on `s`. -/
theorem ContMDiffOn.tmul_section
    (hv : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) s)
    (hw : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, PF₁F₂)) n
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) s :=
  fun m hm ↦ (hv m hm).tmul_section (hw m hm)

/-- The pointwise pure tensor of two `C^n` sections along `b` is `C^n`. -/
theorem ContMDiff.tmul_section
    (hv : ContMDiff IM (IB.prod 𝓘(𝕜, F₁)) n (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)))
    (hw : ContMDiff IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (w m))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, PF₁F₂)) n
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) :=
  fun m ↦ (hv m).tmul_section (hw m)

/-- The pointwise pure tensor of two sections along `b` that are differentiable within `s` at `x`
is differentiable within `s` at `x`. -/
theorem MDifferentiableWithinAt.tmul_section
    (hv : MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₁))
      (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) s x)
    (hw : MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₂))
      (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) s x) :
    MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, PF₁F₂))
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) s x := by
  have hb := ((contMDiffAt_proj E₁ (n := 1)).mdifferentiableAt one_ne_zero)
    |>.comp_mdifferentiableWithinAt x hv
  have htmul := ((TauCeti.contMDiff_bundleTmul (IB := IB) (n := 1) (F₁ := F₁) (F₂ := F₂)
    (E₁ := E₁) (E₂ := E₂) (b x)).mdifferentiableAt one_ne_zero).comp_mdifferentiableWithinAt x hb
  simpa only [TauCeti.bundleTmul_apply] using htmul.clm_bundle_apply₂ (F₁ := F₁) (F₂ := F₂)
    (F₃ := PF₁F₂) (E₁ := E₁) (E₂ := E₂) (E₃ := TE₁E₂) hv hw

/-- The pointwise pure tensor of two sections along `b` that are differentiable at `x` is
differentiable at `x`. -/
theorem MDifferentiableAt.tmul_section
    (hv : MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₁)) (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) x)
    (hw : MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₂)) (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) x) :
    MDifferentiableAt IM (IB.prod 𝓘(𝕜, PF₁F₂))
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) x := by
  rw [← mdifferentiableWithinAt_univ] at hv hw ⊢; exact hv.tmul_section hw

/-- The pointwise pure tensor of two sections along `b` that are differentiable on `s` is
differentiable on `s`. -/
theorem MDifferentiableOn.tmul_section
    (hv : MDifferentiableOn IM (IB.prod 𝓘(𝕜, F₁)) (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)) s)
    (hw : MDifferentiableOn IM (IB.prod 𝓘(𝕜, F₂)) (fun m ↦ TotalSpace.mk' F₂ (b m) (w m)) s) :
    MDifferentiableOn IM (IB.prod 𝓘(𝕜, PF₁F₂))
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) s :=
  fun m hm ↦ (hv m hm).tmul_section (hw m hm)

/-- The pointwise pure tensor of two differentiable sections along `b` is differentiable. -/
theorem MDifferentiable.tmul_section
    (hv : MDifferentiable IM (IB.prod 𝓘(𝕜, F₁)) (fun m ↦ TotalSpace.mk' F₁ (b m) (v m)))
    (hw : MDifferentiable IM (IB.prod 𝓘(𝕜, F₂)) (fun m ↦ TotalSpace.mk' F₂ (b m) (w m))) :
    MDifferentiable IM (IB.prod 𝓘(𝕜, PF₁F₂))
      (fun m ↦ TotalSpace.mk' PF₁F₂ (E := TE₁E₂) (b m) (v m ⊗ₜ[𝕜] w m)) :=
  fun m ↦ (hv m).tmul_section (hw m)
end PureTensorSmooth

namespace TauCeti

section LiftSmooth
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {E₃ : B → Type*}
  [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

/-- Pointwise `C^n` universal property of the tensor-product bundle into any normed-fibre (not
necessarily finite-rank) target bundle `E₃`: `bundleTensorLift Φ` is `C^n` at `a` as a Hom-bundle
section if and only if `Φ` is `C^n` at `a` as a section of `E₁ →L E₂ →L E₃`. -/
theorem contMDiffAt_bundleTensorLift_iff (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (a : B) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, PF₁F₂ →L[𝕜] F₃)) n (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] F₃)
        (E := fun y ↦ TE₁E₂ y →L[𝕜] E₃ y) x (bundleTensorLift Φ x)) a ↔
      ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] F₃)) n (fun x ↦ TotalSpace.mk'
        (F₁ →L[𝕜] F₂ →L[𝕜] F₃) (E := fun y ↦ E₁ y →L[𝕜] E₂ y →L[𝕜] E₃ y) x (Φ x)) a := by
  simp only [contMDiffAt_hom_bundle]; refine and_congr_right fun _ ↦ ?_
  let L := (ProjectiveTensor.liftIsometry 𝕜 F₁ F₂ F₃).toContinuousLinearEquiv
  have hev : (fun x ↦ ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ F₃ E₃ a x a x
      (bundleTensorLift Φ x)) =ᶠ[𝓝 a] (L ∘ fun x ↦ ContinuousLinearMap.inCoordinates F₁ E₁
        (F₂ →L[𝕜] F₃) (fun y ↦ E₂ y →L[𝕜] E₃ y) a x a x (Φ x)) :=
    bundleTensorLift_inCoordinates_eventuallyEq (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) Φ a
  exact ⟨fun h ↦ (L.symm.contDiff.comp_contMDiffAt
      (h.congr_of_eventuallyEq hev.symm)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (L.symm_apply_apply _).symm),
    fun h ↦ (L.contDiff.comp_contMDiffAt h).congr_of_eventuallyEq hev⟩

/-- `C^n` universal property of the tensor-product bundle on Hom-bundle sections into any
normed-fibre (not necessarily finite-rank) target bundle `E₃`: `bundleTensorLift Φ` is `C^n` if and
only if `Φ` is `C^n`. -/
theorem contMDiff_bundleTensorLift_iff (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) :
    ContMDiff IB (IB.prod 𝓘(𝕜, PF₁F₂ →L[𝕜] F₃)) n (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] F₃)
        (E := fun y ↦ TE₁E₂ y →L[𝕜] E₃ y) x (bundleTensorLift Φ x)) ↔
      ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] F₃)) n (fun x ↦ TotalSpace.mk'
        (F₁ →L[𝕜] F₂ →L[𝕜] F₃) (E := fun y ↦ E₁ y →L[𝕜] E₂ y →L[𝕜] E₃ y) x (Φ x)) :=
  forall_congr' (contMDiffAt_bundleTensorLift_iff Φ)
end LiftSmooth

section MapSmooth
variable {F₁' F₂' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  [NormedAddCommGroup F₂'] [NormedSpace 𝕜 F₂'] [FiniteDimensional 𝕜 F₂'] {E₁' E₂' : B → Type*}
  [∀ x, AddCommGroup (E₁' x)] [∀ x, Module 𝕜 (E₁' x)] [∀ x, TopologicalSpace (E₁' x)]
  [∀ x, IsTopologicalAddGroup (E₁' x)] [∀ x, ContinuousSMul 𝕜 (E₁' x)]
  [TopologicalSpace (TotalSpace F₁' E₁')] [FiberBundle F₁' E₁'] [VectorBundle 𝕜 F₁' E₁']
  [∀ x, AddCommGroup (E₂' x)] [∀ x, Module 𝕜 (E₂' x)] [∀ x, TopologicalSpace (E₂' x)]
  [∀ x, IsTopologicalAddGroup (E₂' x)] [∀ x, ContinuousSMul 𝕜 (E₂' x)]
  [TopologicalSpace (TotalSpace F₂' E₂')] [FiberBundle F₂' E₂'] [VectorBundle 𝕜 F₂' E₂']
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₁' x ⊗[𝕜] E₂' x)] [∀ x, IsModuleTopology 𝕜 (E₁' x ⊗[𝕜] E₂' x)]
local notation "PF₁'F₂'" => ProjectiveTensor 𝕜 F₁' F₂'
local notation "TE₁'E₂'" => fun x : B ↦ E₁' x ⊗[𝕜] E₂' x
local notation "LE₁" => fun y : B ↦ E₁ y →L[𝕜] E₁' y
local notation "LE₂" => fun y : B ↦ E₂ y →L[𝕜] E₂' y

/-- If two Hom-bundle sections `f` and `g` along `b` are `C^n` within `s` at `x₀`, so is their
fibrewise tensor product `bundleTensorMap f g`. -/
theorem contMDiffWithinAt_bundleTensorMap {b : M → B}
    {f : ∀ x, E₁ x →L[𝕜] E₁' x} {g : ∀ x, E₂ x →L[𝕜] E₂' x} {s : Set M} {x₀ : M}
    (hf : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₁')) n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁') (E := LE₁) (b m) (f (b m))) s x₀)
    (hg : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₂')) n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂') (E := LE₂) (b m) (g (b m))) s x₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, PF₁F₂ →L[𝕜] PF₁'F₂')) n
      (fun m ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₁'F₂')
        (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₁'E₂' y) (b m) (bundleTensorMap f g (b m))) s x₀ := by
  simp only [contMDiffWithinAt_hom_bundle] at hf hg ⊢
  let M' := ProjectiveTensor.mapLBilinear 𝕜 F₁ F₁' F₂ F₂'
  have hev : (fun m ↦ ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ PF₁'F₂' TE₁'E₂'
      (b x₀) (b m) (b x₀) (b m) (bundleTensorMap f g (b m))) =ᶠ[𝓝[insert x₀ s] x₀]
      fun m ↦ (M' ∘ fun m ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₁' E₁'
        (b x₀) (b m) (b x₀) (b m) (f (b m))) m
        (ContinuousLinearMap.inCoordinates F₂ E₂ F₂' E₂' (b x₀) (b m) (b x₀) (b m) (g (b m))) :=
    bundleTensorMap_inCoordinates_eventuallyEq (F₁ := F₁) (F₁' := F₁') (F₂ := F₂) (F₂' := F₂')
      f g hf.1.continuousWithinAt.insert
  exact ⟨hf.1, ((M'.contDiff.comp_contMDiffWithinAt hf.2).clm_apply hg.2).congr_of_eventuallyEq
    (hev.filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
    (hev.self_of_nhdsWithin (mem_insert x₀ s))⟩

/-- The fibrewise tensor product `bundleTensorMap f g` of two `C^n` Hom-bundle sections is a `C^n`
Hom-bundle section. -/
theorem contMDiff_bundleTensorMap {f : ∀ x, E₁ x →L[𝕜] E₁' x} {g : ∀ x, E₂ x →L[𝕜] E₂' x}
    (hf : ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₁')) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁') (E := LE₁) x (f x)))
    (hg : ContMDiff IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₂')) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂') (E := LE₂) x (g x))) :
    ContMDiff IB (IB.prod 𝓘(𝕜, PF₁F₂ →L[𝕜] PF₁'F₂')) n
      (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₁'F₂')
        (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₁'E₂' y) x (bundleTensorMap f g x)) := fun x ↦ by
  rw [← contMDiffWithinAt_univ]; exact contMDiffWithinAt_bundleTensorMap (IB := IB) (IM := IB)
    (b := id) (hf x).contMDiffWithinAt (hg x).contMDiffWithinAt

variable (e₁ : ∀ x, E₁ x ≃L[𝕜] E₁' x) (e₂ : ∀ x, E₂ x ≃L[𝕜] E₂' x)
  (he₁ : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₁')) n
    (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₁' p.proj (e₁ p.proj p.snd)))
  (he₂ : ContMDiff (IB.prod 𝓘(𝕜, F₂)) (IB.prod 𝓘(𝕜, F₂')) n
    (fun p : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₂' p.proj (e₂ p.proj p.snd)))

/-- `C^n` diffeomorphism of tensor-product total spaces induced by two `C^n` families of fibrewise
linear equivalences. -/
def bundleTensorCongrDiffeomorph :
    TotalSpace PF₁F₂ TE₁E₂ ≃ₘ^n⟮IB.prod 𝓘(𝕜, PF₁F₂), IB.prod 𝓘(𝕜, PF₁'F₂')⟯
      TotalSpace PF₁'F₂' TE₁'E₂' :=
  bundleDiffeomorphOfHom (IB := IB) (bundleTensorCongr e₁ e₂) <| by
    simpa only [bundleTensorCongr_toContinuousLinearMap] using contMDiff_bundleTensorMap
      ((contMDiff_hom_bundle_iff (IB := IB) (fun x ↦ (e₁ x).toContinuousLinearMap)).2 he₁)
      ((contMDiff_hom_bundle_iff (IB := IB) (fun x ↦ (e₂ x).toContinuousLinearMap)).2 he₂)

@[simp] theorem bundleTensorCongrDiffeomorph_apply (p : TotalSpace PF₁F₂ TE₁E₂) :
    bundleTensorCongrDiffeomorph e₁ e₂ he₁ he₂ p =
      ⟨p.proj, bundleTensorCongr e₁ e₂ p.proj p.snd⟩ := by
  rw [bundleTensorCongrDiffeomorph, bundleDiffeomorphOfHom_apply]

@[simp] theorem bundleTensorCongrDiffeomorph_symm_apply (p : TotalSpace PF₁'F₂' TE₁'E₂') :
    (bundleTensorCongrDiffeomorph e₁ e₂ he₁ he₂).symm p =
      ⟨p.proj, (bundleTensorCongr e₁ e₂ p.proj).symm p.snd⟩ := by
  rw [bundleTensorCongrDiffeomorph, bundleDiffeomorphOfHom_symm_apply]

@[simp] theorem toHomeomorph_bundleTensorCongrDiffeomorph :
    (bundleTensorCongrDiffeomorph e₁ e₂ he₁ he₂).toHomeomorph =
      bundleTensorCongrHomeomorph e₁ e₂ he₁.continuous he₂.continuous :=
  Homeomorph.ext fun p ↦ by simp

/-- Two smooth families of fibrewise linear equivalences transport sections of the
tensor product by applying the tensor of the equivalences in each fibre. -/
def _root_.ContMDiffSection.tensorCongrEquiv :
    Cₛ^n⟮IB; PF₁F₂, TE₁E₂⟯ ≃ₗ[𝕜] Cₛ^n⟮IB; PF₁'F₂', TE₁'E₂'⟯ := by
  let Φ := bundleTensorCongrDiffeomorph e₁ e₂ he₁ he₂
  refine ContMDiffSection.mapEquiv
    (fun x ↦ (bundleTensorCongr e₁ e₂ x).toLinearEquiv) ?_ ?_
  · exact Φ.contMDiff.congr fun p ↦ by
      dsimp only [Φ]
      rw [bundleTensorCongrDiffeomorph_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv]
  · exact Φ.symm.contMDiff.congr fun p ↦ by
      dsimp only [Φ]
      rw [bundleTensorCongrDiffeomorph_symm_apply,
        ContinuousLinearEquiv.coe_symm_toLinearEquiv]

@[simp] theorem _root_.ContMDiffSection.tensorCongrEquiv_apply
    (s : Cₛ^n⟮IB; PF₁F₂, TE₁E₂⟯) (x : B) :
    ContMDiffSection.tensorCongrEquiv e₁ e₂ he₁ he₂ s x = bundleTensorCongr e₁ e₂ x (s x) := by
  rw [ContMDiffSection.tensorCongrEquiv, ContMDiffSection.mapEquiv_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv]

@[simp] theorem _root_.ContMDiffSection.tensorCongrEquiv_symm_apply
    (s : Cₛ^n⟮IB; PF₁'F₂', TE₁'E₂'⟯) (x : B) :
    (ContMDiffSection.tensorCongrEquiv e₁ e₂ he₁ he₂).symm s x =
      (bundleTensorCongr e₁ e₂ x).symm (s x) := by
  rw [ContMDiffSection.tensorCongrEquiv, ContMDiffSection.mapEquiv_symm,
    ContMDiffSection.mapEquiv_apply, ContinuousLinearEquiv.coe_symm_toLinearEquiv]
end MapSmooth

section CommSmooth
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₁ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₁ x)]
local notation "PF₂F₁" => ProjectiveTensor 𝕜 F₂ F₁
local notation "TE₂E₁" => fun x : B ↦ E₂ x ⊗[𝕜] E₁ x

/-- The fibrewise symmetry equivalence `bundleTensorCommEquiv` forms a `C^n` section of the Hom
bundle `(E₁ ⊗ E₂) →L (E₂ ⊗ E₁)`. -/
theorem contMDiff_bundleTensorCommEquiv :
    ContMDiff IB (IB.prod 𝓘(𝕜, PF₁F₂ →L[𝕜] PF₂F₁)) n
      (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₂F₁) (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₂E₁ y)
        x (bundleTensorCommEquiv x).toContinuousLinearMap) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ (ProjectiveTensor.comm 𝕜 F₁ F₂).toLinearIsometry.toContinuousLinearMap)
    fun a x hx₁₂ _ ↦ by
      rw [tensorProduct_trivializationAt_baseSet] at hx₁₂
      exact bundleTensorCommEquiv_inCoordinates a x hx₁₂.1 hx₁₂.2

variable (IB n F₁ E₁ F₂ E₂) in
/-- Canonical symmetry `C^n` diffeomorphism between the total spaces of `E₁ ⊗ E₂` and `E₂ ⊗ E₁`. -/
def bundleTensorCommDiffeomorph :
    TotalSpace PF₁F₂ TE₁E₂ ≃ₘ^n⟮IB.prod 𝓘(𝕜, PF₁F₂), IB.prod 𝓘(𝕜, PF₂F₁)⟯ TotalSpace PF₂F₁ TE₂E₁ :=
  bundleDiffeomorphOfHom (IB := IB) bundleTensorCommEquiv contMDiff_bundleTensorCommEquiv

@[simp] theorem bundleTensorCommDiffeomorph_apply (p : TotalSpace PF₁F₂ TE₁E₂) :
    bundleTensorCommDiffeomorph IB n F₁ E₁ F₂ E₂ p =
      ⟨p.proj, bundleTensorCommEquiv p.proj p.snd⟩ := by
  rw [bundleTensorCommDiffeomorph, bundleDiffeomorphOfHom_apply]

@[simp] theorem bundleTensorCommDiffeomorph_symm_apply (p : TotalSpace PF₂F₁ TE₂E₁) :
    (bundleTensorCommDiffeomorph IB n F₁ E₁ F₂ E₂).symm p =
      ⟨p.proj, (bundleTensorCommEquiv p.proj).symm p.snd⟩ := by
  rw [bundleTensorCommDiffeomorph, bundleDiffeomorphOfHom_symm_apply]

@[simp] theorem toHomeomorph_bundleTensorCommDiffeomorph :
    (bundleTensorCommDiffeomorph IB n F₁ E₁ F₂ E₂).toHomeomorph =
      bundleTensorCommHomeomorph F₁ E₁ F₂ E₂ := Homeomorph.ext fun p ↦ by simp
end CommSmooth

section AssocSmooth
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [FiniteDimensional 𝕜 F₃]
  {E₃ : B → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₃ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, IsModuleTopology 𝕜 ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
  [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
local notation "PAssocL" => ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 F₁ F₂) F₃
local notation "PAssocR" => ProjectiveTensor 𝕜 F₁ (ProjectiveTensor 𝕜 F₂ F₃)
local notation "TAssocL" => fun x : B ↦ (E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x
local notation "TAssocR" => fun x : B ↦ E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x)

/-- The fibrewise associativity equivalence `bundleTensorAssocEquiv` forms a `C^n` section of the
Hom bundle `((E₁ ⊗ E₂) ⊗ E₃) →L (E₁ ⊗ (E₂ ⊗ E₃))`. -/
theorem contMDiff_bundleTensorAssocEquiv :
    ContMDiff IB (IB.prod 𝓘(𝕜, PAssocL →L[𝕜] PAssocR)) n
      (fun x ↦ TotalSpace.mk' (PAssocL →L[𝕜] PAssocR) (E := fun y ↦ TAssocL y →L[𝕜] TAssocR y)
        x (bundleTensorAssocEquiv x).toContinuousLinearMap) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ (ProjectiveTensor.assoc 𝕜 F₁ F₂ F₃).toLinearIsometry.toContinuousLinearMap)
    fun a x hx_l _ ↦ by
      rw [tensorProduct_trivializationAt_baseSet, tensorProduct_trivializationAt_baseSet] at hx_l
      exact bundleTensorAssocEquiv_inCoordinates a x hx_l.1.1 hx_l.1.2 hx_l.2

variable (IB n F₁ E₁ F₂ E₂ F₃ E₃) in
/-- Canonical associativity `C^n` diffeomorphism between the total spaces of `(E₁ ⊗ E₂) ⊗ E₃` and
`E₁ ⊗ (E₂ ⊗ E₃)`. -/
def bundleTensorAssocDiffeomorph :
    TotalSpace PAssocL TAssocL ≃ₘ^n⟮IB.prod 𝓘(𝕜, PAssocL), IB.prod 𝓘(𝕜, PAssocR)⟯
      TotalSpace PAssocR TAssocR :=
  bundleDiffeomorphOfHom (IB := IB) bundleTensorAssocEquiv contMDiff_bundleTensorAssocEquiv

@[simp] theorem bundleTensorAssocDiffeomorph_apply (p : TotalSpace PAssocL TAssocL) :
    bundleTensorAssocDiffeomorph IB n F₁ E₁ F₂ E₂ F₃ E₃ p =
      ⟨p.proj, bundleTensorAssocEquiv p.proj p.snd⟩ := by
  rw [bundleTensorAssocDiffeomorph, bundleDiffeomorphOfHom_apply]

@[simp] theorem bundleTensorAssocDiffeomorph_symm_apply (p : TotalSpace PAssocR TAssocR) :
    (bundleTensorAssocDiffeomorph IB n F₁ E₁ F₂ E₂ F₃ E₃).symm p =
      ⟨p.proj, (bundleTensorAssocEquiv p.proj).symm p.snd⟩ := by
  rw [bundleTensorAssocDiffeomorph, bundleDiffeomorphOfHom_symm_apply]

@[simp] theorem toHomeomorph_bundleTensorAssocDiffeomorph :
    (bundleTensorAssocDiffeomorph IB n F₁ E₁ F₂ E₂ F₃ E₃).toHomeomorph =
      bundleTensorAssocHomeomorph F₁ E₁ F₂ E₂ F₃ E₃ := Homeomorph.ext fun p ↦ by simp
end AssocSmooth

section DualTensorHomSmooth
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  [∀ x, IsModuleTopology 𝕜 (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
local notation "PDual" => ProjectiveTensor 𝕜 (StrongDual 𝕜 F₁) F₂
local notation "TDual" => fun x : B ↦ StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x
local notation "LE₁E₂" => fun x : B ↦ E₁ x →L[𝕜] E₂ x

/-- The total-space map from `StrongDual 𝕜 E₁ ⊗ E₂` to `E₁ →L E₂` induced by `bundleDualTensorHom`
is `C^n`. -/
theorem contMDiff_bundleDualTensorHom :
    ContMDiff (IB.prod 𝓘(𝕜, PDual)) (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun p : TotalSpace PDual TDual ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := LE₁E₂)
        p.proj (bundleDualTensorHom p.proj p.snd)) := by
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  refine (contMDiff_hom_bundle_iff (IB := IB) (F₁ := PDual) (F₂ := F₁ →L[𝕜] F₂)
    (E₁ := TDual) (E₂ := LE₁E₂) (bundleDualTensorHom (𝕜 := 𝕜))).1 ?_
  exact contMDiff_hom_bundle_of_inCoordinates_eq_const (I := IB) (V := TDual) (W := LE₁E₂)
    (c := fun _ ↦ ProjectiveTensor.toOperator 𝕜 F₁ F₂) fun a x _ hx_hom ↦ by
      rw [hom_trivializationAt_baseSet] at hx_hom
      exact bundleDualTensorHom_inCoordinates a x hx_hom.1 hx_hom.2

variable (IB n F₁ E₁ F₂ E₂) in
/-- Canonical `C^n` diffeomorphism between the total space of `StrongDual 𝕜 E₁ ⊗ E₂` and the total
space of the Hom bundle `E₁ →L E₂`. -/
def bundleDualTensorHomDiffeomorph :
    TotalSpace PDual TDual ≃ₘ^n⟮IB.prod 𝓘(𝕜, PDual), IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)⟯
      TotalSpace (F₁ →L[𝕜] F₂) LE₁E₂ :=
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  bundleDiffeomorph (F₁ := PDual) (F₂ := F₁ →L[𝕜] F₂) (E₁ := TDual) (E₂ := LE₁E₂)
    (bundleDualTensorHomEquiv 𝕜 F₁ F₂) (contMDiff_bundleDualTensorHom.congr fun p ↦
      congr_arg (TotalSpace.mk' _ _)
        (DFunLike.congr_fun (bundleDualTensorHomEquiv_toContinuousLinearMap p.proj) p.snd))

@[simp] theorem bundleDualTensorHomDiffeomorph_apply (p : TotalSpace PDual TDual) :
    bundleDualTensorHomDiffeomorph IB n F₁ E₁ F₂ E₂ p =
      ⟨p.proj, bundleDualTensorHomEquiv 𝕜 F₁ F₂ p.proj p.snd⟩ := by
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  rw [bundleDualTensorHomDiffeomorph, bundleDiffeomorph_apply]

@[simp] theorem bundleDualTensorHomDiffeomorph_symm_apply
    (p : TotalSpace (F₁ →L[𝕜] F₂) LE₁E₂) :
    (bundleDualTensorHomDiffeomorph IB n F₁ E₁ F₂ E₂).symm p =
      ⟨p.proj, (bundleDualTensorHomEquiv 𝕜 F₁ F₂ p.proj).symm p.snd⟩ := by
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  rw [bundleDualTensorHomDiffeomorph, bundleDiffeomorph_symm_apply]

@[simp] theorem toHomeomorph_bundleDualTensorHomDiffeomorph :
    (bundleDualTensorHomDiffeomorph IB n F₁ E₁ F₂ E₂).toHomeomorph =
      bundleDualTensorHomHomeomorph F₁ E₁ F₂ E₂ := Homeomorph.ext fun p ↦ by simp
end DualTensorHomSmooth
end TauCeti
end ManifoldBundles

namespace ContMDiffSection
variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

section Tmul
variable [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

/-- The `𝕜`-bilinear pure-tensor map on bundled `C^n` sections of finite-rank vector bundles. -/
def tmul :
    Cₛ^n⟮IB; F₁, E₁⟯ →ₗ[𝕜] Cₛ^n⟮IB; F₂, E₂⟯ →ₗ[𝕜]
      Cₛ^n⟮IB; TauCeti.ProjectiveTensor 𝕜 F₁ F₂, fun x ↦ E₁ x ⊗[𝕜] E₂ x⟯ where
  toFun s :=
    { toFun t := ⟨fun x ↦ s x ⊗ₜ[𝕜] t x, s.contMDiff.tmul_section t.contMDiff⟩
      map_add' _ _ := by ext x; simp [TensorProduct.tmul_add]
      map_smul' _ _ := by ext x; simp [TensorProduct.tmul_smul] }
  map_add' _ _ := by ext t x; simp [TensorProduct.add_tmul]
  map_smul' _ _ := by ext t x; simp [TensorProduct.smul_tmul']

@[simp] theorem tmul_apply (s : Cₛ^n⟮IB; F₁, E₁⟯) (t : Cₛ^n⟮IB; F₂, E₂⟯) (x : B) :
    tmul s t x = s x ⊗ₜ[𝕜] t x := (rfl)
end Tmul

section DualTensorHom
variable [∀ x, TopologicalSpace (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  [∀ x, IsModuleTopology 𝕜 (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
local notation "PDual" => TauCeti.ProjectiveTensor 𝕜 (StrongDual 𝕜 F₁) F₂
local notation "TDual" => fun x : B ↦ StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x

variable (IB n F₁ E₁ F₂ E₂) in
/-- Canonical `𝕜`-linear equivalence between bundled `C^n` sections of `StrongDual 𝕜 E₁ ⊗ E₂` and
bundled `C^n` sections of the Hom bundle `E₁ →L E₂` for finite-rank vector bundles. -/
def dualTensorHomEquiv :
    Cₛ^n⟮IB; TauCeti.ProjectiveTensor 𝕜 (StrongDual 𝕜 F₁) F₂,
      fun x ↦ StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x⟯ ≃ₗ[𝕜]
      Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x ↦ E₁ x →L[𝕜] E₂ x⟯ :=
  let Φ := TauCeti.bundleDualTensorHomDiffeomorph IB n F₁ E₁ F₂ E₂
  { toFun s := ⟨fun x ↦ TauCeti.bundleDualTensorHomEquiv 𝕜 F₁ F₂ x (s x),
      (Φ.contMDiff.comp s.contMDiff).congr fun x ↦ by simp [Φ]⟩
    invFun t := ⟨fun x ↦ (TauCeti.bundleDualTensorHomEquiv 𝕜 F₁ F₂ x).symm (t x),
      (Φ.symm.contMDiff.comp t.contMDiff).congr fun x ↦ by simp [Φ]⟩
    left_inv _ := by ext x; simp
    right_inv _ := by ext x; simp
    map_add' _ _ := by ext x; simp
    map_smul' _ _ := by ext x; simp }

@[simp] theorem dualTensorHomEquiv_apply (s : Cₛ^n⟮IB; PDual, TDual⟯) (x : B) :
    dualTensorHomEquiv IB n F₁ E₁ F₂ E₂ s x =
      TauCeti.bundleDualTensorHomEquiv 𝕜 F₁ F₂ x (s x) := (rfl)

@[simp] theorem dualTensorHomEquiv_symm_apply
    (t : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x ↦ E₁ x →L[𝕜] E₂ x⟯) (x : B) :
    (dualTensorHomEquiv IB n F₁ E₁ F₂ E₂).symm t x =
      (TauCeti.bundleDualTensorHomEquiv 𝕜 F₁ F₂ x).symm (t x) := (rfl)

theorem dualTensorHomEquiv_tmul_apply
    (α : Cₛ^n⟮IB; StrongDual 𝕜 F₁, fun x ↦ StrongDual 𝕜 (E₁ x)⟯)
    (s : Cₛ^n⟮IB; F₂, E₂⟯) (x : B) (v : E₁ x) :
    dualTensorHomEquiv IB n F₁ E₁ F₂ E₂ (tmul α s) x v = α x v • s x := by simp
end DualTensorHom
end ContMDiffSection

namespace TauCeti

section Covector

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]

/-- The **tensor product of covector fields** `ε` of `V` and `φ` of `W`: the covector field of
`V ⊗ W` sending `v ⊗ w` to `ε v * φ w`. -/
def bundleTensorCovector (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x) (φ : ∀ x, W x →L[ℝ] Trivial M ℝ x)
    (x : M) : V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x :=
  bundleTensorLift (fun x ↦ (ε x : V x →L[ℝ] ℝ).smulRight (φ x)) x

omit [TopologicalSpace M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] in
@[simp]
theorem bundleTensorCovector_tmul (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
    (φ : ∀ x, W x →L[ℝ] Trivial M ℝ x) (x : M) (v : V x) (w : W x) :
    bundleTensorCovector ε φ x (v ⊗ₜ w) = ε x v * φ x w := by
  simp [bundleTensorCovector]

/-- The tensor product of smooth covector fields is a smooth covector field of `V ⊗ W`. -/
theorem contMDiff_bundleTensorCovector [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' W I]
    {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x} {φ : ∀ x, W x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] Trivial M ℝ x) x (φ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun x ↦ V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x) x (bundleTensorCovector ε φ x)) := by
  refine (contMDiff_bundleTensorLift_iff _).2 ?_
  refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
  have hεs : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ (ε x (s x) : ℝ) :=
    (Bundle.Trivial.contMDiff_mk_iff.1 (hε.clm_bundle_apply hs)).2
  exact (hεs.smul_section hφ).congr fun x ↦ by simp

/-- Right tensoring with a smooth section `u` of `W`, the bundle map `v ↦ v ⊗ u x`
(`TauCeti.bundleTmulRight`), is a smooth section of the Hom bundle from `V` to `V ⊗ W`. -/
theorem contMDiff_bundleTmulRight [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' W I] {u : ∀ x, W x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, F')) ∞ (fun x ↦ TotalSpace.mk' F' x (u x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ProjectiveTensor ℝ F F')) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ProjectiveTensor ℝ F F')
        (E := fun x ↦ V x →L[ℝ] V x ⊗[ℝ] W x) x (bundleTmulRight F x (u x))) :=
  (Manifold.contMDiff_hom_iff _).2 fun _ hs ↦ (hs.tmul_section hu).congr fun x ↦ by simp

end Covector

end TauCeti

end
