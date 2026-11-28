/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.Determinant
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Smooth determinants of bundle endomorphisms and determinant bundles

The fibrewise determinant of a `C^n` section of `End(V)` along `b : M → B` is a `C^n` scalar
function (`ContMDiffWithinAt.clm_bundle_det` and its variants). In finite rank, an endomorphism
family induces a `C^n` automorphism of `TotalSpace F V` iff its total-space map is `C^n` and its
determinant vanishes nowhere (`TauCeti.exists_bundleDiffeomorph_iff_contMDiff_and_det_ne_zero`).

For a `C^n` finite-rank vector bundle `V`, `TauCeti.DetBundle 𝕜 F V` is a `C^n` line bundle
(`TauCeti.ContMDiffVectorBundle.detBundle`), and `TauCeti.DetBundle.map` preserves `C^n` regularity
of Hom-bundle sections between equal-rank bundles (`ContMDiffWithinAt.detBundle_map` and its
variants, plus `ContMDiff.totalSpaceMap_detBundle_map`).

## References
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

noncomputable section

open Bundle FiberBundle Set
open scoped Manifold Bundle ContDiff Topology

section EndomorphismDet

variable {𝕜 EB EM HB HM B M F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HB] [TopologicalSpace HM] {IB : ModelWithCorners 𝕜 EB HB}
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace M]
  [ChartedSpace HM M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : B → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω}

section

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  {b : M → B} {φ : ∀ y, V (b y) →L[𝕜] V (b y)} {s : Set M} {x : M}

/-- The fibrewise determinant of an endomorphism-bundle section `C^n` within `s` at `x` is a `C^n`
scalar function within `s` at `x`. Over infinite-dimensional fibres, `det` is `1`. -/
theorem ContMDiffWithinAt.clm_bundle_det (hφ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) (b y) (φ y)) s x) :
    ContMDiffWithinAt IM 𝓘(𝕜) n (fun y ↦ (φ y).det) s x := by
  rw [contMDiffWithinAt_hom_bundle] at hφ
  have hdet := (ContinuousLinearMap.contDiff_det (𝕜 := 𝕜) (E := F) (r := n)).contMDiff
    |>.contMDiffAt.comp_contMDiffWithinAt x hφ.2
  have heq : (fun y ↦ (φ y).det) =ᶠ[𝓝[insert x s] x]
      fun y ↦ (ContinuousLinearMap.inCoordinates F V F V (b x) (b y) (b x) (b y) (φ y)).det := by
    filter_upwards [hφ.1.insert.continuousWithinAt.eventually_mem_baseSet_trivializationAt F V]
      with y hy
    rw [ContinuousLinearMap.inCoordinates_eq hy hy]
    exact (LinearMap.det_conj (φ y : V (b y) →ₗ[𝕜] V (b y))
      ((trivializationAt F V (b x)).continuousLinearEquivAt 𝕜 (b y) hy).toLinearEquiv).symm
  exact hdet.congr_of_eventuallyEq_insert heq

/-- The fibrewise determinant of an endomorphism-bundle section `C^n` at `x` is `C^n` at `x`. -/
theorem ContMDiffAt.clm_bundle_det (hφ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) (b y) (φ y)) x) :
    ContMDiffAt IM 𝓘(𝕜) n (fun y ↦ (φ y).det) x := ContMDiffWithinAt.clm_bundle_det hφ

/-- The fibrewise determinant of an endomorphism-bundle section `C^n` on `s` is `C^n` on `s`. -/
theorem ContMDiffOn.clm_bundle_det (hφ : ContMDiffOn IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) (b y) (φ y)) s) :
    ContMDiffOn IM 𝓘(𝕜) n (fun y ↦ (φ y).det) s := fun y hy ↦ (hφ y hy).clm_bundle_det

/-- The fibrewise determinant of a `C^n` endomorphism-bundle section is `C^n`. -/
theorem ContMDiff.clm_bundle_det (hφ : ContMDiff IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) (b y) (φ y))) :
    ContMDiff IM 𝓘(𝕜) n (fun y ↦ (φ y).det) := fun y ↦ (hφ y).clm_bundle_det

end

namespace TauCeti

variable [FiniteDimensional 𝕜 F]

/-- For a finite-rank vector bundle, a family of fibrewise endomorphisms with `C^n` total-space map
has `C^n` scalar determinant. -/
theorem contMDiff_det_of_totalSpaceMap (ψ : ∀ x, V x →L[𝕜] V x)
    (hψ : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F p.proj (ψ p.proj p.snd))) :
    ContMDiff IB 𝓘(𝕜) n (fun x ↦ (ψ x).det) := by
  have : ∀ x, IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup 𝕜 F V
  have : ∀ x, ContinuousSMul 𝕜 (V x) := VectorBundle.continuousSMul 𝕜 F V
  exact ((contMDiff_hom_bundle_iff (IB := IB) ψ).2 hψ).clm_bundle_det

/-- For a finite-rank vector bundle, a family of fibrewise endomorphisms is realized by a `C^n`
automorphism of `TotalSpace F V` covering the identity iff its total-space map is `C^n` and its
fibrewise determinant vanishes nowhere. -/
theorem exists_bundleDiffeomorph_iff_contMDiff_and_det_ne_zero (ψ : ∀ x, V x →L[𝕜] V x) :
    (∃ Φ : TotalSpace F V ≃ₘ^n⟮IB.prod 𝓘(𝕜, F), IB.prod 𝓘(𝕜, F)⟯ TotalSpace F V,
        ⇑Φ = fun p ↦ TotalSpace.mk' F p.proj (ψ p.proj p.snd)) ↔
      ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
          (fun p : TotalSpace F V ↦ TotalSpace.mk' F p.proj (ψ p.proj p.snd)) ∧
        ∀ x, (ψ x).det ≠ 0 := by
  rw [exists_bundleDiffeomorph_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  let _ : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det (ψ x : V x →ₗ[𝕜] V x),
    Module.End.isUnit_iff, ContinuousLinearMap.coe_coe]

end TauCeti

end EndomorphismDet

section DetBundle

variable {𝕜 EB EM HB HM B M F F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HB] [TopologicalSpace HM] {IB : ModelWithCorners 𝕜 EB HB}
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace M]
  [ChartedSpace HM M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω}

/-- The determinant-line prebundle has `C^n` coordinate changes whenever `V` does. -/
instance TauCeti.DetBundle.instIsContMDiffVectorPrebundle [ContMDiffVectorBundle n F V IB] :
    (TauCeti.DetBundle.vectorPrebundle 𝕜 F V).IsContMDiff IB n where
  exists_contMDiffCoordChange := by
    intro _ h₁ _ h₂
    obtain ⟨e, he, rfl⟩ := TauCeti.DetBundle.mem_vectorPrebundle_pretrivializationAtlas h₁
    obtain ⟨e', he', rfl⟩ := TauCeti.DetBundle.mem_vectorPrebundle_pretrivializationAtlas h₂
    have hcont : ContMDiffOn IB 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜) n
        (fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F).det • ContinuousLinearMap.id 𝕜 𝕜)
        (e.baseSet ∩ e'.baseSet) :=
      (((ContinuousLinearMap.contDiff_det (𝕜 := 𝕜) (E := F) (r := n)).contMDiff.comp_contMDiffOn
        (contMDiffOn_coordChangeL (IB := IB) e e')).smul
          (contMDiffOn_const (c := ContinuousLinearMap.id 𝕜 𝕜))).congr fun _ _ ↦ rfl
    refine ⟨fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F).det • ContinuousLinearMap.id 𝕜 𝕜,
      by simpa only [TauCeti.DetBundle.pretrivialization_baseSet] using hcont, ?_⟩
    rintro x hx c
    rw [TauCeti.DetBundle.pretrivialization_baseSet, TauCeti.DetBundle.pretrivialization_baseSet]
      at hx
    rw [TauCeti.DetBundle.pretrivialization_symm_apply e hx.1,
      TauCeti.DetBundle.pretrivialization_apply_mk e' hx.2,
      TauCeti.DetBundle.chartCoord_chartCoord_symm]
    rfl

/-- The determinant line bundle of a `C^n` finite-rank vector bundle is a `C^n` vector bundle. -/
instance _root_.ContMDiffVectorBundle.detBundle [ContMDiffVectorBundle n F V IB] :
    ContMDiffVectorBundle n 𝕜 (TauCeti.DetBundle 𝕜 F V) IB :=
  (TauCeti.DetBundle.vectorPrebundle 𝕜 F V).contMDiffVectorBundle IB

section Map

variable [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {V₁ V₂ : B → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle 𝕜 F₁ V₁] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ z, IsTopologicalAddGroup (V₂ z)]
  [∀ z, ContinuousSMul 𝕜 (V₂ z)] [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂]
  [VectorBundle 𝕜 F₂ V₂] {b : M → B} {A : ∀ y, V₁ (b y) →L[𝕜] V₂ (b y)} {s : Set M} {x : M}

/-- Applying `TauCeti.DetBundle.map` to a Hom-bundle section `C^n` within `s` at `x` yields a `C^n`
section of the Hom bundle between the determinant lines. -/
theorem ContMDiffWithinAt.detBundle_map
    (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    (hA : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) n (fun y ↦ TotalSpace.mk' (𝕜 →L[𝕜] 𝕜)
      (E := fun z ↦ TauCeti.DetBundle 𝕜 F₁ V₁ z →L[𝕜] TauCeti.DetBundle 𝕜 F₂ V₂ z) (b y)
      (TauCeti.DetBundle.map hr (A y))) s x := by
  rw [contMDiffWithinAt_hom_bundle] at hA ⊢
  refine ⟨hA.1, ?_⟩
  let Φ : (F₁ →L[𝕜] F₂) → (𝕜 →L[𝕜] 𝕜) := fun T ↦
    ((Module.finBasis 𝕜 F₂).continuousDet fun j ↦
      T (Module.finBasis 𝕜 F₁ (Fin.cast hr.symm j))) • ContinuousLinearMap.id 𝕜 𝕜
  have hΦ : ContDiff 𝕜 n Φ :=
    (((Module.finBasis 𝕜 F₂).continuousDet.contDiff.comp (contDiff_pi.2 fun j ↦
      (ContinuousLinearMap.apply 𝕜 F₂ (Module.finBasis 𝕜 F₁ (Fin.cast hr.symm j))).contDiff)).smul
        contDiff_const)
  refine (hΦ.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hA.2).congr_of_eventuallyEq_insert ?_
  filter_upwards
    [hA.1.insert.continuousWithinAt.eventually_mem_baseSet_trivializationAt F₁ V₁,
      hA.1.insert.continuousWithinAt.eventually_mem_baseSet_trivializationAt F₂ V₂]
    with y hy₁ hy₂
  exact TauCeti.DetBundle.inCoordinates_map hr hy₁ hy₂ (A y)

/-- Applying `TauCeti.DetBundle.map` to a Hom-bundle section `C^n` at `x` yields a `C^n` section
of the Hom bundle between the determinant lines. -/
theorem ContMDiffAt.detBundle_map
    (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    (hA : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) n (fun y ↦ TotalSpace.mk' (𝕜 →L[𝕜] 𝕜)
      (E := fun z ↦ TauCeti.DetBundle 𝕜 F₁ V₁ z →L[𝕜] TauCeti.DetBundle 𝕜 F₂ V₂ z) (b y)
      (TauCeti.DetBundle.map hr (A y))) x :=
  ContMDiffWithinAt.detBundle_map hr hA

/-- Applying `TauCeti.DetBundle.map` to a Hom-bundle section `C^n` on `s` yields a `C^n` section
of the Hom bundle between the determinant lines. -/
theorem ContMDiffOn.detBundle_map
    (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    (hA : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) n (fun y ↦ TotalSpace.mk' (𝕜 →L[𝕜] 𝕜)
      (E := fun z ↦ TauCeti.DetBundle 𝕜 F₁ V₁ z →L[𝕜] TauCeti.DetBundle 𝕜 F₂ V₂ z) (b y)
      (TauCeti.DetBundle.map hr (A y))) s :=
  fun y hy ↦ (hA y hy).detBundle_map hr

/-- Applying `TauCeti.DetBundle.map` to a `C^n` Hom-bundle section yields a `C^n` section of the
Hom bundle between the determinant lines. -/
theorem ContMDiff.detBundle_map
    (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) n (fun y ↦ TotalSpace.mk' (𝕜 →L[𝕜] 𝕜)
      (E := fun z ↦ TauCeti.DetBundle 𝕜 F₁ V₁ z →L[𝕜] TauCeti.DetBundle 𝕜 F₂ V₂ z) (b y)
      (TauCeti.DetBundle.map hr (A y))) :=
  fun y ↦ (hA y).detBundle_map hr

/-- A `C^n` Hom-bundle section between equal-rank finite-dimensional bundles induces a `C^n` map
between the total spaces of their determinant lines. -/
theorem ContMDiff.totalSpaceMap_detBundle_map (hr : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    {A : ∀ x, V₁ x →L[𝕜] V₂ x}
    (hA : ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) x (A x))) :
    ContMDiff (IB.prod 𝓘(𝕜)) (IB.prod 𝓘(𝕜)) n
      (fun p : TotalSpace 𝕜 (TauCeti.DetBundle 𝕜 F₁ V₁) ↦
        TotalSpace.mk' 𝕜 p.proj (TauCeti.DetBundle.map hr (A p.proj) p.snd)) :=
  (TauCeti.contMDiff_hom_bundle_iff (IB := IB) (fun x ↦ TauCeti.DetBundle.map hr (A x))).1
    (hA.detBundle_map hr)

end Map

end DetBundle
