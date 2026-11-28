/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Topology.VectorBundle.Dual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Smooth transpose maps and duality in vector bundles

For a vector bundle `V` over `B`, Mathlib realizes `StrongDual 𝕜 (V x)` as the Hom bundle into
`Bundle.Trivial B 𝕜`. Thus fibrewise precomposition gives `C^n` regularity of fibrewise dual
(transpose) maps (`ContMDiffWithinAt.clm_bundle_dual_precomp`). In finite rank over a complete
field, this upgrades to an equivalence (`TauCeti.contMDiffWithinAt_clm_bundle_dual_precomp_iff`,
`TauCeti.contMDiff_clm_bundle_dual_precomp_iff`,
`TauCeti.contMDiff_totalSpaceMap_dual_precomp_iff`), inducing dual bundle diffeomorphisms
(`TauCeti.bundleDualDiffeomorph`, `TauCeti.exists_bundleDiffeomorph_dual_precomp_iff`).

## References
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapters 10–11.
-/

public section

noncomputable section

open Bundle FiberBundle Set
open scoped Manifold ContDiff Topology

section

variable {𝕜 EB EM HB HM B M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HB] [TopologicalSpace HM] {IB : ModelWithCorners 𝕜 EB HB}
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace B] [ChartedSpace HB B]
  [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}

section Precomp

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {V₁ V₂ : B → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]

section

variable {b : M → B} {s : Set M} {x : M} {A : ∀ y, V₁ (b y) →L[𝕜] V₂ (b y)}

/-- Fibrewise dual (transpose) of a `C^n` Hom-bundle section is `C^n` within `s` at `x`. -/
theorem ContMDiffWithinAt.clm_bundle_dual_precomp
    (hA : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun y ↦ TotalSpace.mk'
      (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁)) n (fun y ↦
      TotalSpace.mk' (StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁) (E := fun z ↦
        StrongDual 𝕜 (V₂ z) →L[𝕜] StrongDual 𝕜 (V₁ z)) (b y) (.precomp 𝕜 (A y))) s x :=
  hA.clm_bundle_precomp (F₃ := 𝕜) (Trivial B 𝕜)

/-- Fibrewise dual (transpose) of a Hom-bundle section `C^n` at `x` is `C^n` at `x`. -/
theorem ContMDiffAt.clm_bundle_dual_precomp
    (hA : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun y ↦ TotalSpace.mk'
      (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁)) n (fun y ↦
      TotalSpace.mk' (StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁) (E := fun z ↦
        StrongDual 𝕜 (V₂ z) →L[𝕜] StrongDual 𝕜 (V₁ z)) (b y) (.precomp 𝕜 (A y))) x :=
  ContMDiffWithinAt.clm_bundle_dual_precomp hA

/-- Fibrewise dual (transpose) of a Hom-bundle section `C^n` on `s` is `C^n` on `s`. -/
theorem ContMDiffOn.clm_bundle_dual_precomp
    (hA : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun y ↦ TotalSpace.mk'
      (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁)) n (fun y ↦
      TotalSpace.mk' (StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁) (E := fun z ↦
        StrongDual 𝕜 (V₂ z) →L[𝕜] StrongDual 𝕜 (V₁ z)) (b y) (.precomp 𝕜 (A y))) s :=
  fun y hy ↦ (hA y hy).clm_bundle_dual_precomp

/-- Fibrewise dual (transpose) of a `C^n` Hom-bundle section is `C^n`. -/
theorem ContMDiff.clm_bundle_dual_precomp
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun y ↦ TotalSpace.mk'
      (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁)) n (fun y ↦
      TotalSpace.mk' (StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁) (E := fun z ↦
        StrongDual 𝕜 (V₂ z) →L[𝕜] StrongDual 𝕜 (V₁ z)) (b y) (.precomp 𝕜 (A y))) :=
  fun y ↦ (hA y).clm_bundle_dual_precomp

end

namespace TauCeti

section FiniteRankDual

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₂]

/-- Over a complete field with finite-dimensional target model fibre `F₂`, a Hom-bundle section
along `b` is `C^n` within `s` at `x` iff its fibrewise dual (transpose) section is. -/
theorem contMDiffWithinAt_clm_bundle_dual_precomp_iff {b : M → B}
    {A : ∀ y, V₁ (b y) →L[𝕜] V₂ (b y)} {s : Set M} {x : M} :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁)) n (fun y ↦
        TotalSpace.mk' (StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁) (E := fun z ↦
          StrongDual 𝕜 (V₂ z) →L[𝕜] StrongDual 𝕜 (V₁ z)) (b y) (.precomp 𝕜 (A y))) s x ↔
      ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun y ↦ TotalSpace.mk'
        (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) s x := by
  refine ⟨fun hdual ↦ ?_, ContMDiffWithinAt.clm_bundle_dual_precomp⟩
  rw [contMDiffWithinAt_hom_bundle] at hdual ⊢
  refine ⟨hdual.1, ?_⟩
  let _ : NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 F₂)) := inferInstance
  let _ : NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 F₂)) := inferInstance
  let j₂ := inclusionInDoubleDualEquiv 𝕜 F₂
  let L_inv : (StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁) →L[𝕜] F₁ →L[𝕜] F₂ :=
    (ContinuousLinearMap.compL 𝕜 F₁ (StrongDual 𝕜 (StrongDual 𝕜 F₂)) F₂
      j₂.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.flipₗᵢ 𝕜 (StrongDual 𝕜 F₂) F₁ 𝕜).toLinearIsometry.toContinuousLinearMap
  have hret (T : F₁ →L[𝕜] F₂) : L_inv (ContinuousLinearMap.precomp 𝕜 T) = T := by
    ext v; apply j₂.injective; ext α
    simp [L_inv, j₂, NormedSpace.dual_def]
  have hcomp := L_inv.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hdual.2
  have heq : (fun y ↦ ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ (b x) (b y) (b x) (b y) (A y))
      =ᶠ[𝓝[insert x s] x] fun y ↦ L_inv (ContinuousLinearMap.inCoordinates (StrongDual 𝕜 F₂)
        (fun z ↦ StrongDual 𝕜 (V₂ z)) (StrongDual 𝕜 F₁) (fun z ↦ StrongDual 𝕜 (V₁ z))
        (b x) (b y) (b x) (b y) (.precomp 𝕜 (A y))) := by
    filter_upwards
      [hdual.1.insert.continuousWithinAt.eventually_mem_baseSet_trivializationAt F₁ V₁]
      with y hy₁
    rw [ContinuousLinearMap.inCoordinates_precomp (F₃ := 𝕜) (Trivial B 𝕜) (A y) hy₁
      (by simp [Trivial.eq_trivialization]), hret]
  exact hcomp.congr_of_eventuallyEq_insert heq

/-- Over a complete field with finite-dimensional target model fibre `F₂`, a Hom-bundle section
along `b` is `C^n` iff its fibrewise dual (transpose) section is `C^n`. -/
theorem contMDiff_clm_bundle_dual_precomp_iff {b : M → B} {A : ∀ y, V₁ (b y) →L[𝕜] V₂ (b y)} :
    ContMDiff IM (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁)) n (fun y ↦
        TotalSpace.mk' (StrongDual 𝕜 F₂ →L[𝕜] StrongDual 𝕜 F₁) (E := fun z ↦
          StrongDual 𝕜 (V₂ z) →L[𝕜] StrongDual 𝕜 (V₁ z)) (b y) (.precomp 𝕜 (A y))) ↔
      ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) :=
  forall_congr' fun x ↦ by simpa only [← contMDiffWithinAt_univ] using
    contMDiffWithinAt_clm_bundle_dual_precomp_iff (s := univ) (x := x)

variable [FiniteDimensional 𝕜 F₁]

/-- In finite dimensions over a complete field, the total-space map induced by the fibrewise dual
of `ψ : ∀ x, V₁ x →L[𝕜] V₂ x` is `C^n` iff the total-space map induced by `ψ` is `C^n`. -/
theorem contMDiff_totalSpaceMap_dual_precomp_iff (ψ : ∀ x, V₁ x →L[𝕜] V₂ x) :
    ContMDiff (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂)) (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₁)) n
        (fun p : TotalSpace (StrongDual 𝕜 F₂) (fun x ↦ StrongDual 𝕜 (V₂ x)) ↦ TotalSpace.mk'
          (StrongDual 𝕜 F₁) (E := fun x ↦ StrongDual 𝕜 (V₁ x)) p.proj
          (.precomp 𝕜 (ψ p.proj) p.snd)) ↔
      ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
        (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (ψ p.proj p.snd)) := by
  rw [← contMDiff_hom_bundle_iff (IB := IB) (fun x ↦ ContinuousLinearMap.precomp 𝕜 (ψ x)),
    ← contMDiff_hom_bundle_iff (IB := IB) ψ]
  exact contMDiff_clm_bundle_dual_precomp_iff (b := id)

/-- `C^n` diffeomorphism of dual total spaces induced by a family of fibrewise continuous linear
equivalences with `C^n` total-space map. -/
def bundleDualDiffeomorph (e : ∀ x, V₁ x ≃L[𝕜] V₂ x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))) :
    TotalSpace (StrongDual 𝕜 F₂) (fun x ↦ StrongDual 𝕜 (V₂ x)) ≃ₘ^n⟮
      IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂), IB.prod 𝓘(𝕜, StrongDual 𝕜 F₁)⟯
      TotalSpace (StrongDual 𝕜 F₁) (fun x ↦ StrongDual 𝕜 (V₁ x)) :=
  bundleDiffeomorph (bundleDualEquiv e) <|
    ((contMDiff_totalSpaceMap_dual_precomp_iff (IB := IB) (n := n)
      (fun x ↦ (e x).toContinuousLinearMap)).2 he).congr fun _ ↦ by simp

/-- Evaluation of `bundleDualDiffeomorph`. -/
@[simp] theorem bundleDualDiffeomorph_apply (e : ∀ x, V₁ x ≃L[𝕜] V₂ x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))
    (p : TotalSpace (StrongDual 𝕜 F₂) (fun x ↦ StrongDual 𝕜 (V₂ x))) :
    bundleDualDiffeomorph e he p =
      ⟨p.proj, ContinuousLinearMap.precomp 𝕜 (e p.proj).toContinuousLinearMap p.snd⟩ := by
  simp [bundleDualDiffeomorph]

/-- Evaluation of the inverse of `bundleDualDiffeomorph`. -/
@[simp] theorem bundleDualDiffeomorph_symm_apply (e : ∀ x, V₁ x ≃L[𝕜] V₂ x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))
    (p : TotalSpace (StrongDual 𝕜 F₁) (fun x ↦ StrongDual 𝕜 (V₁ x))) :
    (bundleDualDiffeomorph e he).symm p =
      ⟨p.proj, ContinuousLinearMap.precomp 𝕜 (e p.proj).symm.toContinuousLinearMap p.snd⟩ := by
  simp [bundleDualDiffeomorph]

/-- Dualizing the identity family of fibrewise equivalences gives the identity diffeomorphism of
dual total spaces. -/
@[simp] theorem bundleDualDiffeomorph_refl
    [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₁)) n
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₁ p.proj
        (ContinuousLinearEquiv.refl 𝕜 (V₁ p.proj) p.snd)) := by
      simpa only [ContinuousLinearEquiv.coe_refl, id_eq] using contMDiff_id) :
    bundleDualDiffeomorph (IB := IB) (n := n)
        (fun x ↦ ContinuousLinearEquiv.refl 𝕜 (V₁ x)) he =
      Diffeomorph.refl (IB.prod 𝓘(𝕜, StrongDual 𝕜 F₁))
        (TotalSpace (StrongDual 𝕜 F₁) (fun x ↦ StrongDual 𝕜 (V₁ x))) n := by
  refine Diffeomorph.ext fun p ↦ ?_
  simp

/-- Dualizing a composite of fibrewise equivalences reverses the order of the induced dual
bundle diffeomorphisms. -/
theorem bundleDualDiffeomorph_trans {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
    [FiniteDimensional 𝕜 F₃] {V₃ : B → Type*}
    [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
    [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
    [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
    {e₁ : ∀ x, V₁ x ≃L[𝕜] V₂ x} {e₂ : ∀ x, V₂ x ≃L[𝕜] V₃ x}
    (he₁ : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (e₁ p.proj p.snd)))
    (he₂ : ContMDiff (IB.prod 𝓘(𝕜, F₂)) (IB.prod 𝓘(𝕜, F₃)) n
      (fun p : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₃ p.proj (e₂ p.proj p.snd)))
    (he₁₂ : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₃)) n
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₃ p.proj ((e₁ p.proj).trans (e₂ p.proj) p.snd)) :=
      he₂.comp he₁) :
    bundleDualDiffeomorph (IB := IB) (n := n) (fun x ↦ (e₁ x).trans (e₂ x)) he₁₂ =
      (bundleDualDiffeomorph (IB := IB) (n := n) e₂ he₂).trans
        (bundleDualDiffeomorph (IB := IB) (n := n) e₁ he₁) := by
  refine Diffeomorph.ext fun p ↦ ?_
  simp only [Diffeomorph.coe_trans, Function.comp_apply, bundleDualDiffeomorph_apply]
  congr 1

/-- In finite dimensions over a complete field, the fibrewise dual of `ψ : ∀ x, V₁ x →L[𝕜] V₂ x`
underlies a `C^n` diffeomorphism of dual total spaces iff `ψ` underlies a `C^n` diffeomorphism of
the original total spaces. -/
theorem exists_bundleDiffeomorph_dual_precomp_iff (ψ : ∀ x, V₁ x →L[𝕜] V₂ x) :
    (∃ Φ : TotalSpace (StrongDual 𝕜 F₂) (fun x ↦ StrongDual 𝕜 (V₂ x)) ≃ₘ^n⟮
        IB.prod 𝓘(𝕜, StrongDual 𝕜 F₂), IB.prod 𝓘(𝕜, StrongDual 𝕜 F₁)⟯
        TotalSpace (StrongDual 𝕜 F₁) (fun x ↦ StrongDual 𝕜 (V₁ x)),
        ⇑Φ = fun p ↦ TotalSpace.mk' (StrongDual 𝕜 F₁) (E := fun x ↦ StrongDual 𝕜 (V₁ x))
          p.proj (.precomp 𝕜 (ψ p.proj) p.snd)) ↔
      ∃ Ψ : TotalSpace F₁ V₁ ≃ₘ^n⟮IB.prod 𝓘(𝕜, F₁), IB.prod 𝓘(𝕜, F₂)⟯ TotalSpace F₂ V₂,
        ⇑Ψ = fun p ↦ TotalSpace.mk' F₂ p.proj (ψ p.proj p.snd) := by
  rw [exists_bundleDiffeomorph_iff (fun x ↦ (ContinuousLinearMap.precomp 𝕜 (ψ x) :
      StrongDual 𝕜 (V₂ x) →L[𝕜] StrongDual 𝕜 (V₁ x))),
    exists_bundleDiffeomorph_iff ψ, contMDiff_totalSpaceMap_dual_precomp_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have := VectorBundle.isTopologicalAddGroup 𝕜 F₁ V₁ x
  have := VectorBundle.continuousSMul 𝕜 F₁ V₁ x
  let := FiberBundle.t2Space F₁ V₁ x
  let := FiberBundle.t2Space F₂ V₂ x
  let := VectorBundle.finiteDimensional 𝕜 F₁ V₁ x
  let := VectorBundle.finiteDimensional 𝕜 F₂ V₂ x
  exact (ψ x).precomp_bijective_iff_of_finiteDimensional

end FiniteRankDual

end TauCeti

end Precomp

end
