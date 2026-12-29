/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Notation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Smoothness of the complex bundle of a complex structure

Let `V` be a real vector bundle over a manifold `B`, with model fibre `F`, and let `J` be a
continuous complex structure on `V` (`TauCeti.Bundle.ContinuousComplexStructure`). Its fibres
with `J` as multiplication by `i` form the complex vector bundle `J.Fiber`, whose trivializations
are those of `V` corrected by the complex linear part `(1 - J' b ∘ J' b₀) / 2` of the identity,
with `J' b` the structure `J b` read in the trivialization of `V` at `b₀`. The two bundles have the
same sections, but their charts differ by this correction.

When `J` is differentiable at `b₀` as a section of the endomorphism bundle of `V`, so is the
correction, and a section of `J.Fiber` that is differentiable at `b₀` in the charts of the complex
bundle is differentiable at `b₀` as a section of `V`
(`TauCeti.Bundle.ContinuousComplexStructure.mdifferentiableAt_section_fiberEquiv`). This lets
operators defined on sections of `V`, such as normal Cauchy–Riemann operators read through ambient
derivatives, be stated on sections of the complex bundle `J.Fiber`.

When `J` is `C^n` within a set `s` at `b₀`, the identity of the fibres is `C^n` within the part of
either total space over `s`, at any point over `b₀`, in both directions; no regularity of `V` is
needed for this chart-local statement. When `J` is `C^n` at `b₀`, the identity of the fibres is
also `C^n` at `b₀` as a section of the bundle of real linear maps from `J.Fiber` to `V`
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffAt_hom_fiberEquiv`), so `C^n` bilinear
fields on `V` pull back to `C^n` bilinear fields on `J.Fiber`. When `J` is a global `C^n` section
of the endomorphism bundle of `V`, the identity of the fibres is a `C^n` diffeomorphism between the
total spaces (`TauCeti.Bundle.ContinuousComplexStructure.totalSpaceDiffeomorph`), so it transports
`C^n` sections both ways and is a `C^n` section of the Hom bundle from `V` to `J.Fiber`
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_hom_fiberEquiv_symm`); again no
regularity of `V` is needed. When moreover `V` is a `C^n` real
vector bundle, the induced bundle `J.Fiber`, viewed as a real vector bundle, has `C^n` transition
operators and so is a `C^n` vector bundle
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffVectorBundle_fiber`).

Real linear maps of fibres covering a map of the bases and intertwining two `C^n` complex structures
are `C^n` between the complex bundles when they are `C^n` between the real bundles
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_totalSpace_fiberMapOfIntertwines`), that is,
they form a `C^n` section of the bundle of real linear maps into the pulled-back complex bundle
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_hom_fiberMapOfIntertwines`). Over the identity
of the base, they form a `C^n` section of the bundle of real linear maps between the two complex
bundles (`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_hom_fiberMapOfIntertwines_id`). The
corresponding results for isomorphisms are
`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_totalSpace_fiberEquivOfIntertwines` and
`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_hom_fiberEquivOfIntertwines`.
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]

/-- A section of the complex bundle `J.Fiber` that is differentiable at `b₀` in its complex
charts is differentiable at `b₀` as a section of `V`, provided `J` is differentiable at `b₀` as a
section of the endomorphism bundle of `V`. -/
theorem mdifferentiableAt_section_fiberEquiv (J : ContinuousComplexStructure F V) {b₀ : B}
    (hJ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F))
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) b₀)
    {σ : Π b, J.Fiber b}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, G)) (fun b ↦ TotalSpace.mk' G b (σ b)) b₀) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b ↦ TotalSpace.mk' F b (J.fiberEquiv b (σ b)))
      b₀ := by
  rw [mdifferentiableAt_section_iff] at hσ ⊢
  have hc : MDiffAt (J.coord b₀) b₀ := by
    rw [funext (J.coord_eq_inCoordinates b₀)]
    exact ((mdifferentiableAt_hom_bundle _).1 hJ).2
  have hA : MDiffAt (J.complexLinearPart b₀) b₀ := by
    refine ((mdifferentiableAt_const (c := ContinuousLinearMap.id ℝ F)).sub
      (hc.clm_comp (mdifferentiableAt_const (c := J.coord b₀ b₀)))).const_smul
      (2⁻¹ : ℝ) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦ ?_)
    ext w
    simp [complexLinearPart_apply]
  refine (hA.clm_apply ((J.modelEquiv G b₀ : G →L[ℝ] F).mdifferentiableAt.comp b₀ hσ))
    |>.congr_of_eventuallyEq ?_
  have := FiniteDimensional.completeSpace ℝ F
  filter_upwards [(J.isOpen_unitSet b₀).mem_nhds (J.mem_unitSet_self b₀)] with b hb
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, trivializationAt_apply,
    J.complexLinearPart_modelEquiv_fiberMap G hb]

section Smooth

variable {n : ℕ∞ω} (J : ContinuousComplexStructure F V)

omit [FiniteDimensional ℝ F] in
/-- The correction `J.complexLinearPart b₀` is as regular as the reading `J.coord b₀` of `J` in
the trivialization of `V` at `b₀`. -/
private theorem contMDiffWithinAt_complexLinearPart_of_coord {b₀ b : B} {s : Set B}
    (h : ContMDiffWithinAt IB 𝓘(ℝ, F →L[ℝ] F) n (J.coord b₀) s b) :
    ContMDiffWithinAt IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀) s b := by
  have hA : J.complexLinearPart b₀ = fun b ↦
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ F - (J.coord b₀ b).comp (J.coord b₀ b₀)) :=
    funext fun b ↦ ContinuousLinearMap.ext (J.complexLinearPart_apply b₀ b)
  have hAffine : ContDiff ℝ n (fun T : F →L[ℝ] F ↦
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ F - T.comp (J.coord b₀ b₀))) :=
    (contDiff_const.sub (contDiff_id.clm_comp contDiff_const)).const_smul _
  rw [hA]
  exact hAffine.contDiffAt.comp_contMDiffWithinAt h

omit [FiniteDimensional ℝ F] in
/-- If `J` is `C^n` within `s` at `b₀`, then so is the correction `J.complexLinearPart b₀`. -/
private theorem contMDiffWithinAt_complexLinearPart_self {b₀ : B} {s : Set B}
    (hJ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) s b₀) :
    ContMDiffWithinAt IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀) s b₀ := by
  refine J.contMDiffWithinAt_complexLinearPart_of_coord ?_
  rw [funext (J.coord_eq_inCoordinates b₀)]
  exact ((contMDiffWithinAt_hom_bundle _).1 hJ).2

/-- Where `J.complexLinearPart b₀` is invertible and `C^n` within `s`, so is its inverse. -/
private theorem contMDiffWithinAt_inverse_complexLinearPart {b₀ b : B} {s : Set B}
    (hb : b ∈ J.unitSet b₀)
    (h : ContMDiffWithinAt IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀) s b) :
    ContMDiffWithinAt IB 𝓘(ℝ, F →L[ℝ] F) n
      (fun b ↦ Ring.inverse (J.complexLinearPart b₀ b)) s b := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨u, hu⟩ := (J.mem_unitSet_iff.1 hb).2
  have hi := contDiffAt_ringInverse (n := n) ℝ u
  rw [hu] at hi
  exact hi.comp_contMDiffWithinAt h

/-- If `J` is `C^n` within `s` at `p₀.proj`, then the identity of the fibres, from the total space
of `J.Fiber` to that of `V`, is `C^n` within the part over `s` at `p₀`. -/
theorem contMDiffWithinAt_totalSpace_fiberEquiv {s : Set B} {p₀ : TotalSpace G J.Fiber}
    (hJ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) s p₀.proj) :
    ContMDiffWithinAt (IB.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : TotalSpace G J.Fiber ↦ TotalSpace.mk' F p.proj (J.fiberEquiv p.proj p.snd))
      (π G J.Fiber ⁻¹' s) p₀ := by
  have := FiniteDimensional.completeSpace ℝ F
  rw [contMDiffWithinAt_totalSpace_iff]
  have hproj : ContMDiffWithinAt (IB.prod 𝓘(ℝ, G)) IB n (fun q : TotalSpace G J.Fiber ↦ q.proj)
      (π G J.Fiber ⁻¹' s) p₀ := (contMDiff_proj J.Fiber p₀).contMDiffWithinAt
  refine ⟨hproj, ?_⟩
  have hA := (J.contMDiffWithinAt_complexLinearPart_self hJ).comp p₀ hproj (mapsTo_preimage _ _)
  have hcoord := ((J.modelEquiv G p₀.proj : G →L[ℝ] F).contDiff.comp_contMDiffAt
    (p₀.contMDiffAt_trivializationAt_snd (IB := IB) (n := n))).contMDiffWithinAt
    (s := π G J.Fiber ⁻¹' s)
  -- Near `p₀`, the coordinate in `V` is the complex coordinate, corrected by `J.complexLinearPart`.
  have heq : (fun q : TotalSpace G J.Fiber ↦
      (trivializationAt F V p₀.proj (TotalSpace.mk' F q.proj (J.fiberEquiv q.proj q.snd))).2)
      =ᶠ[𝓝 p₀] fun q ↦ J.complexLinearPart p₀.proj q.proj
        (J.modelEquiv G p₀.proj (trivializationAt G J.Fiber p₀.proj q).2) := by
    filter_upwards [(contMDiff_proj (IB := IB) (n := n) J.Fiber
      ).continuous.continuousAt.preimage_mem_nhds
      ((J.isOpen_unitSet p₀.proj).mem_nhds (J.mem_unitSet_self p₀.proj))] with q hq
    rw [trivializationAt_apply, J.complexLinearPart_modelEquiv_fiberMap G hq]
  exact (hA.clm_apply hcoord).congr_of_eventuallyEq (nhdsWithin_le_nhds heq) heq.eq_of_nhds

/-- If `J` is `C^n` within `s` at `p₀.proj`, then the identity of the fibres, from the total space
of `V` to that of `J.Fiber`, is `C^n` within the part over `s` at `p₀`. -/
theorem contMDiffWithinAt_totalSpace_fiberEquiv_symm {s : Set B} {p₀ : TotalSpace F V}
    (hJ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) s p₀.proj) :
    ContMDiffWithinAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, G)) n
      (fun p : TotalSpace F V ↦
        TotalSpace.mk' G (E := J.Fiber) p.proj ((J.fiberEquiv p.proj).symm p.snd))
      (π F V ⁻¹' s) p₀ := by
  have := FiniteDimensional.completeSpace ℝ F
  rw [contMDiffWithinAt_totalSpace_iff]
  have hproj : ContMDiffWithinAt (IB.prod 𝓘(ℝ, F)) IB n (fun q : TotalSpace F V ↦ q.proj)
      (π F V ⁻¹' s) p₀ := (contMDiff_proj V p₀).contMDiffWithinAt
  refine ⟨hproj, ?_⟩
  have hInv := (J.contMDiffWithinAt_inverse_complexLinearPart (J.mem_unitSet_self p₀.proj)
    (J.contMDiffWithinAt_complexLinearPart_self hJ)).comp p₀ hproj (mapsTo_preimage _ _)
  have hcoord := (p₀.contMDiffAt_trivializationAt_snd (IB := IB) (n := n)).contMDiffWithinAt
    (s := π F V ⁻¹' s)
  -- Near `p₀`, the complex coordinate is the coordinate in `V` with the correction
  -- `J.complexLinearPart` undone.
  have heq : (fun q : TotalSpace F V ↦ (trivializationAt G J.Fiber p₀.proj
      (TotalSpace.mk' G (E := J.Fiber) q.proj ((J.fiberEquiv q.proj).symm q.snd))).2) =ᶠ[𝓝 p₀]
      fun q ↦ (J.modelEquiv G p₀.proj).symm (Ring.inverse (J.complexLinearPart p₀.proj q.proj)
        (trivializationAt F V p₀.proj q).2) := by
    filter_upwards [(contMDiff_proj (IB := IB) (n := n) V).continuous.continuousAt.preimage_mem_nhds
      ((trivializationAt F V p₀.proj).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F V p₀.proj))] with q hq
    rw [trivializationAt_apply, ContinuousLinearEquiv.apply_symm_apply,
      J.fiberMap_apply_of_mem G hq]
  exact ((J.modelEquiv G p₀.proj).symm.contDiff.comp_contMDiffWithinAt (hInv.clm_apply hcoord))
    |>.congr_of_eventuallyEq (nhdsWithin_le_nhds heq) heq.eq_of_nhds

/-- If `J` is `C^n` within `s` at `b`, then a section of `J.Fiber` that is `C^n` within `s` at `b`
is `C^n` within `s` at `b` as a section of `V`. -/
theorem contMDiffWithinAt_section_fiberEquiv {s : Set B} {b : B}
    (hJ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) s b)
    {σ : ∀ b, J.Fiber b}
    (hσ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, G)) n (fun b ↦ TotalSpace.mk' G b (σ b)) s b) :
    ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun b ↦ TotalSpace.mk' F b (J.fiberEquiv b (σ b))) s b :=
  (J.contMDiffWithinAt_totalSpace_fiberEquiv G (p₀ := ⟨b, σ b⟩) hJ).comp b hσ fun _ h ↦ h

/-- If `J` is `C^n` within `s` at `b`, then a section of `V` that is `C^n` within `s` at `b` is
`C^n` within `s` at `b` as a section of `J.Fiber`. -/
theorem contMDiffWithinAt_section_fiberEquiv_symm {s : Set B} {b : B}
    (hJ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) s b)
    {σ : ∀ b, V b}
    (hσ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F)) n (fun b ↦ TotalSpace.mk' F b (σ b)) s b) :
    ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, G)) n
      (fun b ↦ TotalSpace.mk' G b ((J.fiberEquiv b).symm (σ b))) s b :=
  (J.contMDiffWithinAt_totalSpace_fiberEquiv_symm G (p₀ := ⟨b, σ b⟩) hJ).comp b hσ fun _ h ↦ h

/-- If `J` is `C^n` at `b₀`, then the identification `J.fiberEquiv` of `J.Fiber` with `V` is `C^n`
at `b₀` as a section of the bundle of real linear maps from `J.Fiber` to `V`. In the
trivializations at `b₀` it reads `J.complexLinearPart b₀ b ∘ J.modelEquiv G b₀`. -/
theorem contMDiffAt_hom_fiberEquiv {b₀ : B}
    (hJ : ContMDiffAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) b₀) :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    ContMDiffAt IB (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun b ↦ J.Fiber b →L[ℝ] V b) b
        (J.fiberEquiv b : J.Fiber b →L[ℝ] V b)) b₀ := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  have := FiniteDimensional.completeSpace ℝ F
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hA := contMDiffWithinAt_univ.1 (J.contMDiffWithinAt_complexLinearPart_self
    hJ.contMDiffWithinAt)
  refine (hA.clm_comp (contMDiffAt_const (c := (J.modelEquiv G b₀ : G →L[ℝ] F))))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [(J.isOpen_unitSet b₀).mem_nhds (J.mem_unitSet_self b₀)] with b hb
  have hbG : b ∈ (trivializationAt G J.Fiber b₀).baseSet := by
    rw [J.baseSet_trivializationAt G]
    exact hb
  have hbV := J.unitSet_subset b₀ hb
  ext z
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_apply _ hbG, ContinuousLinearEquiv.coe_coe,
    J.trivializationAt_symm_apply G hb, Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_symm _ hbV]

variable (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)))

include hJ in
/-- If `J` is a `C^n` section of the endomorphism bundle of `V`, then the identity of the fibres,
from the total space of `V` to that of `J.Fiber`, is `C^n`. -/
theorem contMDiff_totalSpace_fiberEquiv_symm :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, G)) n
      (fun p : TotalSpace F V ↦
        TotalSpace.mk' G (E := J.Fiber) p.proj ((J.fiberEquiv p.proj).symm p.snd)) :=
  fun p₀ ↦ contMDiffWithinAt_univ.1 (by
    simpa using
      J.contMDiffWithinAt_totalSpace_fiberEquiv_symm G (s := univ) (hJ p₀.proj).contMDiffWithinAt)

include hJ in
/-- If `J` is a `C^n` section of the endomorphism bundle of `V`, then the identity of the fibres,
`b ↦ (J.fiberEquiv b).symm`, is a `C^n` section of the bundle of real linear maps from `V` to
`J.Fiber`. -/
theorem contMDiff_hom_fiberEquiv_symm :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun b ↦ V b →L[ℝ] J.Fiber b) b
        ((J.fiberEquiv b).symm : V b →L[ℝ] J.Fiber b)) :=
  letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  (contMDiff_hom_bundle_iff _).2 (J.contMDiff_totalSpace_fiberEquiv_symm G hJ)

/-- If `J` is a `C^n` section of the endomorphism bundle of `V`, then the identity of the fibres is
a `C^n` diffeomorphism from the total space of `J.Fiber` to that of `V`, whose underlying
homeomorphism is `J.totalSpaceHomeomorph G`. -/
def totalSpaceDiffeomorph :
    TotalSpace G J.Fiber ≃ₘ^n⟮IB.prod 𝓘(ℝ, G), IB.prod 𝓘(ℝ, F)⟯ TotalSpace F V :=
  letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  (bundleDiffeomorph (fun b ↦ (J.fiberEquiv b).symm)
    (J.contMDiff_totalSpace_fiberEquiv_symm G hJ)).symm

@[simp]
theorem totalSpaceDiffeomorph_apply (p : TotalSpace G J.Fiber) :
    J.totalSpaceDiffeomorph G hJ p = ⟨p.proj, J.fiberEquiv p.proj p.snd⟩ :=
  letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  bundleDiffeomorph_symm_apply _ _ p

@[simp]
theorem totalSpaceDiffeomorph_symm_apply (p : TotalSpace F V) :
    (J.totalSpaceDiffeomorph G hJ).symm p = ⟨p.proj, (J.fiberEquiv p.proj).symm p.snd⟩ :=
  letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  bundleDiffeomorph_apply _ _ p

@[simp]
theorem toHomeomorph_totalSpaceDiffeomorph :
    (J.totalSpaceDiffeomorph G hJ).toHomeomorph = J.totalSpaceHomeomorph G :=
  Homeomorph.ext fun p ↦
    (J.totalSpaceDiffeomorph_apply G hJ p).trans (J.totalSpaceHomeomorph_apply G p).symm

include hJ in
/-- If `J` is a `C^n` section of the endomorphism bundle of `V`, then the identity of the fibres,
from the total space of `J.Fiber` to that of `V`, is `C^n`. -/
theorem contMDiff_totalSpace_fiberEquiv :
    ContMDiff (IB.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : TotalSpace G J.Fiber ↦ TotalSpace.mk' F p.proj (J.fiberEquiv p.proj p.snd)) :=
  (J.totalSpaceDiffeomorph G hJ).contMDiff.congr fun p ↦ (J.totalSpaceDiffeomorph_apply G hJ p).symm

include hJ in
/-- If `J` is a `C^n` section of the endomorphism bundle of `V`, then a `C^n` section of `J.Fiber`
is a `C^n` section of `V`. -/
theorem contMDiff_section_fiberEquiv {σ : ∀ b, J.Fiber b}
    (hσ : ContMDiff IB (IB.prod 𝓘(ℝ, G)) n (fun b ↦ TotalSpace.mk' G b (σ b))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F)) n
      (fun b ↦ TotalSpace.mk' F b (J.fiberEquiv b (σ b))) :=
  (J.contMDiff_totalSpace_fiberEquiv G hJ).comp hσ

include hJ in
/-- If `J` is a `C^n` section of the endomorphism bundle of `V`, then a `C^n` section of `V` is a
`C^n` section of `J.Fiber`. -/
theorem contMDiff_section_fiberEquiv_symm {σ : ∀ b, V b}
    (hσ : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (fun b ↦ TotalSpace.mk' F b (σ b))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, G)) n
      (fun b ↦ TotalSpace.mk' G b ((J.fiberEquiv b).symm (σ b))) :=
  (J.contMDiff_totalSpace_fiberEquiv_symm G hJ).comp hσ

section ContMDiffVectorBundle

variable [ContMDiffVectorBundle n F V IB]

include hJ in
omit [FiniteDimensional ℝ F] in
private theorem contMDiffOn_complexLinearPart (b₀ : B) :
    ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀)
      (trivializationAt F V b₀).baseSet := by
  have hc := (trivializationAt (F →L[ℝ] F) (fun b ↦ V b →L[ℝ] V b) b₀
    ).contMDiffOn_section_baseSet_iff.1 hJ.contMDiffOn
  simp only [hom_trivializationAt_apply, hom_trivializationAt_baseSet, inter_self] at hc
  rw [← funext (J.coord_eq_inCoordinates b₀)] at hc
  exact fun b hb ↦ J.contMDiffWithinAt_complexLinearPart_of_coord (hc b hb)

include hJ in
/-- If `V` is a `C^n` real vector bundle and `J` is a `C^n` section of its endomorphism bundle,
then the induced bundle `J.Fiber`, viewed as a real vector bundle, is a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_fiber :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    ContMDiffVectorBundle n G J.Fiber IB := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  constructor
  intro e e' he he'
  obtain ⟨b₀, rfl⟩ := J.exists_eq_trivializationAt G e
  obtain ⟨b₁, rfl⟩ := J.exists_eq_trivializationAt G e'
  have hsub := inter_subset_inter (J.unitSet_subset b₀) (J.unitSet_subset b₁)
  have hA (b : B) := (J.contMDiffOn_complexLinearPart hJ b).mono (J.unitSet_subset b)
  have hInv : ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n
      (fun b ↦ Ring.inverse (J.complexLinearPart b₁ b)) (J.unitSet b₁) :=
    fun b hb ↦ J.contMDiffWithinAt_inverse_complexLinearPart hb (hA b₁ b hb)
  have hT := (contMDiffOn_coordChangeL (IB := IB) (n := n)
    (trivializationAt F V b₀) (trivializationAt F V b₁)).mono hsub
  have hReal : ContMDiffOn IB 𝓘(ℝ, G →L[ℝ] G) n (fun b ↦
      ((J.modelEquiv G b₁).symm : F →L[ℝ] G).comp ((Ring.inverse (J.complexLinearPart b₁ b)).comp
        (((trivializationAt F V b₀).coordChangeL ℝ (trivializationAt F V b₁) b : F →L[ℝ] F).comp
          ((J.complexLinearPart b₀ b).comp (J.modelEquiv G b₀ : G →L[ℝ] F)))))
      (J.unitSet b₀ ∩ J.unitSet b₁) :=
    contMDiffOn_const.clm_comp ((hInv.mono inter_subset_right).clm_comp
      (hT.clm_comp (((hA b₀).mono inter_subset_left).clm_comp contMDiffOn_const)))
  rw [J.baseSet_trivializationAt, J.baseSet_trivializationAt]
  refine hReal.congr fun b hb ↦ ?_
  rw [← Trivialization.restrictScalars_coordChangeL ℝ ℂ]
  ext z
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    J.coordChangeL_trivializationAt_apply G hb]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

end ContMDiffVectorBundle

/-! ### Bundle maps intertwining complex structures -/

section Intertwines

variable {EB' HB' B' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : B' → Type*} [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)] [∀ b, TopologicalSpace (W b)]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul ℝ (W b)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ F' = 2 * finrank ℂ G')] {K : ContinuousComplexStructure F' W}
  (hK : ContMDiff IB' (IB'.prod 𝓘(ℝ, F' →L[ℝ] F')) n
    (fun b ↦ TotalSpace.mk' (F' →L[ℝ] F') (E := fun b ↦ W b →L[ℝ] W b) b (K b)))

include hJ hK in
/-- If `J` and `K` are `C^n` and the real linear maps `L b : V b → W (f b)` are `C^n` on total
spaces, then so are the complex linear maps `J.fiberMapOfIntertwines K L hL`. This is the `C^n`
counterpart of `TauCeti.Bundle.ContinuousComplexStructure.continuous_fiberMapOfIntertwines`. -/
theorem contMDiff_totalSpace_fiberMapOfIntertwines {f : B → B'} {L : ∀ b, V b →L[ℝ] W (f b)}
    (hL : ∀ b v, L b (J b v) = K (f b) (L b v))
    (hc : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB'.prod 𝓘(ℝ, F')) n
      fun p : TotalSpace F V ↦ TotalSpace.mk' F' (f p.proj) (L p.proj p.snd)) :
    ContMDiff (IB.prod 𝓘(ℝ, G)) (IB'.prod 𝓘(ℝ, G')) n fun p : TotalSpace G J.Fiber ↦
      TotalSpace.mk' G' (f p.proj) (J.fiberMapOfIntertwines K L hL p.proj p.snd) :=
  -- Both sides are `(K.fiberEquiv (f b))⁻¹ ∘ L b ∘ J.fiberEquiv b` on the fibre over `b`.
  ((K.contMDiff_totalSpace_fiberEquiv_symm G' hK).comp
    (hc.comp (J.contMDiff_totalSpace_fiberEquiv G hJ))).congr fun _ ↦ by
      simp only [Function.comp_apply, fiberMapOfIntertwines_apply]

include hJ hK in
/-- If `J` and `K` are `C^n` and the real linear isomorphisms `e b : V b ≃ W (f b)` are `C^n` on
total spaces, then so are the complex linear isomorphisms `J.fiberEquivOfIntertwines K e he`. This
is the `C^n` counterpart of
`TauCeti.Bundle.ContinuousComplexStructure.continuous_fiberEquivOfIntertwines`. -/
theorem contMDiff_totalSpace_fiberEquivOfIntertwines {f : B → B'} {e : ∀ b, V b ≃L[ℝ] W (f b)}
    (he : ∀ b v, e b (J b v) = K (f b) (e b v))
    (hc : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB'.prod 𝓘(ℝ, F')) n
      fun p : TotalSpace F V ↦ TotalSpace.mk' F' (f p.proj) (e p.proj p.snd)) :
    ContMDiff (IB.prod 𝓘(ℝ, G)) (IB'.prod 𝓘(ℝ, G')) n fun p : TotalSpace G J.Fiber ↦
      TotalSpace.mk' G' (f p.proj) (J.fiberEquivOfIntertwines K e he p.proj p.snd) :=
  (J.contMDiff_totalSpace_fiberMapOfIntertwines G hJ G' hK
    (L := fun b ↦ (e b : V b →L[ℝ] W (f b))) he hc).congr fun p ↦
      congrArg (TotalSpace.mk' G' (f p.proj))
        (DFunLike.congr_fun (J.coe_fiberEquivOfIntertwines K e he p.proj) p.snd)

section Pullback

variable {Φ : Type*} [FunLike Φ B B'] [ContinuousMapClass Φ B B'] {f : Φ}

include hJ hK in
/-- If `J` and `K` are `C^n` and the real linear maps `L b : V b → W (f b)` over a map `f` are
`C^n` on total spaces, then the complex linear maps `J.fiberMapOfIntertwines K L hL` form a `C^n`
section of the bundle of real linear maps from `J.Fiber` to the pullback of `K.Fiber` along `f`. For
maps over the identity, see
`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_hom_fiberMapOfIntertwines_id`. -/
theorem contMDiff_hom_fiberMapOfIntertwines {L : ∀ b, V b →L[ℝ] W (f b)}
    (hL : ∀ b v, L b (J b v) = K (f b) (L b v))
    (hc : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB'.prod 𝓘(ℝ, F')) n
      fun p : TotalSpace F V ↦ TotalSpace.mk' F' (f p.proj) (L p.proj p.snd)) :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G' K.Fiber
    ContMDiff IB (IB.prod 𝓘(ℝ, G →L[ℝ] G')) n (fun b ↦
      TotalSpace.mk' (G →L[ℝ] G')
        (E := fun b ↦ J.Fiber b →L[ℝ] ((f : B → B') *ᵖ K.Fiber) b) b
        ((J.fiberMapOfIntertwines K L hL b).restrictScalars ℝ :
          J.Fiber b →L[ℝ] K.Fiber (f b))) := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G' K.Fiber
  -- The base map is the projection of the total-space map along the zero section of `V`.
  have hf : ContMDiff IB IB' n f :=
    (contMDiff_proj W).comp (hc.comp (contMDiff_zeroSection ℝ (F := F) (E := V)))
  refine (contMDiff_hom_bundle_iff (E₁ := J.Fiber) (E₂ := (f : B → B') *ᵖ K.Fiber) _).2
    ((Bundle.Pullback.contMDiff_iff (E := K.Fiber) f hf).2 ⟨contMDiff_proj _, ?_⟩)
  -- `Pullback.lift f` reads a point of the pullback in `K.Fiber` over `f`, and `restrictScalars`
  -- does not change the underlying map (`ContinuousLinearMap.coe_restrictScalars'`).
  refine (J.contMDiff_totalSpace_fiberMapOfIntertwines G hJ G' hK hL hc).congr fun p ↦ ?_
  exact (Pullback.lift_mk (E := K.Fiber) (f : B → B') p.proj _).trans
    (congrArg (TotalSpace.mk' G' (E := K.Fiber) (f p.proj))
      (congrFun (ContinuousLinearMap.coe_restrictScalars' (R := ℝ)
        (J.fiberMapOfIntertwines K L hL p.proj)) p.snd))

include hJ hK in
/-- If `J` and `K` are `C^n` and the real linear isomorphisms `e b : V b ≃ W (f b)` over a map `f`
are `C^n` on total spaces, then the complex linear isomorphisms `J.fiberEquivOfIntertwines K e he`
form a `C^n` section of the bundle of real linear maps from `J.Fiber` to the pullback of `K.Fiber`
along `f`. -/
theorem contMDiff_hom_fiberEquivOfIntertwines {e : ∀ b, V b ≃L[ℝ] W (f b)}
    (he : ∀ b v, e b (J b v) = K (f b) (e b v))
    (hc : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB'.prod 𝓘(ℝ, F')) n
      fun p : TotalSpace F V ↦ TotalSpace.mk' F' (f p.proj) (e p.proj p.snd)) :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G' K.Fiber
    ContMDiff IB (IB.prod 𝓘(ℝ, G →L[ℝ] G')) n (fun b ↦
      TotalSpace.mk' (G →L[ℝ] G')
        (E := fun b ↦ J.Fiber b →L[ℝ] ((f : B → B') *ᵖ K.Fiber) b) b
        ((J.fiberEquivOfIntertwines K e he b).restrictScalars' ℝ :
          J.Fiber b →L[ℝ] K.Fiber (f b))) := by
  simp only [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
    coe_fiberEquivOfIntertwines]
  exact J.contMDiff_hom_fiberMapOfIntertwines G hJ G' hK he hc

end Pullback

variable {W₀ : B → Type*} [∀ b, AddCommGroup (W₀ b)] [∀ b, Module ℝ (W₀ b)]
  [∀ b, TopologicalSpace (W₀ b)] [∀ b, IsTopologicalAddGroup (W₀ b)] [∀ b, ContinuousSMul ℝ (W₀ b)]
  [TopologicalSpace (TotalSpace F' W₀)] [FiberBundle F' W₀] [VectorBundle ℝ F' W₀]
  {K₀ : ContinuousComplexStructure F' W₀}
  (hK₀ : ContMDiff IB (IB.prod 𝓘(ℝ, F' →L[ℝ] F')) n
    (fun b ↦ TotalSpace.mk' (F' →L[ℝ] F') (E := fun b ↦ W₀ b →L[ℝ] W₀ b) b (K₀ b)))

include hJ hK₀ in
/-- A `C^n` bundle map over the identity that intertwines two `C^n` complex structures is a `C^n`
bundle map between the complex bundles, seen as real bundles, for any complex model fibres. -/
theorem contMDiff_hom_fiberMapOfIntertwines_id {L : ∀ b, V b →L[ℝ] W₀ b}
    (hL : ∀ b v, L b (J b v) = K₀ b (L b v))
    (hLn : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F')) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F') (E := fun b ↦ V b →L[ℝ] W₀ b) b (L b))) :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G' K₀.Fiber
    ContMDiff IB (IB.prod 𝓘(ℝ, G →L[ℝ] G')) n
      (fun b ↦ TotalSpace.mk' (G →L[ℝ] G') (E := fun b ↦ J.Fiber b →L[ℝ] K₀.Fiber b) b
        ((J.fiberMapOfIntertwines K₀ (f := id) L hL b).restrictScalars ℝ)) :=
  letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  letI := VectorBundle.restrictScalars ℝ ℂ G' K₀.Fiber
  (contMDiff_hom_bundle_iff (E₁ := J.Fiber) (E₂ := K₀.Fiber)
    fun b ↦ (J.fiberMapOfIntertwines K₀ (f := id) L hL b).restrictScalars ℝ).2
    (J.contMDiff_totalSpace_fiberMapOfIntertwines G hJ G' hK₀ (f := id) hL
      ((contMDiff_hom_bundle_iff _).1 hLn))

end Intertwines

end Smooth

end TauCeti.Bundle.ContinuousComplexStructure
