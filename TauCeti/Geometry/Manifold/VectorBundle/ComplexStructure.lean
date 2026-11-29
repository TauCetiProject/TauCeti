/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Notation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiable sections of the complex bundle of a complex structure

Let `V` be a real vector bundle over a manifold `B`, with model fibre `F`, and let `J` be a
continuous complex structure on `V` (`TauCeti.Bundle.ContinuousComplexStructure`). Its fibres
with `J` as multiplication by `i` form the complex vector bundle `J.Fiber`, whose trivializations
are those of `V` corrected by the complex linear part `(1 - J' b ∘ J' b₀) / 2` of the identity,
with `J' b` the structure `J b` read in the trivialization of `V` at `b₀`. The two bundles have the
same sections, but their charts differ by this correction.

When `J` is differentiable at `b₀` as a section of the endomorphism bundle of `V`, so is the
correction, and a section of `J.Fiber` that is differentiable at `b₀` in the charts of the complex
bundle is differentiable at `b₀` as a section of `V`
(`TauCeti.Bundle.ContinuousComplexStructure.mdifferentiableAt_totalSpace_fiberEquiv`). This lets
operators defined on sections of `V`, such as normal Cauchy–Riemann operators read through ambient
derivatives, be stated on sections of the complex bundle `J.Fiber`.

When the complex structure is `C^n`, the induced bundle has `C^n` transition operators over the
real base, and the identity of the fibres is `C^n` between the total spaces of the real and
complex bundles, in both directions; so it transports `C^n` sections both ways.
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
theorem mdifferentiableAt_totalSpace_fiberEquiv (J : ContinuousComplexStructure F V) {b₀ : B}
    (hJ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F))
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) b₀)
    {σ : Π b, J.Fiber b}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, G)) (fun b ↦ TotalSpace.mk' G b (σ b)) b₀) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b ↦ TotalSpace.mk' F b (J.fiberEquiv b (σ b)))
      b₀ := by
  rw [mdifferentiableAt_section] at hσ ⊢
  have hc : MDiffAt (J.coord b₀) b₀ := by
    refine ((mdifferentiableAt_hom_bundle _).1 hJ).2.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F V b₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V b₀)] with b hb
    ext w
    rw [← (trivializationAt F V b₀).continuousLinearMapAt_symmL (R := ℝ) hb w, J.coord_apply hb,
      (trivializationAt F V b₀).continuousLinearMapAt_symmL (R := ℝ) hb w]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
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
  have hb' : b ∈ (trivializationAt G J.Fiber b₀).baseSet := by
    rwa [baseSet_trivializationAt]
  -- Both trivializations at `b₀` are read through the inverse of the complex one.
  rw [← (trivializationAt G J.Fiber b₀).symm_apply_apply_mk hb' (σ b),
    J.trivializationAt_symm_apply G hb,
    (trivializationAt F V b₀).apply_mk_symm (J.unitSet_subset b₀ hb)]
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]

section Smooth

variable {n : ℕ∞ω} [ContMDiffVectorBundle n F V IB]
  (J : ContinuousComplexStructure F V)
  (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)))

include hJ in
omit [FiniteDimensional ℝ F] in
private theorem contMDiffOn_complexLinearPart (b₀ : B) :
    ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀)
      (trivializationAt F V b₀).baseSet := by
  let e := trivializationAt F V b₀
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have had : MemTrivializationAtlas eh := inferInstance
  have hb : eh.baseSet = e.baseSet := by
    simp [eh, Trivialization.baseSet_continuousLinearMap]
  have hc := eh.contMDiffOn_section_baseSet_iff.mp (hJ.contMDiffOn (s := eh.baseSet))
  rw [hb] at hc
  have hcoord : ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (J.coord b₀) e.baseSet := by
    apply hc.congr
    intro b hb
    ext w
    rw [← e.continuousLinearMapAt_symmL (R := ℝ) hb w, J.coord_apply hb,
      e.continuousLinearMapAt_symmL (R := ℝ) hb w]
    rfl
  have hAffine : ContDiff ℝ n (fun A : F →L[ℝ] F ↦
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ F - A.comp (J.coord b₀ b₀))) :=
    (contDiff_const.sub (contDiff_id.clm_comp contDiff_const)).const_smul _
  have hA : ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n
      (fun b ↦ (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ F - (J.coord b₀ b).comp
        (J.coord b₀ b₀))) e.baseSet :=
    fun b hb ↦ hAffine.contDiffAt.comp_contMDiffWithinAt (hcoord b hb)
  refine hA.congr ?_
  intro b _
  ext w
  simp [complexLinearPart_apply]

include hJ in
omit [FiniteDimensional ℝ F] in
private theorem contMDiffAt_complexLinearPart_self (b₀ : B) :
    ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀) b₀ :=
  (J.contMDiffOn_complexLinearPart hJ b₀ b₀ (mem_baseSet_trivializationAt F V b₀)).contMDiffAt
    ((trivializationAt F V b₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V b₀))

include hJ in
/-- If the fibrewise complex structure `J` is `C^n` as a section of the endomorphism bundle, then
the induced bundle `J.Fiber`, viewed as a real vector bundle, is a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_fiber :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    ContMDiffVectorBundle n G J.Fiber IB := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  let := FiniteDimensional.completeSpace ℝ F
  constructor
  intro e e' he he'
  obtain ⟨b₀, rfl⟩ := J.exists_eq_trivializationAt G e
  obtain ⟨b₁, rfl⟩ := J.exists_eq_trivializationAt G e'
  have hsub := inter_subset_inter (J.unitSet_subset b₀) (J.unitSet_subset b₁)
  have hA (b : B) := (J.contMDiffOn_complexLinearPart hJ b).mono (J.unitSet_subset b)
  have hInv : ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n
      (fun b ↦ Ring.inverse (J.complexLinearPart b₁ b)) (J.unitSet b₁) := by
    intro b hb
    obtain ⟨u, hu⟩ := (J.mem_unitSet_iff.1 hb).2
    have hi := contDiffAt_ringInverse (n := n) ℝ u
    rw [hu] at hi
    exact hi.comp_contMDiffWithinAt (hA b₁ b hb)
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
  have hb' : b ∈ (trivializationAt G J.Fiber b₀).baseSet ∩
      (trivializationAt G J.Fiber b₁).baseSet := by
    simpa only [J.baseSet_trivializationAt] using hb
  ext z
  rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ hb',
    ← Trivialization.coordChangeL_apply (R := ℂ) _ _ hb',
    J.coordChangeL_trivializationAt_apply G hb]
  rfl

include hJ in
/-- If the fibrewise complex structure `J` is `C^n`, then the identity of the fibres, from the
total space of `V` to that of `J.Fiber`, is `C^n`. -/
theorem contMDiff_totalSpace_fiberEquiv_symm :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, G)) n
      (fun p : TotalSpace F V ↦
        TotalSpace.mk' G (E := J.Fiber) p.proj ((J.fiberEquiv p.proj).symm p.snd)) := by
  have := FiniteDimensional.completeSpace ℝ F
  intro p₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  have hproj : ContMDiffAt (IB.prod 𝓘(ℝ, F)) IB n
      (fun q : TotalSpace F V ↦ q.proj) p₀ := (Bundle.contMDiff_proj V).contMDiffAt
  refine ⟨hproj, ?_⟩
  have hU : J.unitSet p₀.proj ∈ 𝓝 p₀.proj := (J.isOpen_unitSet p₀.proj).mem_nhds
    (J.mem_unitSet_self p₀.proj)
  have hInv : ContDiffAt ℝ n Ring.inverse (J.complexLinearPart p₀.proj p₀.proj) := by
    rw [J.complexLinearPart_self]
    exact contDiffAt_ringInverse ℝ (1 : (F →L[ℝ] F)ˣ)
  have hA := (hInv.comp_contMDiffAt (J.contMDiffAt_complexLinearPart_self hJ p₀.proj)).comp p₀ hproj
  have he := (((trivializationAt F V p₀.proj).contMDiffAt
    FiberBundle.mem_trivializationAt_proj_source).snd : ContMDiffAt (IB.prod 𝓘(ℝ, F))
      𝓘(ℝ, F) n (fun q ↦ (trivializationAt F V p₀.proj q).2) p₀)
  refine ((J.modelEquiv G p₀.proj).symm.contDiff.comp_contMDiffAt
    (hA.clm_apply he)).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.preimage_mem_nhds hU] with q hq
  have hq' : q.proj ∈ (trivializationAt F V p₀.proj).baseSet := J.unitSet_subset _ hq
  let e := trivializationAt G J.Fiber p₀.proj
  let p := TotalSpace.mk' G q.proj ((J.fiberEquiv q.proj).symm q.snd)
  have hq'' : q.proj ∈ e.baseSet := by rwa [J.baseSet_trivializationAt]
  have h := J.trivializationAt_symm_apply G hq (e p).2
  rw [e.symm_apply_apply_mk hq'', ContinuousLinearEquiv.apply_symm_apply] at h
  have hc := congrArg (fun v : V q.proj ↦ (trivializationAt F V p₀.proj
    (TotalSpace.mk' F q.proj v)).2) h
  simp only [Trivialization.apply_mk_symm _ hq'] at hc
  have hA' := congrArg (⇑(Ring.inverse (J.complexLinearPart p₀.proj q.proj) : F →L[ℝ] F)) hc
  rw [J.inverse_complexLinearPart_complexLinearPart_apply hq] at hA'
  have he' := congrArg (J.modelEquiv G p₀.proj).symm hA'
  exact ((J.modelEquiv G p₀.proj).symm_apply_apply (e p).2).symm.trans he'.symm

include hJ in
/-- If the fibrewise complex structure `J` is `C^n`, then the identity of the fibres, from the
total space of `J.Fiber` to that of `V`, is `C^n`. -/
theorem contMDiff_totalSpace_fiberEquiv :
    ContMDiff (IB.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : TotalSpace G J.Fiber ↦ TotalSpace.mk' F p.proj (J.fiberEquiv p.proj p.snd)) := by
  intro p₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  have hproj : ContMDiffAt (IB.prod 𝓘(ℝ, G)) IB n
      (fun q : TotalSpace G J.Fiber ↦ q.proj) p₀ := (Bundle.contMDiff_proj J.Fiber).contMDiffAt
  refine ⟨hproj, ?_⟩
  -- In its own chart, the fibre coordinate of the total space of `J.Fiber` is `C^n`.
  have hcoord : ContMDiffAt (IB.prod 𝓘(ℝ, G)) 𝓘(ℝ, G) n
      (fun q ↦ (trivializationAt G J.Fiber p₀.proj q).2) p₀ :=
    (Bundle.contMDiffAt_totalSpace_iff.1 (contMDiffAt_id (x := p₀))).2
  have hA := (J.contMDiffAt_complexLinearPart_self hJ p₀.proj).comp p₀ hproj
  refine (hA.clm_apply ((J.modelEquiv G p₀.proj : G →L[ℝ] F).contDiff.comp_contMDiffAt hcoord)
    ).congr_of_eventuallyEq ?_
  have := FiniteDimensional.completeSpace ℝ F
  filter_upwards [hproj.continuousAt.preimage_mem_nhds
    ((J.isOpen_unitSet p₀.proj).mem_nhds (J.mem_unitSet_self p₀.proj))] with q hq
  have hq' : q.proj ∈ (trivializationAt G J.Fiber p₀.proj).baseSet := by
    rwa [baseSet_trivializationAt]
  rw [← (trivializationAt G J.Fiber p₀.proj).symm_apply_apply_mk hq' q.snd,
    J.trivializationAt_symm_apply G hq,
    (trivializationAt F V p₀.proj).apply_mk_symm (J.unitSet_subset p₀.proj hq)]
  rfl

include hJ in
/-- If the fibrewise complex structure `J` is `C^n`, then a `C^n` section of `J.Fiber` is a `C^n`
section of `V`. -/
theorem contMDiff_section_fiberEquiv {σ : ∀ b, J.Fiber b}
    (hσ : ContMDiff IB (IB.prod 𝓘(ℝ, G)) n
      (fun b ↦ TotalSpace.mk' G b (σ b))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F)) n
      (fun b ↦ TotalSpace.mk' F b (J.fiberEquiv b (σ b))) :=
  (J.contMDiff_totalSpace_fiberEquiv G hJ).comp hσ

include hJ in
/-- If the fibrewise complex structure `J` is `C^n`, then a `C^n` section of `V` is a `C^n`
section of `J.Fiber`. -/
theorem contMDiff_section_fiberEquiv_symm {σ : ∀ b, V b}
    (hσ : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n
      (fun b ↦ TotalSpace.mk' F b (σ b))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, G)) n
      (fun b ↦ TotalSpace.mk' G b ((J.fiberEquiv b).symm (σ b))) :=
  (J.contMDiff_totalSpace_fiberEquiv_symm G hJ).comp hσ

end Smooth

end TauCeti.Bundle.ContinuousComplexStructure
