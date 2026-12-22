/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# The linearized Cauchy–Riemann operator and target maps

Let `f : S → N` be a smooth curve from a Riemann surface, pseudoholomorphic at `x`, and
`g : N → N'` a smooth map which is pseudoholomorphic near `f x`. Then `g` transports the
linearization `D_f` of the Cauchy–Riemann equation at `f` to the linearization at `g ∘ f`:

`D_(g ∘ f) (dg ξ) = dg (D_f ξ)` at `x`

for every section `ξ` of `f^*TN` differentiable at `x`
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_comp`). In the preferred charts this is
`cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero`,
whose second derivative term vanishes because `f` solves the equation at `x`. For a diffeomorphism
`g` intertwining the almost complex structures this is the naturality of the linearized operator
in the target.
-/

public section

noncomputable section

open Bundle Filter Set ContinuousLinearMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure TauCeti.Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  {J : SmoothAlmostComplexStructure I N} {J' : SmoothAlmostComplexStructure I' N'}
  {g : C^∞⟮I, N; I', N'⟯} {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} {x : S}

omit [IsManifold 𝓘(ℂ) ∞ S] [I'.Boundaryless] in
/-- Near `x`, the reading of `dg ξ` in the chart at `g (f x)` is the derivative of the coordinate
expression of `g` applied to the reading of `ξ` in the chart at `f x`. -/
private theorem sectionCoord_mfderiv_comp_eventuallyEq (ξ : ∀ y : S, TangentSpace I (f y)) :
    sectionCoord ℝ (F := E') (g.comp f) (fun y ↦ mfderiv I I' g (f y) (ξ y)) (g (f x)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (writtenInExtChartAt I I' (f x) g) (extChartAt I (f x) (f y))
        (sectionCoord ℝ (F := E) f ξ (f x) y) := by
  obtain ⟨hU, -, hw, -⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt g.contMDiff (f x)
  have hfc : ContinuousAt f x := f.contMDiff.continuous.continuousAt
  have hgc : ContinuousAt (g ∘ f) x := (g.contMDiff.continuous.comp f.contMDiff.continuous
    ).continuousAt
  filter_upwards [hfc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (f x)),
    hgc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (g (f x)))] with y hy hgy
  have hy₁ : f y ∈ (trivializationAt E (TangentSpace I) (f x)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  have hgy₀ : g (f y) ∈ (extChartAt I' (g (f x))).source := hgy
  have hgy₁ : g (f y) ∈ (trivializationAt E' (TangentSpace I') (g (f x))).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I']
  have hd : DifferentiableAt ℝ (writtenInExtChartAt I I' (f x) g) (extChartAt I (f x) (f y)) :=
    (hw.contDiffAt (hU.mem_nhds ⟨(extChartAt I (f x)).map_source hy, by
      simpa only [mem_preimage, (extChartAt I (f x)).left_inv hy] using hgy₀⟩)).differentiableAt
        (by simp)
  have h := (g.contMDiff.mdifferentiableAt (by simp) (x := f y)
    ).fderiv_writtenInExtChartAt_trivializationAt_snd (x₀ := f x) hy
      (by rwa [← extChartAt_source I']) hd (ξ y)
  refine (sectionCoord_apply (𝕜 := ℝ) (F := E') (g.comp f) _ (g (f x)) y).trans ?_
  rw [sectionCoord_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hy₁, h]
  exact Trivialization.continuousLinearMapAt_apply_of_mem _ _ hgy₁ _

/-- The coordinate linearization depends only on the germs of the map and of the variation. -/
private theorem normalizedCauchyRiemannLinearization_congr_of_eventuallyEq (j : ℂ →L[ℝ] ℂ)
    (K : E → E →L[ℝ] E) {w w' η η' : ℂ → E} {a : ℂ} (hw : w =ᶠ[𝓝 a] w') (hη : η =ᶠ[𝓝 a] η')
    (v : ℂ) : normalizedCauchyRiemannLinearization j K w η a v =
      normalizedCauchyRiemannLinearization j K w' η' a v := by
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    hw.self_of_nhds, hw.fderiv_eq, hη.self_of_nhds, hη.fderiv_eq]

/-- **Naturality of the linearized Cauchy–Riemann operator in the target.** Let `f` be a smooth
curve on a Riemann surface, pseudoholomorphic at `x`, and `g` a smooth map between almost complex
manifolds, pseudoholomorphic near `f x`. Then `D_(g ∘ f) (dg ξ) = dg (D_f ξ)` at `x` for every
section `ξ` of `f^*TN` differentiable at `x`. -/
theorem normalizedManifoldCauchyRiemannLinearization_comp
    (hg : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J J' g y)
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f x)
    {ξ : ∀ y : S, ((f : S → N) *ᵖ (TangentSpace I)) y}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I)) y (ξ y)) x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    normalizedManifoldCauchyRiemannLinearization (g.comp f) J'
        (fun y ↦ mfderiv I I' g (f y) (ξ y)) x v =
      mfderiv I I' g (f x) (normalizedManifoldCauchyRiemannLinearization f J ξ x v) := by
  let a := extChartAt 𝓘(ℝ, ℂ) x x
  let w := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f
  let η := sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
  let Φ := writtenInExtChartAt I I' (f x) g
  have hwa : w a = extChartAt I (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hΦa : Φ (w a) = extChartAt I' (g (f x)) (g (f x)) := by
    rw [hwa]
    exact writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source (f x))
  have hw : DifferentiableAt ℝ w a :=
    (f.contMDiff.contMDiffAt.contDiffAt_writtenInExtChartAt).differentiableAt (by simp)
  have hη : DifferentiableAt ℝ η a := by
    refine differentiableAt_sectionCoord_comp_extChartAt_symm_of_mdifferentiableAt_pullback
      (I := I) (F₀ := E) (B := TangentSpace I) f (mem_extChartAt_target x) ?_ ?_ ?_ <;>
      rw [extChartAt_to_inv]
    exacts [hf.mdifferentiableAt, hξ, FiberBundle.mem_baseSet_trivializationAt' (f x)]
  have hhol : cauchyRiemannOperator (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
      (J.inChart (f x)) w a = 0 := by
    have h := hf.cauchyRiemannOperator_writtenInExtChartAt_eq_zero
    rwa [inChart_ofComplexManifold (mem_extChartAt_target x)] at h
  -- The unnormalized linearization is natural in charts, and `dg` intertwines `J` and `J'`.
  have hlin := cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero
    (g.contMDiff.contMDiffAt.of_le (by simp)) hg (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ) hwa hw hη hhol
  let T : E →L[ℝ] E' := mfderiv I I' g (f x)
  have hdg : fderiv ℝ Φ (w a) = T := by
    rw [hwa]
    exact (g.contMDiff.mdifferentiableAt (by simp)).fderiv_writtenInExtChartAt
  have hcomm (e : E) : J'.toEndomorphism (g (f x)) (T e) = T (J.toEndomorphism (f x) e) :=
    (hg.self_of_nhds.mfderiv_apply_commute e).symm
  have key (e : ℂ) : normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
      (J'.inChart (g (f x))) (Φ ∘ w) (fun z ↦ fderiv ℝ Φ (w z) (η z)) a e =
      T (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
        (J.inChart (f x)) w η a e) := by
    rw [normalizedCauchyRiemannLinearization_apply, normalizedCauchyRiemannLinearization_apply,
      hlin, ContinuousLinearMap.comp_apply, hdg, Function.comp_apply, hΦa, hwa,
      inChart_extChartAt_self, inChart_extChartAt_self]
    exact (congrArg (fun e : E' ↦ (2⁻¹ : ℝ) • e) (hcomm _)).trans (map_smul T _ _).symm
  -- Near `a`, the readings of `g ∘ f` and of `dg ξ` are those in `key`.
  have hsym : Tendsto (extChartAt 𝓘(ℝ, ℂ) x).symm (𝓝 a) (𝓝 x) := by
    simpa only [a, extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  exact (normalizedManifoldCauchyRiemannLinearization_apply (g.comp f) J' _ x v).trans
    ((normalizedCauchyRiemannLinearization_congr_of_eventuallyEq (E := E') _ _
      f.contMDiff.continuous.continuousAt.writtenInExtChartAt_comp
      ((sectionCoord_mfderiv_comp_eventuallyEq ξ).comp_tendsto hsym) v).trans
      ((key v).trans (congrArg T
        (normalizedManifoldCauchyRiemannLinearization_apply f J ξ x v).symm)))

end TauCeti
