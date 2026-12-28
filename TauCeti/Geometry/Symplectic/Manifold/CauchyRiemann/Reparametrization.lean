/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality

/-!
# The Cauchy–Riemann linearization of a reparametrized curve

Let `f : S → N` be a smooth map from a Riemann surface to a manifold with an almost complex
structure `J`, and `φ : S' → S` a map of Riemann surfaces, holomorphic at `x`. A section `ξ` of
`f*TN` pulls back to the section `ξ ∘ φ` of `(f ∘ φ)*TN`, and the normalized linearizations `D`
of the Cauchy–Riemann operator (`TauCeti.normalizedManifoldCauchyRiemannLinearization`) satisfy

`D_(f ∘ φ) (ξ ∘ φ) = (D_f ξ) ∘ dφ`

at `x` (`TauCeti.normalizedManifoldCauchyRiemannLinearization_comp_right`). The map `φ` may have a
critical point at `x`, so this applies to branched covers of Riemann surfaces, and `f` need not be
pseudoholomorphic. It is the manifold form of
`TauCeti.normalizedCauchyRiemannLinearization_comp_right`, read in the preferred charts at `x`,
`φ x` and `f (φ x)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (linearization of the Cauchy–Riemann operator).
-/

public section

open Bundle ContinuousLinearMap Filter
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S']
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℂ) ∞ S'] in
/-- The coordinate linearization at `x` of `f ∘ φ` in the direction `ξ ∘ φ`, in the preferred
charts, is that of the composites of the coordinate expressions of `f` and `ξ` at `φ x` with the
coordinate expression of `φ` at `x`: the two pairs of functions agree near the chart image of
`x`. -/
private theorem normalizedCauchyRiemannLinearization_writtenInExtChartAt_comp
    (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (φ : C^∞⟮𝓘(ℝ, ℂ), S'; 𝓘(ℝ, ℂ), S⟯)
    (J : SmoothAlmostComplexStructure I N) (x : S')
    (ξ : ∀ y : S, ((f : S → N) *ᵖ (TangentSpace I)) y) :
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (J.inChart (f (φ x)))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x (f.comp φ))
        (Manifold.sectionCoord ℝ (F := E) (V := TangentSpace I) (f.comp φ)
          (fun y ↦ ξ (φ y)) (f (φ x)) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) =
      normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (J.inChart (f (φ x)))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I (φ x) f ∘ writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x φ)
        ((Manifold.sectionCoord ℝ (F := E) (V := TangentSpace I) f ξ (f (φ x)) ∘
          (extChartAt 𝓘(ℝ, ℂ) (φ x)).symm) ∘ writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x φ)
        (extChartAt 𝓘(ℝ, ℂ) x x) := by
  have hφc : ContinuousAt φ x := φ.contMDiff.continuous.continuousAt
  have hew : writtenInExtChartAt 𝓘(ℝ, ℂ) I x (f.comp φ) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
      writtenInExtChartAt 𝓘(ℝ, ℂ) I (φ x) f ∘ writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x φ :=
    hφc.writtenInExtChartAt_comp
  have hsym : Tendsto (fun z ↦ φ ((extChartAt 𝓘(ℝ, ℂ) x).symm z)) (𝓝 (extChartAt 𝓘(ℝ, ℂ) x x))
      (𝓝 (φ x)) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
    rw [extChartAt_to_inv] at h
    exact hφc.tendsto.comp h
  have heη : Manifold.sectionCoord ℝ (F := E) (V := TangentSpace I) (f.comp φ)
      (fun y ↦ ξ (φ y)) (f (φ x)) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
        (Manifold.sectionCoord ℝ (F := E) (V := TangentSpace I) f ξ (f (φ x)) ∘
          (extChartAt 𝓘(ℝ, ℂ) (φ x)).symm) ∘ writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x φ := by
    filter_upwards [hsym.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) (φ x))] with z hz
    simp only [writtenInExtChartAt, Function.comp_apply, (extChartAt 𝓘(ℝ, ℂ) (φ x)).left_inv hz]
    exact congrFun (Manifold.sectionCoord_comp (𝕜 := ℝ) (F := E) (V := TangentSpace I) f ξ φ
      (f (φ x))) ((extChartAt 𝓘(ℝ, ℂ) x).symm z)
  -- The linearization reads the map and the direction through their values and derivatives.
  ext c
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    hew.self_of_nhds, hew.fderiv_eq, heη.self_of_nhds, heη.fderiv_eq]

/-- **The linearization is natural under holomorphic maps of the source.** For a smooth map `f` on
a Riemann surface, a map `φ` of Riemann surfaces holomorphic at `x`, and a section `ξ` of `f*TN`
differentiable at `φ x`, `D_(f ∘ φ) (ξ ∘ φ) v = D_f ξ (dφ v)` for `v` tangent at `x`. The point
`x` may be a critical point of `φ`. -/
theorem normalizedManifoldCauchyRiemannLinearization_comp_right
    (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (φ : C^∞⟮𝓘(ℝ, ℂ), S'; 𝓘(ℝ, ℂ), S⟯)
    (J : SmoothAlmostComplexStructure I N) {x : S'}
    (hφ : IsPseudoholomorphicAt (ofComplexManifold ℂ S') (ofComplexManifold ℂ S) φ x)
    {ξ : ∀ y : S, ((f : S → N) *ᵖ (TangentSpace I)) y}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I)) y (ξ y)) (φ x))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    normalizedManifoldCauchyRiemannLinearization (f.comp φ) J (fun y ↦ ξ (φ y)) x v =
      normalizedManifoldCauchyRiemannLinearization f J ξ (φ x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v) := by
  set a := extChartAt 𝓘(ℝ, ℂ) x x
  set ψ := writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x φ
  set w := writtenInExtChartAt 𝓘(ℝ, ℂ) I (φ x) f
  set η := Manifold.sectionCoord ℝ (F := E) (V := TangentSpace I) f ξ (f (φ x)) ∘
    (extChartAt 𝓘(ℝ, ℂ) (φ x)).symm
  have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x := hφ.mdifferentiableAt
  have hψa : ψ a = extChartAt 𝓘(ℝ, ℂ) (φ x) (φ x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hdψ : fderiv ℝ ψ a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x := hφd.fderiv_writtenInExtChartAt
  -- The data are differentiable at the chart centres.
  have hw : DifferentiableAt ℝ w (ψ a) := hψa ▸
    (f.contMDiff.mdifferentiableAt (by simp)).differentiableAt_writtenInExtChartAt
  have hη : DifferentiableAt ℝ η (ψ a) := by
    rw [hψa]
    refine Manifold.differentiableAt_sectionCoord_comp_extChartAt_symm_of_mdifferentiableAt_pullback
      (I := I) (B := TangentSpace I) f (mem_extChartAt_target (φ x)) ?_ ?_ ?_ <;>
      rw [extChartAt_to_inv]
    · exact f.contMDiff.mdifferentiableAt (by simp)
    · exact hξ
    · exact FiberBundle.mem_baseSet_trivializationAt' _
  have hj : (fderiv ℝ ψ a).comp (lsmul ℝ ℂ Complex.I) =
      (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ).comp (fderiv ℝ ψ a) := by
    ext c
    rw [hdψ]
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x)
      (ofComplexManifold_apply_tangentSpace x c)).symm.trans
        ((hφ.mfderiv_apply_commute c).trans (ofComplexManifold_apply_tangentSpace (φ x) _))
  have key := normalizedCauchyRiemannLinearization_comp_right (lsmul ℝ ℂ Complex.I)
    (lsmul ℝ ℂ Complex.I) (J.inChart (f (φ x))) w η ψ a hw hη
    hφd.differentiableAt_writtenInExtChartAt hj
  have hv : normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (J.inChart (f (φ x)))
      (w ∘ ψ) (η ∘ ψ) a v = normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I)
        (J.inChart (f (φ x))) w η (ψ a) (fderiv ℝ ψ a v) := DFunLike.congr_fun key v
  rw [hψa, hdψ] at hv
  exact (normalizedManifoldCauchyRiemannLinearization_apply (f.comp φ) J _ x v).trans
    ((DFunLike.congr_fun
      (normalizedCauchyRiemannLinearization_writtenInExtChartAt_comp f φ J x ξ) v).trans
      (hv.trans (normalizedManifoldCauchyRiemannLinearization_apply f J ξ (φ x) _).symm))

end TauCeti
