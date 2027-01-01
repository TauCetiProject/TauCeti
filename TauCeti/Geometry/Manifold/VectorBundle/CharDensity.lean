/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.CharDensity
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.MonoidWithZeroHom
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Trivialization.CoordChange

/-!
# Smooth line bundles of twisted densities

Let `χ : ℝ →*₀ ℝ` be a multiplicative character that is continuous away from zero. The line of
densities twisted by `χ` of a finite-dimensional real `Cⁿ` vector bundle is `Cⁿ`
(`TauCeti.CharDensity.contMDiffVectorBundle`): its transition functions are the values of `χ` on
the determinants of invertible vector transitions, and `χ` is smooth away from zero
(`MonoidWithZeroHom.contDiffAt_of_continuousOn`). The density line (`χ = |·|`) and the half-density
line (`χ = √|·|`) are treated in `TauCeti.Geometry.Manifold.VectorBundle.Density` and
`TauCeti.Geometry.Manifold.VectorBundle.HalfDensity`.

Smoothness of a section is equivalent to smoothness of its scalar value on the inverse local frames
of the underlying vector-bundle charts. For tangent bundles these are the inverse local tangent
frames, and the preferred frames change by the character of the Jacobian determinant
(`TauCeti.CharDensity.coordChangeL_trivializationAt`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open Bundle Set FiberBundle
open scoped Manifold ContDiff Topology

variable {B F EB HB : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [ChartedSpace HB B] {I : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {χ : ℝ →*₀ ℝ}

namespace Bundle.Trivialization

variable [ContMDiffVectorBundle n F V I] (e e' : Trivialization F (π F V))
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']

omit [FiniteDimensional ℝ F] in
/-- The transitions of twisted densities have the regularity of the vector-bundle transitions, since
the character is evaluated only at the determinants of invertible maps. -/
theorem contMDiffOn_charDensityCoordChange (hχ : ContinuousOn χ {0}ᶜ) :
    ContMDiffOn I 𝓘(ℝ, ℝ →L[ℝ] ℝ) n (e.charDensityCoordChange e' χ)
      (e.baseSet ∩ e'.baseSet) := by
  have hd : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det)
      (e.baseSet ∩ e'.baseSet) := by
    exact ContinuousLinearMap.contDiff_det.contMDiff.comp_contMDiffOn
      ((contMDiffOn_coordChangeL (IB := I) (n := n) e' e).mono
        (fun x (hx : x ∈ e.baseSet ∩ e'.baseSet) ↦ ⟨hx.2, hx.1⟩))
  have ha : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ χ ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det)
      (e.baseSet ∩ e'.baseSet) := fun x hx ↦
    (MonoidWithZeroHom.contDiffAt_of_continuousOn hχ
      (e'.coordChangeL ℝ e x).toLinearEquiv.isUnit_det'.ne_zero).comp_contMDiffWithinAt
        (f := fun y : B ↦ ((e'.coordChangeL ℝ e y : F →L[ℝ] F) : F →ₗ[ℝ] F).det) (hd x hx)
  refine (ha.smul (contMDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ))).congr ?_
  intro x _
  apply ContinuousLinearMap.ext
  intro c
  exact e.charDensityCoordChange_apply e' x c

end Bundle.Trivialization

namespace TauCeti.CharDensity

variable [Fact (ContinuousOn χ {0}ᶜ)]

/-- The prebundle of twisted densities inherits smooth transition functions. -/
instance isContMDiff_vectorPrebundle [ContMDiffVectorBundle n F V I] :
    (vectorPrebundle χ F V).IsContMDiff I n where
  exists_contMDiffCoordChange := by
    intro d hd d' hd'
    obtain ⟨e, he, rfl⟩ := (mem_pretrivializationAtlas_iff F V χ d).1 hd
    obtain ⟨e', he', rfl⟩ := (mem_pretrivializationAtlas_iff F V χ d').1 hd'
    refine ⟨e.charDensityCoordChange e' χ, ?_, ?_⟩
    · simpa only [Trivialization.charDensityPretrivialization_baseSet] using
        e.contMDiffOn_charDensityCoordChange (I := I) e' Fact.out
    · intro x hx c
      exact e.charDensityCoordChange_eq e'
        (by simpa only [Trivialization.charDensityPretrivialization_baseSet] using hx) c

/-- Top-dimensional twisted densities on a smooth real vector bundle form a smooth real line
bundle. -/
instance contMDiffVectorBundle [ContMDiffVectorBundle n F V I] :
    ContMDiffVectorBundle n ℝ (fun x ↦ CharDensity χ (V x) (Module.finrank ℝ F)) I :=
  (vectorPrebundle χ F V).contMDiffVectorBundle I

/-- Smoothness of a section of twisted densities can be checked by evaluation on the inverse local
frame at each point. The criterion uses the original vector-bundle chart, so it does not ask callers
to unfold the construction of the bundle. -/
theorem contMDiffAt_section_iff {s : ∀ x, CharDensity χ (V x) (Module.finrank ℝ F)} (x₀ : B) :
    ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) x₀ ↔
      ContMDiffAt I 𝓘(ℝ) n
        (fun x ↦ s x (fun i ↦
          (trivializationAt F V x₀).symm x (Module.finBasis ℝ F i))) x₀ := by
  rw [Bundle.contMDiffAt_section_iff x₀, trivializationAt_eq]
  simp only [Trivialization.charDensity_apply]

/-- A section of twisted densities is smooth exactly when its values in the preferred local frames
are smooth at every point. -/
theorem contMDiff_section_iff {s : ∀ x, CharDensity χ (V x) (Module.finrank ℝ F)} :
    ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) ↔
      ∀ x₀, ContMDiffAt I 𝓘(ℝ) n
        (fun x ↦ s x (fun i ↦
          (trivializationAt F V x₀).symm x (Module.finBasis ℝ F i))) x₀ :=
  forall_congr' contMDiffAt_section_iff

/-! ### Twisted densities on the tangent bundle of a manifold -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]

variable (χ) in
/-- The base set of the preferred trivialization at `x` of the twisted densities on `M` is the
source of the chart of `M` at `x`. -/
@[simp]
theorem baseSet_trivializationAt (x : M) :
    (trivializationAt ℝ (fun y : M ↦ CharDensity χ (TangentSpace J y) (Module.finrank ℝ E))
      x).baseSet = (chartAt H x).source := by
  rw [trivializationAt_eq, Trivialization.charDensity_baseSet,
    TangentBundle.trivializationAt_baseSet]

variable (χ) in
/-- **Change of preferred frame of twisted densities.** On the overlap of the charts at `α'` and at
`α`, the change of the preferred frames of the twisted densities on `M` from `α'` to `α` is
multiplication by the character of the determinant of the tangent coordinate change from the chart
at `α` to the chart at `α'`. -/
theorem coordChangeL_trivializationAt {α α' x : M}
    (hx : x ∈ (chartAt H α').source ∩ (chartAt H α).source) :
    ((trivializationAt ℝ (fun y : M ↦ CharDensity χ (TangentSpace J y) (Module.finrank ℝ E))
        α').coordChangeL ℝ (trivializationAt ℝ
          (fun y : M ↦ CharDensity χ (TangentSpace J y) (Module.finrank ℝ E)) α) x : ℝ →L[ℝ] ℝ) =
      χ (tangentCoordChange J α α' x).det • ContinuousLinearMap.id ℝ ℝ := by
  have hxT : x ∈ (trivializationAt E (TangentSpace J : M → Type _) α').baseSet ∩
      (trivializationAt E (TangentSpace J : M → Type _) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  -- The tangent transition is the tangent coordinate change.
  have hcoord : ((trivializationAt E (TangentSpace J : M → Type _) α).coordChangeL ℝ
      (trivializationAt E (TangentSpace J : M → Type _) α') x : E →L[ℝ] E) =
        tangentCoordChange J α α' x :=
    (tangentBundleCore J M).trivializationAt_coordChangeL ⟨hxT.2, hxT.1⟩
  rw [Trivialization.coordChangeL_congr (trivializationAt_eq χ α') (trivializationAt_eq χ α) x,
    Trivialization.charDensity_coordChangeL _ _ hxT]
  ext
  rw [Trivialization.charDensityCoordChange_apply, hcoord, _root_.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearMap.det]

end TauCeti.CharDensity
