/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Density
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Smooth density line bundles

The density line of a finite-dimensional real smooth vector bundle is smooth: its
transition functions are absolute determinants of invertible vector transitions.
Smoothness of a density section is equivalent to smoothness of its scalar value on the
inverse local frames of the underlying vector-bundle charts. For tangent bundles this gives
the real density bundle of a manifold, without a choice of orientation or metric, and the
criterion uses the inverse local tangent frames.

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
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle n F V I]

namespace Bundle.Trivialization

variable (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e]
  [MemTrivializationAtlas e']

omit [FiniteDimensional ℝ F] in
/-- Density transitions have the regularity of the vector-bundle transitions, since their
absolute determinants are evaluated only at invertible maps. -/
theorem contMDiffOn_densityCoordChange :
    ContMDiffOn I 𝓘(ℝ, ℝ →L[ℝ] ℝ) n (e.densityCoordChange e')
      (e.baseSet ∩ e'.baseSet) := by
  have hd : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det)
      (e.baseSet ∩ e'.baseSet) := by
    exact ContinuousLinearMap.contDiff_det.contMDiff.comp_contMDiffOn
      ((contMDiffOn_coordChangeL (IB := I) (n := n) e' e).mono
        (fun x (hx : x ∈ e.baseSet ∩ e'.baseSet) ↦ ⟨hx.2, hx.1⟩))
  have ha : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ |((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det|)
      (e.baseSet ∩ e'.baseSet) := by
    intro x hx
    have hne : ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det ≠ 0 := by
      exact (e'.coordChangeL ℝ e x).toLinearEquiv.isUnit_det'.ne_zero
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      (contDiffAt_norm ℝ hne).comp_contMDiffWithinAt
        (f := fun y : B ↦ ((e'.coordChangeL ℝ e y : F →L[ℝ] F) : F →ₗ[ℝ] F).det)
        (hd x hx)
  refine (ha.smul (contMDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ))).congr ?_
  intro x _
  apply ContinuousLinearMap.ext
  intro c
  exact e.densityCoordChange_apply e' x c

end Bundle.Trivialization

namespace TauCeti.Density

/-- The density prebundle inherits smooth transition functions. -/
instance isContMDiff_vectorPrebundle : (vectorPrebundle F V).IsContMDiff I n where
  exists_contMDiffCoordChange := by
    intro d hd d' hd'
    obtain ⟨e, he, rfl⟩ := (mem_pretrivializationAtlas_iff F V d).1 hd
    obtain ⟨e', he', rfl⟩ := (mem_pretrivializationAtlas_iff F V d').1 hd'
    refine ⟨e.densityCoordChange e', ?_, ?_⟩
    · simpa only [Trivialization.densityPretrivialization_baseSet] using
        e.contMDiffOn_densityCoordChange (I := I) (n := n) e'
    · intro x hx c
      exact e.densityCoordChange_eq e'
        (by simpa only [Trivialization.densityPretrivialization_baseSet] using hx) c

/-- Top-dimensional densities on a smooth real vector bundle form a smooth real line bundle. -/
instance contMDiffVectorBundle :
    ContMDiffVectorBundle n ℝ (fun x ↦ Density (V x) (Module.finrank ℝ F)) I :=
  (vectorPrebundle F V).contMDiffVectorBundle I

omit [ContMDiffVectorBundle n F V I] in
/-- Smoothness of a density section can be checked by evaluation on the inverse local frame
at each point. The criterion uses the original vector-bundle chart, so it does not ask callers
to unfold the construction of the density bundle. -/
theorem contMDiffAt_section_iff {s : ∀ x, Density (V x) (Module.finrank ℝ F)} (x₀ : B) :
    ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) x₀ ↔
      ContMDiffAt I 𝓘(ℝ) n
        (fun x ↦ s x (fun i ↦
          (trivializationAt F V x₀).symm x (Module.finBasis ℝ F i))) x₀ := by
  rw [Bundle.contMDiffAt_section_iff x₀, trivializationAt_eq]
  simp only [Trivialization.density_apply]

omit [ContMDiffVectorBundle n F V I] in
/-- A density section is smooth exactly when its values in the preferred local frames are
smooth at every point. -/
theorem contMDiff_section_iff {s : ∀ x, Density (V x) (Module.finrank ℝ F)} :
    ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) ↔
      ∀ x₀, ContMDiffAt I 𝓘(ℝ) n
        (fun x ↦ s x (fun i ↦
          (trivializationAt F V x₀).symm x (Module.finBasis ℝ F i))) x₀ :=
  forall_congr' contMDiffAt_section_iff

end TauCeti.Density

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The real density line of a manifold: the fibre at `x` is the space of top-dimensional
signed densities on its actual tangent space. -/
abbrev DensityBundle (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (x : M) :=
  Density (TangentSpace I x) (Module.finrank ℝ E)

variable {I} in
/-- The base set of the preferred trivialization of the density line of `M` at `x` is the source
of the chart of `M` at `x`. -/
@[simp]
theorem DensityBundle.baseSet_trivializationAt [IsManifold I 1 M] (x : M) :
    (trivializationAt ℝ (DensityBundle I M) x).baseSet = (chartAt H x).source := by
  rw [Density.trivializationAt_eq, Trivialization.density_baseSet,
    TangentBundle.trivializationAt_baseSet]

variable {I} in
/-- **Change of preferred frame of the density line.** On the overlap of the charts at `α'` and at
`α`, the change of the preferred frames of the density line of `M` from `α'` to `α` is
multiplication by the absolute determinant of the tangent coordinate change from the chart at `α`
to the chart at `α'`. -/
theorem DensityBundle.coordChangeL_trivializationAt [IsManifold I 1 M] {α α' x : M}
    (hx : x ∈ (chartAt H α').source ∩ (chartAt H α).source) :
    ((trivializationAt ℝ (DensityBundle I M) α').coordChangeL ℝ
        (trivializationAt ℝ (DensityBundle I M) α) x : ℝ →L[ℝ] ℝ) =
      |(tangentCoordChange I α α' x).det| • ContinuousLinearMap.id ℝ ℝ := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I : M → Type _) α').baseSet ∩
      (trivializationAt E (TangentSpace I : M → Type _) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hxD : x ∈ (trivializationAt ℝ (DensityBundle I M) α').baseSet ∩
      (trivializationAt ℝ (DensityBundle I M) α).baseSet := by
    simpa only [DensityBundle.baseSet_trivializationAt] using hx
  ext
  rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ hxD,
    Density.trivializationAt_eq, Density.trivializationAt_eq,
    ← Trivialization.coordChangeL_apply (R := ℝ) _ _ (by simpa only
      [Trivialization.density_baseSet] using hxT)]
  -- The tangent transition is the tangent coordinate change.
  have hcoord : ((trivializationAt E (TangentSpace I : M → Type _) α).coordChangeL ℝ
      (trivializationAt E (TangentSpace I : M → Type _) α') x : E →L[ℝ] E) =
        tangentCoordChange I α α' x :=
    (tangentBundleCore I M).trivializationAt_coordChangeL ⟨hxT.2, hxT.1⟩
  have h := congrArg (· 1) (Trivialization.density_coordChangeL _ _ hxT)
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  simpa only [Trivialization.densityCoordChange_apply, hcoord, ContinuousLinearEquiv.coe_coe]
    using h

variable {I} in
/-- Multiplying the coordinate in frame `a` by the absolute tangent determinant from
`b` to `a` gives the coordinate in frame `b` of the same density. -/
theorem DensityBundle.symm_trivializationAt_abs_det_mul [IsManifold I 1 M] {a b x : M}
    (hx : x ∈ (chartAt H a).source ∩ (chartAt H b).source) (t : ℝ) :
    (trivializationAt ℝ (DensityBundle I M) b).symm x
      (|(tangentCoordChange I b a x).det| * t) =
        (trivializationAt ℝ (DensityBundle I M) a).symm x t := by
  have hm : x ∈ (trivializationAt ℝ (DensityBundle I M) a).baseSet ∩
      (trivializationAt ℝ (DensityBundle I M) b).baseSet := by
    simpa only [DensityBundle.baseSet_trivializationAt] using hx
  have hc := DFunLike.congr_fun (DensityBundle.coordChangeL_trivializationAt (I := I) hx) t
  rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ hm,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hc
  rw [← hc, Trivialization.symm_apply_apply_mk _ hm.2]

end TauCeti
