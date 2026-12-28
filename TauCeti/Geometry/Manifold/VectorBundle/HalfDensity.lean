/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.HalfDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Density
import TauCeti.Topology.VectorBundle.Coordinates
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth half-density line bundles

The half-density line of a finite-dimensional real smooth vector bundle is smooth: its transition
functions are the square roots of the absolute determinants of invertible vector transitions, and
the square root is smooth away from zero. For tangent bundles this gives the real half-density
bundle `TauCeti.HalfDensityBundle` of a manifold, the positive square root of its density bundle
`TauCeti.DensityBundle`, without a choice of orientation or metric.

Smoothness of a half-density section is equivalent to smoothness of its scalar value on the inverse
local frames of the underlying vector-bundle charts. Consequently:

* the product of two `Cⁿ` half-density sections is a `Cⁿ` density section
  (`TauCeti.HalfDensity.contMDiffAt_mul`, `TauCeti.HalfDensity.contMDiff_mul`);
* the square root of a `Cⁿ` density section is `Cⁿ` wherever the density does not vanish
  (`TauCeti.Density.contMDiffAt_sqrt`), so a nowhere vanishing density gives a reference
  half-density;
* on a chart overlap the preferred frames of the half-density line change by the square root of the
  absolute Jacobian (`TauCeti.HalfDensityBundle.coordChangeL_trivializationAt`).

## References

* W. Graham, D. A. Vogan, Jr.,
  [*Geometric quantization for nilpotent coadjoint orbits*](https://math.mit.edu/~dav/quant.pdf),
  Definition 5.5 and equation (5.7).
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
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

namespace Bundle.Trivialization

variable [ContMDiffVectorBundle n F V I]
  (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e]
  [MemTrivializationAtlas e']

omit [FiniteDimensional ℝ F] in
/-- Half-density transitions have the regularity of the vector-bundle transitions, since the square
roots of their absolute determinants are evaluated only at invertible maps. -/
theorem contMDiffOn_halfDensityCoordChange :
    ContMDiffOn I 𝓘(ℝ, ℝ →L[ℝ] ℝ) n (e.halfDensityCoordChange e')
      (e.baseSet ∩ e'.baseSet) := by
  -- The absolute determinant is the density transition applied to `1`.
  have ha : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ |((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det|)
      (e.baseSet ∩ e'.baseSet) := by
    refine ((e.contMDiffOn_densityCoordChange (I := I) (n := n) e').clm_apply
      (contMDiffOn_const (c := (1 : ℝ)))).congr fun x _ ↦ ?_
    rw [e.densityCoordChange_apply e' x 1, mul_one]
  have hs : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ √|((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det|)
      (e.baseSet ∩ e'.baseSet) := by
    intro x hx
    have hne : ((e'.coordChangeL ℝ e x : F →L[ℝ] F) : F →ₗ[ℝ] F).det ≠ 0 :=
      (e'.coordChangeL ℝ e x).toLinearEquiv.isUnit_det'.ne_zero
    exact (Real.contDiffAt_sqrt (abs_ne_zero.2 hne)).comp_contMDiffWithinAt
      (f := fun y : B ↦ |((e'.coordChangeL ℝ e y : F →L[ℝ] F) : F →ₗ[ℝ] F).det|) (ha x hx)
  refine (hs.smul (contMDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ))).congr ?_
  intro x _
  apply ContinuousLinearMap.ext
  intro c
  exact e.halfDensityCoordChange_apply e' x c

end Bundle.Trivialization

namespace TauCeti.HalfDensity

/-- The half-density prebundle inherits smooth transition functions. -/
instance isContMDiff_vectorPrebundle [ContMDiffVectorBundle n F V I] :
    (vectorPrebundle F V).IsContMDiff I n where
  exists_contMDiffCoordChange := by
    intro d hd d' hd'
    obtain ⟨e, he, rfl⟩ := (mem_pretrivializationAtlas_iff F V d).1 hd
    obtain ⟨e', he', rfl⟩ := (mem_pretrivializationAtlas_iff F V d').1 hd'
    refine ⟨e.halfDensityCoordChange e', ?_, ?_⟩
    · simpa only [Trivialization.halfDensityPretrivialization_baseSet] using
        e.contMDiffOn_halfDensityCoordChange (I := I) (n := n) e'
    · intro x hx c
      exact e.halfDensityCoordChange_eq e'
        (by simpa only [Trivialization.halfDensityPretrivialization_baseSet] using hx) c

/-- Top-dimensional half-densities on a smooth real vector bundle form a smooth real line
bundle. -/
instance contMDiffVectorBundle [ContMDiffVectorBundle n F V I] :
    ContMDiffVectorBundle n ℝ (fun x ↦ HalfDensity (V x) (Module.finrank ℝ F)) I :=
  (vectorPrebundle F V).contMDiffVectorBundle I

/-- Smoothness of a half-density section can be checked by evaluation on the inverse local frame of
the vector-bundle chart at each point. -/
theorem contMDiffAt_section_iff {s : ∀ x, HalfDensity (V x) (Module.finrank ℝ F)} (x₀ : B) :
    ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) x₀ ↔
      ContMDiffAt I 𝓘(ℝ) n
        (fun x ↦ s x (fun i ↦
          (trivializationAt F V x₀).symm x (Module.finBasis ℝ F i))) x₀ := by
  rw [Bundle.contMDiffAt_section_iff x₀, trivializationAt_eq]
  simp only [Trivialization.halfDensity_apply]

/-- A half-density section is smooth exactly when its values in the preferred local frames are
smooth at every point. -/
theorem contMDiff_section_iff {s : ∀ x, HalfDensity (V x) (Module.finrank ℝ F)} :
    ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) ↔
      ∀ x₀, ContMDiffAt I 𝓘(ℝ) n
        (fun x ↦ s x (fun i ↦
          (trivializationAt F V x₀).symm x (Module.finBasis ℝ F i))) x₀ :=
  forall_congr' contMDiffAt_section_iff

/-- The product of two half-density sections that are `Cⁿ` at a point is a density section that is
`Cⁿ` there. -/
theorem contMDiffAt_mul {s t : ∀ x, HalfDensity (V x) (Module.finrank ℝ F)} {x₀ : B}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) x₀)
    (ht : ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (t x)) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (mul (s x) (t x))) x₀ := by
  have hs' := (contMDiffAt_section_iff (F := F) (V := V) x₀).1 hs
  have ht' := (contMDiffAt_section_iff (F := F) (V := V) x₀).1 ht
  refine (Density.contMDiffAt_section_iff (F := F) (V := V) x₀).2 ?_
  simp only [mul_apply]
  exact ContMDiffAt.mul hs' ht'

/-- The product of two `Cⁿ` half-density sections is a `Cⁿ` density section. -/
theorem contMDiff_mul {s t : ∀ x, HalfDensity (V x) (Module.finrank ℝ F)}
    (hs : ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)))
    (ht : ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (t x))) :
    ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (mul (s x) (t x))) :=
  fun x ↦ contMDiffAt_mul (hs x) (ht x)

end TauCeti.HalfDensity

namespace TauCeti.Density

/-- The square root of a density section that is `Cⁿ` at a point where it does not vanish is a
half-density section that is `Cⁿ` there. -/
theorem contMDiffAt_sqrt {ρ : ∀ x, Density (V x) (Module.finrank ℝ F)} {x₀ : B}
    (hρ : ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (ρ x)) x₀)
    (h₀ : ρ x₀ ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (ρ x).sqrt) x₀ := by
  have hρ' := (contMDiffAt_section_iff (F := F) (V := V) x₀).1 hρ
  refine (HalfDensity.contMDiffAt_section_iff (F := F) (V := V) x₀).2 ?_
  simp only [sqrt_apply]
  have hx₀ : x₀ ∈ (trivializationAt F V x₀).baseSet := mem_baseSet_trivializationAt F V x₀
  -- The frame at `x₀` is a basis of the fibre, on which `ρ x₀` does not vanish.
  let b := (Module.finBasis ℝ F).map
    ((trivializationAt F V x₀).linearEquivAt ℝ x₀ hx₀).symm
  have hb : ⇑b = fun i ↦ (trivializationAt F V x₀).symm x₀ (Module.finBasis ℝ F i) := by
    funext i
    simp only [b, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]
  have hne : ρ x₀ (fun i ↦ (trivializationAt F V x₀).symm x₀ (Module.finBasis ℝ F i)) ≠ 0 := by
    rw [← hb]
    exact fun h ↦ h₀ ((apply_basis_eq_zero_iff (ρ x₀) b).1 h)
  exact (Real.contDiffAt_sqrt hne).comp_contMDiffAt
    (f := fun x ↦ ρ x (fun i ↦ (trivializationAt F V x₀).symm x (Module.finBasis ℝ F i))) hρ'

end TauCeti.Density

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The real half-density line of a manifold: the fibre at `x` is the space of top-dimensional
half-densities on its tangent space. -/
abbrev HalfDensityBundle (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (x : M) :=
  HalfDensity (TangentSpace I x) (Module.finrank ℝ E)

variable {I} in
/-- The base set of the preferred trivialization of the half-density line of `M` at `x` is the
source of the chart of `M` at `x`. -/
@[simp]
theorem HalfDensityBundle.baseSet_trivializationAt [IsManifold I 1 M] (x : M) :
    (trivializationAt ℝ (HalfDensityBundle I M) x).baseSet = (chartAt H x).source := by
  rw [HalfDensity.trivializationAt_eq, Trivialization.halfDensity_baseSet,
    TangentBundle.trivializationAt_baseSet]

variable {I} in
/-- **Change of preferred frame of the half-density line.** On the overlap of the charts at `α'` and
at `α`, the change of the preferred frames of the half-density line of `M` from `α'` to `α` is
multiplication by the square root of the absolute determinant of the tangent coordinate change from
the chart at `α` to the chart at `α'`. -/
theorem HalfDensityBundle.coordChangeL_trivializationAt [IsManifold I 1 M] {α α' x : M}
    (hx : x ∈ (chartAt H α').source ∩ (chartAt H α).source) :
    ((trivializationAt ℝ (HalfDensityBundle I M) α').coordChangeL ℝ
        (trivializationAt ℝ (HalfDensityBundle I M) α) x : ℝ →L[ℝ] ℝ) =
      √|(tangentCoordChange I α α' x).det| • ContinuousLinearMap.id ℝ ℝ := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I : M → Type _) α').baseSet ∩
      (trivializationAt E (TangentSpace I : M → Type _) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hxD : x ∈ (trivializationAt ℝ (HalfDensityBundle I M) α').baseSet ∩
      (trivializationAt ℝ (HalfDensityBundle I M) α).baseSet := by
    simpa only [HalfDensityBundle.baseSet_trivializationAt] using hx
  ext
  rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ hxD,
    HalfDensity.trivializationAt_eq, HalfDensity.trivializationAt_eq,
    ← Trivialization.coordChangeL_apply (R := ℝ) _ _ (by simpa only
      [Trivialization.halfDensity_baseSet] using hxT)]
  -- The tangent transition is the tangent coordinate change.
  have hcoord : ((trivializationAt E (TangentSpace I : M → Type _) α).coordChangeL ℝ
      (trivializationAt E (TangentSpace I : M → Type _) α') x : E →L[ℝ] E) =
        tangentCoordChange I α α' x :=
    (tangentBundleCore I M).trivializationAt_coordChangeL ⟨hxT.2, hxT.1⟩
  have h := congrArg (· 1) (Trivialization.halfDensity_coordChangeL _ _ hxT)
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  simpa only [Trivialization.halfDensityCoordChange_apply, hcoord, ContinuousLinearEquiv.coe_coe]
    using h

end TauCeti
