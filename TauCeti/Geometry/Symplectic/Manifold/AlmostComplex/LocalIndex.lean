/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Local indices of pseudoholomorphic maps between manifolds of equal dimension

An almost complex manifold carries its complex orientation
(`TauCeti.SmoothAlmostComplexStructure.orientation`), and hence a homological orientation. A map
between almost complex manifolds of the same dimension whose differential at a point is an
isomorphism intertwining the two structures preserves these orientations, so its local index at the
point is `1`. This applies to the preferred chart at a point `x₀`, for the constant structure on the
model space given by `J` at `x₀`. With
`TauCeti.SmoothAlmostComplexStructure.restrict_orientation` and
`TauCeti.Manifold.Orientation.comap_subtypeVal_toHomologicalOrientation`, the homological complex
orientation restricts to the homological complex orientation of each open subset.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.localIndex_toHomologicalOrientation_orientation_eq_one`:
  the local index of a pseudoholomorphic map at an immersed point is `1`.
* `TauCeti.SmoothAlmostComplexStructure.localIndex_extChartAt_eq_one`: the preferred chart at `x₀`
  has local index `1` at `x₀`, for the complex orientation of `J` and the orientation of the model
  space given by `J` at `x₀`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford University
  Press, 2017, Section 4.1.
-/

public section

noncomputable section

open Module Set TopologicalSpace Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E E' M M' : Type} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [T2Space M']
  [ChartedSpace H' M'] [ChartedSpace E' M'] [IsManifold I' ∞ M']
  {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' M'} {n : ℕ}

/-- **The local index of a pseudoholomorphic map at an immersed point is one.** Let `f : M → M'` be
a continuous map between almost complex manifolds of the same dimension whose differential at `x` is
injective and intertwines the almost complex structures. For the complex orientations, the local
index of `f` at `x` is `1`. -/
theorem localIndex_toHomologicalOrientation_orientation_eq_one (hE : finrank ℝ E = n + 1)
    (hE' : finrank ℝ E' = n + 1) (f : C(M, M')) {x : M}
    (hf : ∀ v, mfderiv I I' f x (J x v) = J' (f x) (mfderiv I I' f x v))
    (hinj : Function.Injective (mfderiv I I' f x)) :
    ((J.orientation hE).toHomologicalOrientation hE).localIndex
      ((J'.orientation hE').toHomologicalOrientation hE') f x = 1 :=
  Manifold.Orientation.localIndex_toHomologicalOrientation_of_isOrientationPreservingAt hE hE' _ _
    f (J.isOrientationPreservingAt_orientation hE hE' hf hinj)

/-- **The preferred chart has local index one.** Let `J` be a smooth almost complex structure on
`M`, and let `φ` be a continuous map on an open neighbourhood `S` of `x₀` that agrees with the
preferred chart at `x₀`. For the complex orientation of `M` restricted to `S` and the complex
orientation of the model space given by `J` at `x₀`, the local index of `φ` at `x₀` is `1`. -/
theorem localIndex_extChartAt_eq_one (J : SmoothAlmostComplexStructure I M)
    (hE : finrank ℝ E = n + 1) {x₀ : M} {S : Opens M} (φ : C(S, E))
    (hφ : ∀ x, φ x = extChartAt I x₀ x) (hx₀ : x₀ ∈ S) :
    (((J.orientation hE).toHomologicalOrientation hE).comap S.isOpenEmbedding').localIndex
      (((AlmostComplexStructure.constSmooth (V := E)
        (J.almostComplexStructureAt x₀)).orientation hE).toHomologicalOrientation hE) φ
          ⟨x₀, hx₀⟩ = 1 := by
  have hfun : ⇑φ = extChartAt I x₀ ∘ (Subtype.val : S → M) := funext hφ
  have hext : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x₀) x₀ (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_extChartAt_self x₀
  have hval : HasMFDerivAt I I (Subtype.val : S → M) ⟨x₀, hx₀⟩
      (mfderiv I I (Subtype.val : S → M) ⟨x₀, hx₀⟩) :=
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd := HasMFDerivAt.comp (x := (⟨x₀, hx₀⟩ : S)) (g := extChartAt I x₀)
    (f := (Subtype.val : S → M)) hext hval
  have hextJ : IsPseudoholomorphicAt J (AlmostComplexStructure.constSmooth (V := E)
      (J.almostComplexStructureAt x₀)) (extChartAt I x₀) x₀ :=
    isPseudoholomorphicAt_of_hasMFDerivAt hext fun w ↦
      ((AlmostComplexStructure.constSmooth_apply (V := E) (J.almostComplexStructureAt x₀)
        (extChartAt I x₀ x₀) w).trans (J.almostComplexStructureAt_apply x₀ w)).symm
  have hJ := hextJ.comp (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val S) ⟨x₀, hx₀⟩)
  rw [Manifold.Orientation.comap_subtypeVal_toHomologicalOrientation, restrict_orientation]
  rw [← hfun] at hJ hd
  refine localIndex_toHomologicalOrientation_orientation_eq_one hE hE φ hJ.mfderiv_apply_commute ?_
  rw [hd.mfderiv]
  exact Manifold.mfderiv_subtype_val_injective _

end SmoothAlmostComplexStructure

end TauCeti
