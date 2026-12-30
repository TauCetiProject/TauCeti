/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.ModelProd
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass

/-!
# Local indices of pseudoholomorphic maps between manifolds of equal dimension

An almost complex manifold carries its complex orientation
(`TauCeti.SmoothAlmostComplexStructure.orientation`), and hence a homological orientation. A map
between almost complex manifolds of the same dimension whose differential at a point is an
isomorphism intertwining the two structures preserves these orientations, so its local index at the
point is `1`. This applies to the preferred chart at a point `x₀`, for the constant structure on the
model space given by `J` at `x₀`, and to a complex frame `ℂ² ≃ E` of a four-dimensional vector space
with a linear complex structure. With
`TauCeti.SmoothAlmostComplexStructure.restrict_orientation` and
`TauCeti.Manifold.Orientation.comap_subtypeVal_toHomologicalOrientation`, the homological complex
orientation restricts to the homological complex orientation of each open subset.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.localIndex_toHomologicalOrientation_orientation_eq_one`:
  the local index of a pseudoholomorphic map at an immersed point is `1`.
* `TauCeti.SmoothAlmostComplexStructure.localIndex_extChartAt_eq_one`: the preferred chart at `x₀`
  has local index `1` at `x₀`, for the complex orientation of `J` and the orientation of the model
  space given by `J` at `x₀`.
* `TauCeti.AlmostComplexStructure.localIndex_complexFrame_eq_one`: a complex frame `ℂ² ≃ E` has
  local index `1` at every point, for the product of the complex orientations of the factors of `ℂ²`
  and the complex orientation of `E`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford University
  Press, 2017, Section 4.1.
-/

public section

noncomputable section

open Module Set TopologicalSpace Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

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
`M`, and let `φ` be a continuous map on an open neighbourhood `S` of `x₀` that agrees near `x₀` with
the preferred chart at `x₀`. For the complex orientation of `M` restricted to `S` and the complex
orientation of the model space given by `J` at `x₀`, the local index of `φ` at `x₀` is `1`. -/
theorem localIndex_extChartAt_eq_one (J : SmoothAlmostComplexStructure I M)
    (hE : finrank ℝ E = n + 1) {x₀ : M} {S : Opens M} (hx₀ : x₀ ∈ S) {φ : C(S, E)}
    (hφ : φ =ᶠ[𝓝 (⟨x₀, hx₀⟩ : S)] extChartAt I x₀ ∘ Subtype.val) :
    (((J.orientation hE).toHomologicalOrientation hE).comap S.isOpenEmbedding').localIndex
      (((AlmostComplexStructure.constSmooth (V := E)
        (J.almostComplexStructureAt x₀)).orientation hE).toHomologicalOrientation hE) φ
          ⟨x₀, hx₀⟩ = 1 := by
  have hext : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x₀) x₀ (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_extChartAt_self x₀
  have hextJ : IsPseudoholomorphicAt J (AlmostComplexStructure.constSmooth (V := E)
      (J.almostComplexStructureAt x₀)) (extChartAt I x₀) x₀ :=
    isPseudoholomorphicAt_of_hasMFDerivAt hext fun w ↦
      ((AlmostComplexStructure.constSmooth_apply (V := E) (J.almostComplexStructureAt x₀)
        (extChartAt I x₀ x₀) w).trans (J.almostComplexStructureAt_apply x₀ w)).symm
  have hJ := (hextJ.comp (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val S)
    ⟨x₀, hx₀⟩)).congr_of_eventuallyEq hφ
  rw [Manifold.Orientation.comap_subtypeVal_toHomologicalOrientation, restrict_orientation]
  refine localIndex_toHomologicalOrientation_orientation_eq_one hE hE φ hJ.mfderiv_apply_commute ?_
  have hinj : Function.Injective
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀ ∘ (Subtype.val : S → M)) ⟨x₀, hx₀⟩) := by
    rw [Manifold.injective_mfderiv_comp_subtype_val_iff, hext.mfderiv]
    exact Function.injective_id
  rw [hφ.mfderiv_eq]
  exact (tangentSpaceCast 𝓘(ℝ, E) _ _).injective.comp hinj

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A complex frame has local index one.** Let `K` be a linear complex structure on a real vector
space `E` of dimension four, and let `Φ : ℂ² ≃ E` be a complex frame, that is a real-linear
isomorphism with `K (Φ v) = Φ (i v)`. For the product of the complex orientations of the two factors
of `ℂ²` and the complex orientation of `E` given by `K`, the local index of `Φ` at every point is
`1`. -/
theorem AlmostComplexStructure.localIndex_complexFrame_eq_one (K : AlmostComplexStructure E)
    (hE : finrank ℝ E = 4) (Φ : (ℂ × ℂ) ≃L[ℝ] E) (hΦ : ∀ v, K (Φ v) = Φ (Complex.I • v))
    (v : ℂ × ℂ) :
    ((complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
      (complexHomologicalOrientation ℂ)).localIndex
        ((K.constSmooth.orientation hE).toHomologicalOrientation hE) ⟨Φ, Φ.continuous⟩ v = 1 := by
  have horient : (complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
      (complexHomologicalOrientation ℂ) = (((ofComplexManifold ℂ ℂ).orientation
      Complex.finrank_real_complex).prod ((ofComplexManifold ℂ ℂ).orientation
        Complex.finrank_real_complex)).toHomologicalOrientation (n := 3) (by simp) := by
    rw [Manifold.Orientation.toHomologicalOrientation_prod
      Complex.finrank_real_complex Complex.finrank_real_complex,
      toHomologicalOrientation_orientation_ofComplexManifold]
  have hd : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) Φ v = (Φ : ℂ × ℂ →L[ℝ] E) :=
    (mfderiv_modelProd_eq_fderiv Φ v).trans Φ.fderiv
  have hinj : Function.Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) Φ v) := by
    rw [hd]
    exact Φ.injective
  -- A map `ℂ → E` with complex-linear derivative is pseudoholomorphic for the structure `K`.
  have hK {F : ℂ → E} {ψ : ℂ →L[ℝ] E} {z : ℂ} (hF : HasFDerivAt F ψ z)
      (hψ : ∀ w, ψ (Complex.I • w) = K (ψ w)) :
      IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) K.constSmooth F z := by
    rw [ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_constSmooth_iff,
      isConstStructureJHolomorphicAt_iff]
    exact ⟨ψ, hF, (isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ by simpa using hψ w⟩
  rw [horient]
  refine Manifold.Orientation.localIndex_toHomologicalOrientation_of_isOrientationPreservingAt _ hE
    _ _ _ ((ofComplexManifold ℂ ℂ).isOrientationPreservingAt_prod_orientation
      Complex.finrank_real_complex (ofComplexManifold ℂ ℂ) Complex.finrank_real_complex hE
      (x := v.1) (y := v.2)
      (hK ((Φ.hasFDerivAt (x := (v.1, v.2))).comp v.1 (hasFDerivAt_prodMk_left v.1 v.2)) fun w ↦
        by simpa using (hΦ (w, 0)).symm).mfderiv_apply_commute
      (fun ν ↦ ⟨0, ?_⟩) hinj)
  -- The derivative along the second factor is exactly complex linear.
  rw [map_zero, eq_comm, sub_eq_zero]
  exact ((hK ((Φ.hasFDerivAt (x := (v.1, v.2))).comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)) fun w ↦
    by simpa using (hΦ (0, w)).symm).mfderiv_apply_commute ν).symm

end TauCeti
