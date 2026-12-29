/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# Local indices of pseudoholomorphic maps between manifolds of equal dimension

An almost complex manifold carries its complex orientation
(`TauCeti.SmoothAlmostComplexStructure.orientation`), and hence a homological orientation. A map
between almost complex manifolds of the same dimension whose differential at a point is an
isomorphism intertwining the two structures preserves these orientations, so its local index at the
point is `1`. This file records this statement, the resulting compatibility of the homological
complex orientation with restriction to open subsets, and the criterion for a map out of a product
of two almost complex manifolds to preserve the complex orientations.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_orientation`: a map out of
  `M₁ × M₂` with injective differential which is complex linear along both factors carries the
  product of the complex orientations to the complex orientation of the target.
* `TauCeti.SmoothAlmostComplexStructure.localIndex_toHomologicalOrientation_orientation_eq_one`:
  the local index of a pseudoholomorphic map at an immersed point is `1`.
* `TauCeti.SmoothAlmostComplexStructure.comap_subtypeVal_toHomologicalOrientation_orientation`:
  the homological complex orientation restricts to open subsets.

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

section Product

variable {E₁ H₁ M₁ E₂ H₂ M₂ E H M : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
  {J : SmoothAlmostComplexStructure I M} {m n : ℕ}

/-- **Maps out of a product complex linear along both factors preserve the complex orientations.**
If `τ : M₁ × M₂ → M` has injective differential at `(x, y)`, with `dim M₁ + dim M₂ = dim M`, and
its partial derivatives along the two factors intertwine the almost complex structures, then `τ`
carries the product of the complex orientations of `M₁` and `M₂` to that of `M` at `(x, y)`. -/
theorem isOrientationPreservingAt_prod_orientation (hm : finrank ℝ E₁ = m) (hn : finrank ℝ E₂ = n)
    (hmn : finrank ℝ E = m + n) {τ : M₁ × M₂ → M} {x : M₁} {y : M₂}
    (h₁ : ∀ w, mfderiv I₁ I (fun x ↦ τ (x, y)) x (J₁ x w) =
      J (τ (x, y)) (mfderiv I₁ I (fun x ↦ τ (x, y)) x w))
    (h₂ : ∀ w, mfderiv I₂ I (fun y ↦ τ (x, y)) y (J₂ y w) =
      J (τ (x, y)) (mfderiv I₂ I (fun y ↦ τ (x, y)) y w))
    (hinj : Function.Injective (mfderiv (I₁.prod I₂) I τ (x, y))) :
    Manifold.Orientation.IsOrientationPreservingAt ((J₁.orientation hm).prod (J₂.orientation hn))
      (J.orientation hmn) τ (x, y) := by
  have hdim : finrank ℝ (E₁ × E₂) = finrank ℝ E := by rw [finrank_prod, hm, hn, hmn]
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_injective _ _ hinj hdim,
    Manifold.Orientation.orientationAt_prod, orientationAt_orientation, orientationAt_orientation,
    orientationAt_orientation]
  refine AlmostComplexStructure.map_prod_orientation_of_sub_mem_range
    (LinearEquiv.ofInjectiveOfFinrankEq (mfderiv (I₁.prod I₂) I τ (x, y)).toLinearMap hinj
      hdim : (TangentSpace I₁ x × TangentSpace I₂ y) ≃ₗ[ℝ] TangentSpace I (τ (x, y)))
    (i := (mfderiv I₁ I (fun x ↦ τ (x, y)) x).toLinearMap)
    (l := (mfderiv I₂ I (fun y ↦ τ (x, y)) y).toLinearMap)
    (fun (p : E₁ × E₂) ↦
      mfderiv_prod_eq_add_apply (v := p) (mdifferentiableAt_of_mfderiv_injective hinj))
    ((isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ ?_) (fun w ↦ ⟨0, ?_⟩) hm hn hmn
  · simpa only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe] using h₁ w
  · simp only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe, map_zero]
    exact (sub_eq_zero.2 (h₂ w).symm).symm

end Product

section LocalIndex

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
      ((J'.orientation hE').toHomologicalOrientation hE') f x = 1 := by
  rw [Manifold.Orientation.localIndex_toHomologicalOrientation hE hE',
    Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (J.isOrientationPreservingAt_orientation hE hE' hf hinj)]
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (f x) :=
    LinearEquiv.ofInjectiveOfFinrankEq (mfderiv I I' f x).toLinearMap hinj (hE.trans hE'.symm)
  exact ⟨e.toContinuousLinearEquiv, by ext v; rfl⟩

/-- The homological complex orientation of an almost complex manifold restricts to that of each
open subset. -/
theorem comap_subtypeVal_toHomologicalOrientation_orientation (hE : finrank ℝ E = n + 1)
    (U : Opens M) :
    ((J.orientation hE).toHomologicalOrientation hE).comap U.isOpenEmbedding' =
      ((J.restrictOpen U).orientation hE).toHomologicalOrientation hE := by
  refine (HomologicalOrientation.comap_eq_iff_localIndex_eq_one _ _ hE
    (j := ⟨Subtype.val, continuous_subtypeVal⟩) U.isOpenEmbedding').2 fun x ↦ ?_
  refine localIndex_toHomologicalOrientation_orientation_eq_one hE hE _
    (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val U) x).mfderiv_apply_commute
    (Manifold.mfderiv_subtype_val_injective x)

end LocalIndex

end SmoothAlmostComplexStructure

end TauCeti
