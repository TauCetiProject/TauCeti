/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Analysis.Normed.Affine.Isometry.SemidirectProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The isometry group of Euclidean space

A real inner product space `F` is a Riemannian manifold for the flat metric given by the inner
product on each tangent space, and its Riemannian distance is the norm distance. This file
identifies its Riemannian isometries with its affine isometries:

* an affine isometry `F ≃ᵃⁱ[ℝ] G` is smooth, and its differential at every point is its linear
  part, which preserves inner products, so it is a Riemannian isometry;
* conversely, a Riemannian isometry preserves the Riemannian distance, which is the norm
  distance, so it is affine by the Mazur–Ulam theorem
  (`IsometryEquiv.toRealAffineIsometryEquiv`).

For self-maps this is an isomorphism between the Riemannian isometry group `Isom 𝓘(ℝ, F) F` and
the affine isometry group `F ≃ᵃⁱ[ℝ] F` of rigid motions. Translations act transitively, so
Euclidean space is a homogeneous Riemannian manifold, and the isotropy group of the origin is the
orthogonal group `F ≃ₗᵢ[ℝ] F`. With `F = EuclideanSpace ℝ (Fin 3)` this is the Euclidean model
geometry `(𝔼³, Isom(𝔼³))`, one of Thurston's eight three-dimensional geometries.

## Main definitions

* `AffineIsometryEquiv.toRiemannianIsometry`: an affine isometry as a Riemannian isometry.
* `TauCeti.RiemannianIsometry.toAffineIsometryEquiv`: a Riemannian isometry of real inner product
  spaces as an affine isometry.
* `TauCeti.RiemannianIsometry.affineIsometryMulEquiv`: the isomorphism between the Riemannian
  isometry group of a real inner product space and its affine isometry group.
* `TauCeti.RiemannianIsometry.stabilizerZeroMulEquiv`: the isomorphism between the isotropy group
  of the origin and the linear isometry group.
* `TauCeti.RiemannianIsometry.semidirectProductMulEquiv`: the Euclidean group as the
  semidirect product of translations and orthogonal transformations.

## Main results

* `LinearIsometryEquiv.isLocalRiemannianIsometry`: a linear isometric equivalence is a local
  Riemannian isometry for the flat metrics.
* `TauCeti.IsLocalRiemannianIsometry.exists_orientationPreserving`: a local isometry from a
  positive-dimensional Euclidean space can be made orientation-preserving by precomposition.
* `TauCeti.inner_mfderiv_smul_of_isIsometricSMul`: the differentials of a group action by isometries
  on a real inner product space preserve the inner product.
* `TauCeti.RiemannianIsometry.isPretransitive_innerProductSpace`: the isometry group of a real
  inner product space acts transitively on it.
* `TauCeti.RiemannianIsometry.real_eq_id_or_pointReflection_of_involutive`: an involutive
  isometry of the real line is the identity or a point reflection.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, Chapters 2 and 3
  (homogeneous Riemannian manifolds, and Euclidean space with its group of rigid motions).
* W. P. Thurston, *Three-Dimensional Geometry and Topology, Vol. 1*, Princeton (1997), §3.8
  (the eight model geometries).
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

namespace AffineIsometryEquiv

/-- An affine isometry between real inner product spaces is a smooth Riemannian isometry for their
flat metrics: its differential at every point is its linear part, a linear isometry. -/
def toRiemannianIsometry (f : F ≃ᵃⁱ[ℝ] G) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G where
  toEquiv := f.toEquiv
  contMDiff_toFun := f.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  contMDiff_invFun := f.symm.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  inner_mfderiv' x v w := by
    have h : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) f x =
        (f.linearIsometryEquiv.toContinuousLinearEquiv : F →L[ℝ] G) :=
      f.hasFDerivAt.hasMFDerivAt.mfderiv
    exact (congrArg₂ (inner ℝ) (DFunLike.congr_fun h v) (DFunLike.congr_fun h w)).trans
      (f.linearIsometryEquiv.inner_map_map v w)

/-- The Riemannian isometry of an affine isometry has the same underlying function. -/
@[simp]
theorem coe_toRiemannianIsometry (f : F ≃ᵃⁱ[ℝ] G) : ⇑f.toRiemannianIsometry = f := (rfl)

end AffineIsometryEquiv

/-- A linear isometric equivalence between real inner product spaces is a local Riemannian
isometry for their flat metrics. -/
theorem LinearIsometryEquiv.isLocalRiemannianIsometry (L : F ≃ₗᵢ[ℝ] G) :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) L := by
  simpa only [AffineIsometryEquiv.coe_toRiemannianIsometry,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv] using
    L.toAffineIsometryEquiv.toRiemannianIsometry.isLocalRiemannianIsometry

namespace TauCeti

open Manifold.Orientation in
/-- If a positive-dimensional Euclidean space admits a local Riemannian isometry to an oriented
manifold, it admits one preserving any given source orientation. Precompose with a reflection if
the original isometry reverses orientations. -/
theorem IsLocalRiemannianIsometry.exists_orientationPreserving
    {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ F] [Nontrivial F] [Fintype ι] {f : F → M}
    (hf : IsLocalRiemannianIsometry 𝓘(ℝ, F) I f)
    (oF : Manifold.Orientation 𝓘(ℝ, F) F ι) (oM : Manifold.Orientation I M ι) :
    ∃ g : F → M, IsLocalRiemannianIsometry 𝓘(ℝ, F) I g ∧
      ∀ x, oF.IsOrientationPreservingAt oM g x := by
  have hf₁ : ContMDiff 𝓘(ℝ, F) I 1 f := hf.contMDiff.of_le (by simp)
  obtain hp | hr := forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    hf₁ hf.isInvertible_mfderiv oF oM
  · exact ⟨f, hf, hp⟩
  · obtain ⟨R, hR⟩ := exists_det_neg (F := F)
    refine ⟨f ∘ R, hf.comp R.isLocalRiemannianIsometry, fun x ↦ (hr (R x)).comp ?_⟩
    simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      isOrientationReversingAt_of_det_neg oF R.toContinuousLinearEquiv hR x

/-- The differentials of a group action by isometries on a real inner product space preserve the
inner product. -/
@[to_additive /-- The differentials of an additive group action by isometries on a real inner
product space preserve the inner product. -/]
theorem inner_mfderiv_smul_of_isIsometricSMul {Γ : Type*} [Group Γ] [MulAction Γ F]
    [IsIsometricSMul Γ F] (γ : Γ) (x : F) (v w : TangentSpace 𝓘(ℝ, F) x) :
    ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).inner (γ • x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (γ • ·) x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (γ • ·) x w) =
      ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).inner x v w := by
  -- `γ • ·` is an affine isometry, hence a Riemannian isometry of the flat metric.
  let f : F ≃ᵃⁱ[ℝ] F := (IsometryEquiv.constSMul γ : F ≃ᵢ F).toRealAffineIsometryEquiv
  have hf : ⇑f.toRiemannianIsometry = (γ • ·) := funext fun x ↦ by simp [f]
  have h := f.toRiemannianIsometry.inner_mfderiv x v w
  rw [hf, Manifold.inner_tangentSpace_vectorSpace, Manifold.inner_tangentSpace_vectorSpace] at h
  rw [ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
    riemannianMetricVectorSpace_inner]
  exact h

end TauCeti

namespace TauCeti.RiemannianIsometry

/-- A Riemannian isometry between real inner product spaces is an affine isometry: it preserves
the Riemannian distance, which is the norm distance, so it is affine by the Mazur–Ulam theorem. -/
def toAffineIsometryEquiv (Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G) : F ≃ᵃⁱ[ℝ] G :=
  (Φ : F ≃ᵢ G).toRealAffineIsometryEquiv

/-- The affine isometry of a Riemannian isometry has the same underlying function. -/
@[simp]
theorem coe_toAffineIsometryEquiv (Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G) :
    ⇑Φ.toAffineIsometryEquiv = Φ := by
  simp [toAffineIsometryEquiv]

/-- An involutive Riemannian isometry of the Euclidean line is the identity or reflection
about a point. -/
theorem real_eq_id_or_pointReflection_of_involutive (B : Isom 𝓘(ℝ) ℝ)
    (hinv : Involutive B) : (∀ z, B z = z) ∨ ∃ a : ℝ, ∀ z, B z = 2 * a - z := by
  let b := B.toAffineIsometryEquiv
  have h (z : ℝ) : b.linearIsometryEquiv z = B z - B 0 := by
    simpa only [vsub_eq_sub, sub_zero, b, coe_toAffineIsometryEquiv] using b.map_vsub z 0
  rcases b.linearIsometryEquiv.eq_refl_or_eq_neg (by simp) with hlin | hlin
  · have hform (z : ℝ) : B z = z + B 0 := by
      have hz := h z
      rw [hlin, LinearIsometryEquiv.coe_refl, id_eq] at hz
      linarith
    have hzero := hinv 0
    rw [hform (B 0), hform 0] at hzero
    left
    intro z
    linarith [hform z]
  · refine Or.inr ⟨B 0 / 2, fun z ↦ ?_⟩
    have hz := h z
    rw [hlin, LinearIsometryEquiv.coe_neg] at hz
    linarith

/-- Viewing an affine isometry as a Riemannian isometry and back gives the original map. -/
@[simp]
theorem toAffineIsometryEquiv_toRiemannianIsometry (f : F ≃ᵃⁱ[ℝ] G) :
    f.toRiemannianIsometry.toAffineIsometryEquiv = f := by
  ext x
  simp

/-- A Riemannian isometry of real inner product spaces is determined by its affine isometry. -/
@[simp]
theorem toRiemannianIsometry_toAffineIsometryEquiv
    (Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G) :
    Φ.toAffineIsometryEquiv.toRiemannianIsometry = Φ := by
  ext x
  simp

/-- The Riemannian isometry group of a real inner product space is its affine isometry group, the
group of rigid motions. -/
def affineIsometryMulEquiv : Isom 𝓘(ℝ, F) F ≃* (F ≃ᵃⁱ[ℝ] F) where
  toFun := toAffineIsometryEquiv
  invFun := AffineIsometryEquiv.toRiemannianIsometry
  left_inv := toRiemannianIsometry_toAffineIsometryEquiv
  right_inv := toAffineIsometryEquiv_toRiemannianIsometry
  map_mul' Φ Ψ := by
    ext x
    simp

/-- The isomorphism of isometry groups sends a Riemannian isometry to its affine isometry. -/
@[simp]
theorem affineIsometryMulEquiv_apply (Φ : Isom 𝓘(ℝ, F) F) :
    affineIsometryMulEquiv Φ = Φ.toAffineIsometryEquiv := (rfl)

/-- The inverse isomorphism of isometry groups views an affine isometry as a Riemannian one. -/
@[simp]
theorem affineIsometryMulEquiv_symm_apply (f : F ≃ᵃⁱ[ℝ] F) :
    affineIsometryMulEquiv.symm f = f.toRiemannianIsometry := (rfl)

/-- The full Riemannian isometry group of a real inner product space is the semidirect
product of its translations and its orthogonal group. For `F = EuclideanSpace ℝ (Fin n)`
this is the Euclidean group decomposition `E(n) = ℝⁿ ⋊ O(n)`. -/
def semidirectProductMulEquiv : Isom 𝓘(ℝ, F) F ≃*
    Multiplicative F ⋊[LinearIsometryEquiv.multiplicativeAutHom] (F ≃ₗᵢ[ℝ] F) :=
  affineIsometryMulEquiv.trans AffineIsometryEquiv.semidirectProductMulEquiv

/-- The translation coordinate of a Euclidean Riemannian isometry is its image of zero. -/
@[simp]
theorem semidirectProductMulEquiv_left (Φ : Isom 𝓘(ℝ, F) F) :
    (semidirectProductMulEquiv Φ).left = Multiplicative.ofAdd (Φ 0) := by
  simp [semidirectProductMulEquiv]

/-- The orthogonal coordinate is the linear part of the canonical affine isometry. -/
@[simp]
theorem semidirectProductMulEquiv_right (Φ : Isom 𝓘(ℝ, F) F) :
    (semidirectProductMulEquiv Φ).right = Φ.toAffineIsometryEquiv.linearIsometryEquiv := by
  simp [semidirectProductMulEquiv]

/-- The Riemannian isometry corresponding to `(v, L)` acts as `x ↦ v + L x`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_apply
    (p : Multiplicative F ⋊[LinearIsometryEquiv.multiplicativeAutHom] (F ≃ₗᵢ[ℝ] F)) (x : F) :
    semidirectProductMulEquiv.symm p x = p.left.toAdd + p.right x := by
  simp [semidirectProductMulEquiv]

/-- The isotropy group of the origin in the isometry group of a real inner product space is its
linear isometry group, the orthogonal group `O(F)`: an isometry fixing the origin is linear by the
Mazur–Ulam theorem. -/
def stabilizerZeroMulEquiv :
    MulAction.stabilizer (Isom 𝓘(ℝ, F) F) (0 : F) ≃* (F ≃ₗᵢ[ℝ] F) where
  toFun Φ := (Φ.val : F ≃ᵢ F).toRealLinearIsometryEquivOfMapZero
    (by simpa using MulAction.mem_stabilizer_iff.mp Φ.property)
  invFun L := ⟨L.toAffineIsometryEquiv.toRiemannianIsometry, by simp⟩
  left_inv Φ := by
    ext x
    simp
  right_inv L := by
    ext x
    simp
  map_mul' Φ Ψ := by
    ext x
    simp

/-- The linear isometry of an isometry fixing the origin has the same underlying function. -/
@[simp]
theorem coe_stabilizerZeroMulEquiv
    (Φ : MulAction.stabilizer (Isom 𝓘(ℝ, F) F) (0 : F)) :
    ⇑(stabilizerZeroMulEquiv Φ) = Φ.val := by
  simp [stabilizerZeroMulEquiv]

/-- A linear isometry, viewed as an isometry fixing the origin, has the same underlying function.
-/
@[simp]
theorem coe_stabilizerZeroMulEquiv_symm (L : F ≃ₗᵢ[ℝ] F) :
    ⇑(stabilizerZeroMulEquiv.symm L).val = L := by
  simp [stabilizerZeroMulEquiv]

/-- Euclidean space is a homogeneous Riemannian manifold: translations are isometries, so the
isometry group of a real inner product space acts transitively on it. -/
instance isPretransitive_innerProductSpace :
    MulAction.IsPretransitive (Isom 𝓘(ℝ, F) F) F where
  exists_smul_eq x y :=
    ⟨(AffineIsometryEquiv.constVAdd ℝ F (y - x)).toRiemannianIsometry, by simp⟩

end TauCeti.RiemannianIsometry

end
