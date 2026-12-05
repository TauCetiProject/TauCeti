/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Algebra.Lie.SkewAdjoint
public import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# The cross product of Euclidean three-space

For the standard orientation of `ℝ³ = EuclideanSpace ℝ (Fin 3)`, given by its standard basis, the
oriented volume form is the triple product `vol(u, v, w) = u ⬝ (v × w)`
(`EuclideanSpace.volumeForm_basisFun_orientation_three`). This expresses volume forms built from an
orientation of `ℝ³`, such as the area form of the unit sphere, through Mathlib's cross product.

The cross product also describes the infinitesimal rotations of `ℝ³`. The endomorphism
`v ↦ u ⨯₃ v` (`TauCeti.euclideanCrossProduct u`) is skew-adjoint,
`⟪u ⨯₃ v, w⟫ = -⟪v, u ⨯₃ w⟫` (`TauCeti.inner_euclideanCrossProduct_left`), and every
skew-adjoint endomorphism of `ℝ³` is of this form for a
unique axis `u`, read off its coordinates.
This is the **hat map**, a linear isomorphism `TauCeti.euclideanSoThreeEquiv` from `ℝ³` onto the
orthogonal Lie algebra `so(3) = skewAdjointLieSubalgebra (innerₗ ℝ³)`. It carries the cross
product to the commutator, `⁅û, v̂⁆ = (u ⨯₃ v)^` (`TauCeti.lie_euclideanSoThreeEquiv`). The matrix
version, onto the skew-symmetric matrices `LieAlgebra.Orthogonal.so (Fin 3) R`, is
`TauCeti.soThreeEquiv`; the version here is its transport along the standard basis of `ℝ³`
(`TauCeti.skewAdjointLieEquivOfBasis`, the standard basis being orthonormal), and acts on the
inner product space `ℝ³`, as the Lie algebra of its orthogonal group does
(`TauCeti.orthogonalLieAlgebraEquiv`).

## Main declarations

* `EuclideanSpace.volumeForm_basisFun_orientation_three`: the volume form is the triple product.
* `TauCeti.euclideanCrossProduct`: the infinitesimal rotation `v ↦ u ⨯₃ v`, linear in `u`.
* `TauCeti.euclideanCrossProductCLM` and `Continuous.euclideanCrossProduct`: the cross product is
  a continuous bilinear map.
* `TauCeti.inner_self_euclideanCrossProduct`, `TauCeti.inner_euclideanCrossProduct_self` and
  `TauCeti.norm_euclideanCrossProduct_le`: `u ⨯₃ v` is orthogonal to `u` and to `v`, and
  `‖u ⨯₃ v‖ ≤ ‖u‖ ‖v‖`.
* `TauCeti.inner_euclideanCrossProduct_left`: the infinitesimal rotation is skew-adjoint.
* `TauCeti.inner_euclideanCrossProduct_map_map`: a linear map multiplies the triple product by its
  determinant.
* `TauCeti.euclideanSoThreeEquiv`: the hat map `ℝ³ ≃ₗ[ℝ] so(3)`.
* `TauCeti.coe_euclideanSoThreeEquiv`: the hat map sends `u` to the infinitesimal rotation
  `TauCeti.euclideanCrossProduct u`, which therefore determines `u`
  (`TauCeti.euclideanCrossProduct_injective`).
* `TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct`: for an operator `A` on `ℝ³`, the operator
  `A - A†` is an explicit cross product, the pointwise form of the curl.
* `TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct_sum`: the same axis as `∑ⱼ eⱼ × A eⱼ`.
* `TauCeti.sum_apply_single_euclideanCrossProduct_eq_zero`: `∑ⱼ H(eⱼ, eⱼ ⨯₃ u) = 0` for a
  symmetric bilinear form `H`, the pointwise form of `curl ∇ = 0`.
* `TauCeti.lie_euclideanSoThreeEquiv`: the hat map carries the cross product to the commutator.
-/

public section

open Matrix WithLp

/-- The volume form of the standard orientation of `ℝ³` is the triple product:
`vol(u, v, w) = u ⬝ (v × w)`. -/
theorem EuclideanSpace.volumeForm_basisFun_orientation_three
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm ![u, v, w] =
      ofLp u ⬝ᵥ ofLp v ⨯₃ ofLp w := by
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
    Module.Basis.det_apply, triple_product_eq_det, ← det_transpose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]

/-! ### The hat map of `ℝ³` -/

namespace TauCeti

open scoped InnerProductSpace

/-- The **infinitesimal rotations** of Euclidean three-space: the axis `u` gives the endomorphism
`v ↦ u ⨯₃ v`, linearly in `u`. -/
noncomputable def euclideanCrossProduct :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Module.End ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ toLp 2 (ofLp u ⨯₃ ofLp v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The infinitesimal rotation about `u` sends `v` to `u ⨯₃ v`. -/
@[simp]
theorem euclideanCrossProduct_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanCrossProduct u v = toLp 2 (ofLp u ⨯₃ ofLp v) :=
  (rfl)

/-- The cross product of `ℝ³` as a continuous bilinear map. -/
noncomputable def euclideanCrossProductCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ euclideanCrossProduct)

/-- The continuous bilinear cross product sends `u, v` to `u ⨯₃ v`. -/
@[simp]
theorem euclideanCrossProductCLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanCrossProductCLM u v = euclideanCrossProduct u v := by
  simp only [euclideanCrossProductCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- The cross product of continuous maps into `ℝ³` is continuous. -/
@[fun_prop]
theorem _root_.Continuous.euclideanCrossProduct {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ euclideanCrossProduct (f x) (g x) := by
  simp_rw [← euclideanCrossProductCLM_apply]
  exact euclideanCrossProductCLM.continuous₂.comp (hf.prodMk hg)

/-- The axis `u` is orthogonal to the rotated vector `u ⨯₃ v`. -/
theorem inner_self_euclideanCrossProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclideanCrossProduct u v⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]

/-- The vector `v` is orthogonal to its rotation `u ⨯₃ v`. -/
theorem inner_euclideanCrossProduct_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclideanCrossProduct u v⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_cross_self]

/-- The cross product is bounded by the product of the norms: `‖u ⨯₃ v‖ ≤ ‖u‖ ‖v‖`. -/
theorem norm_euclideanCrossProduct_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclideanCrossProduct u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [euclideanCrossProduct_apply, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)

/-- The infinitesimal rotation `v ↦ u ⨯₃ v` is skew-adjoint: `⟪u ⨯₃ v, w⟫ = -⟪v, u ⨯₃ w⟫`. -/
theorem inner_euclideanCrossProduct_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclideanCrossProduct u v, w⟫_ℝ = -⟪v, euclideanCrossProduct u w⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- **A linear map multiplies the triple product by its determinant**:
`⟪T u × T v, T w⟫ = det T ⟪u × v, w⟫`. -/
theorem inner_euclideanCrossProduct_map_map
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclideanCrossProduct (T u) (T v), T w⟫_ℝ =
      LinearMap.det T * ⟪euclideanCrossProduct u v, w⟫_ℝ := by
  -- The triple product is the determinant in the standard basis.
  have hdet (u v w : EuclideanSpace ℝ (Fin 3)) : ⟪euclideanCrossProduct u v, w⟫_ℝ =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] := by
    rw [Module.Basis.det_apply, det_fin_three]
    simp [Module.Basis.toMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct, cross_apply,
      dotProduct, Fin.sum_univ_three]
    ring
  have h : ![T u, T v, T w] = T ∘ ![u, v, w] := by
    ext i
    fin_cases i <;> rfl
  rw [hdet, hdet, h, Module.Basis.det_comp]

/-- The **hat map** of Euclidean three-space: the linear isomorphism from `ℝ³` onto the orthogonal
Lie algebra `so(3)` of skew-adjoint endomorphisms sending the axis `u` to the infinitesimal
rotation `v ↦ u ⨯₃ v`. It is the matrix hat map `TauCeti.soThreeEquiv` transported along the
standard basis by `TauCeti.skewAdjointLieEquivOfBasis`. -/
noncomputable def euclideanSoThreeEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ]
      skewAdjointLieSubalgebra (innerₗ (EuclideanSpace ℝ (Fin 3))) :=
  -- The two `.trans` steps line up because `LieAlgebra.Orthogonal.so (Fin 3) ℝ`, the codomain of
  -- `soThreeEquiv`, unfolds to `skewAdjointMatricesLieSubalgebra 1`, the domain of the transport
  -- (the standard basis is orthonormal, so the inner product has matrix `1`).
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans ((soThreeEquiv ℝ).trans
    (skewAdjointLieEquivOfBasis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis _
      (LinearMap.BilinForm.toMatrix_innerₗ_orthonormalBasis _)).toLinearEquiv)

/-- The hat map is the matrix hat map `TauCeti.soThreeEquiv` of the coordinates of `u`, transported
along the standard basis by `TauCeti.skewAdjointLieEquivOfBasis`. -/
theorem euclideanSoThreeEquiv_apply (u : EuclideanSpace ℝ (Fin 3)) :
    euclideanSoThreeEquiv u =
      skewAdjointLieEquivOfBasis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis _
        (LinearMap.BilinForm.toMatrix_innerₗ_orthonormalBasis _) (soThreeEquiv ℝ (ofLp u)) :=
  -- `LinearEquiv.trans` applies its factors in turn, and `WithLp.linearEquiv 2 ℝ _ u` is `ofLp u`.
  (rfl)

/-- The hat map sends the axis `u` to the infinitesimal rotation `v ↦ u ⨯₃ v`. -/
theorem coe_euclideanSoThreeEquiv_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    (euclideanSoThreeEquiv u : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) v =
      toLp 2 (ofLp u ⨯₃ ofLp v) := by
  rw [euclideanSoThreeEquiv_apply]
  refine (LinearMap.congr_fun (coe_skewAdjointLieEquivOfBasis_apply _ _ _
    (soThreeEquiv ℝ (ofLp u))) v).trans ?_
  rw [Matrix.toLinAlgEquiv_apply]
  ext i
  simp [← crossProductMatrix_mulVec, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The hat map sends the axis `u` to the infinitesimal rotation `TauCeti.euclideanCrossProduct u`
about it. -/
@[simp]
theorem coe_euclideanSoThreeEquiv (u : EuclideanSpace ℝ (Fin 3)) :
    (euclideanSoThreeEquiv u : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) =
      euclideanCrossProduct u :=
  LinearMap.ext fun v ↦ coe_euclideanSoThreeEquiv_apply u v

/-- An infinitesimal rotation determines its axis. -/
theorem euclideanCrossProduct_injective : Function.Injective euclideanCrossProduct := fun u v h ↦
  euclideanSoThreeEquiv.injective (Subtype.ext (by simp [h]))

/-- The inverse of the hat map reads the axis of `A` off the coordinates of `A e₁`, `A e₂` and
`A e₀`. -/
theorem euclideanSoThreeEquiv_symm_apply
    (A : skewAdjointLieSubalgebra (innerₗ (EuclideanSpace ℝ (Fin 3)))) :
    euclideanSoThreeEquiv.symm A = toLp 2
      ![(A : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 1 1) 2,
        (A : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 2 1) 0,
        (A : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 0 1) 1] := by
  obtain ⟨u, rfl⟩ := euclideanSoThreeEquiv.surjective A
  ext i
  fin_cases i <;> simp [cross_apply]

/-- **For an operator `A` on `ℝ³`, the operator `A - A†` is a cross product**: it is the cross
product with the vector of differences of opposite entries of `A`. For the derivative `A = Du` of
a vector field this vector is the curl `(∂₁u₂ - ∂₂u₁, ∂₂u₀ - ∂₀u₂, ∂₀u₁ - ∂₁u₀)`. -/
theorem sub_adjoint_apply_eq_euclideanCrossProduct
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    (A - ContinuousLinearMap.adjoint A) v = euclideanCrossProduct (toLp 2
      ![A (EuclideanSpace.single 1 1) 2 - A (EuclideanSpace.single 2 1) 1,
        A (EuclideanSpace.single 2 1) 0 - A (EuclideanSpace.single 0 1) 2,
        A (EuclideanSpace.single 0 1) 1 - A (EuclideanSpace.single 1 1) 0]) v := by
  have hA (i : Fin 3) : A v i = ∑ k, v k * A (EuclideanSpace.single k 1) i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [map_sum]
  have hA' (i : Fin 3) : ContinuousLinearMap.adjoint A v i =
      ∑ k, v k * A (EuclideanSpace.single i 1) k := by
    have h := ContinuousLinearMap.adjoint_inner_right A (EuclideanSpace.single i (1 : ℝ)) v
    simpa [PiLp.inner_apply, EuclideanSpace.inner_single_left] using h
  ext i
  rw [sub_apply, PiLp.sub_apply, hA, hA']
  fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

/-- **The axis of `A - A†` in the standard basis.** For an operator `A` on `ℝ³`, the operator
`A - A†` is the cross product with `∑ⱼ eⱼ × A eⱼ`. For the derivative `A = Du` of a vector field
this is the formula `curl u = ∑ⱼ eⱼ × ∂ⱼu`. -/
theorem sub_adjoint_apply_eq_euclideanCrossProduct_sum
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    (A - ContinuousLinearMap.adjoint A) v = euclideanCrossProduct
      (∑ j, euclideanCrossProduct (EuclideanSpace.single j 1)
        (A (EuclideanSpace.single j 1))) v := by
  rw [sub_adjoint_apply_eq_euclideanCrossProduct]
  congr 2
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three, cross_apply] <;> ring

/-- **A symmetric bilinear form kills the curl.** For a symmetric bilinear form `H` on `ℝ³` and
every `u`, `∑ⱼ H(eⱼ, eⱼ ⨯₃ u) = 0`: the coefficients of `H(eⱼ, eₖ)` are antisymmetric in `j, k`.
For the Hessian of a function this is `curl ∇ = 0`. -/
theorem sum_apply_single_euclideanCrossProduct_eq_zero
    (H : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hH : ∀ a b, H a b = H b a) (u : EuclideanSpace ℝ (Fin 3)) :
    ∑ j, H (EuclideanSpace.single j 1) (euclideanCrossProduct (EuclideanSpace.single j 1) u) =
      0 := by
  have h₀ : euclideanCrossProduct (EuclideanSpace.single 0 1) u =
      (-u 2) • EuclideanSpace.single 1 1 + u 1 • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [cross_apply]
  have h₁ : euclideanCrossProduct (EuclideanSpace.single 1 1) u =
      u 2 • EuclideanSpace.single 0 1 + (-u 0) • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [cross_apply]
  have h₂ : euclideanCrossProduct (EuclideanSpace.single 2 1) u =
      (-u 1) • EuclideanSpace.single 0 1 + u 0 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [hH (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1),
    hH (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1),
    hH (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)]
  ring

/-- **The hat map carries the cross product to the commutator**: `⁅û, v̂⁆ = (u ⨯₃ v)^`. This is
the matrix identity `TauCeti.lie_soThreeEquiv` transported along the standard basis. -/
@[simp]
theorem lie_euclideanSoThreeEquiv (u v : EuclideanSpace ℝ (Fin 3)) :
    ⁅euclideanSoThreeEquiv u, euclideanSoThreeEquiv v⁆ =
      euclideanSoThreeEquiv (toLp 2 (ofLp u ⨯₃ ofLp v)) :=
  (congrArg₂ (⁅·, ·⁆) (euclideanSoThreeEquiv_apply u) (euclideanSoThreeEquiv_apply v)).trans <|
    ((skewAdjointLieEquivOfBasis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis _
      (LinearMap.BilinForm.toMatrix_innerₗ_orthonormalBasis _)).map_lie _ _).symm.trans <|
      (congrArg _ (lie_soThreeEquiv (ofLp u) (ofLp v))).trans (euclideanSoThreeEquiv_apply _).symm

end TauCeti
