/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Nondegeneracy of the real inner product

The real inner product `innerₗ E` is a nondegenerate bilinear form on `E`
(`TauCeti.nondegenerate_inner`): a vector orthogonal to every vector is orthogonal to itself, hence
zero. This is the hypothesis under which Mathlib's bilinear-form constructions, such as the dual
basis `LinearMap.BilinForm.dualBasis`, apply to the inner product. Its nonzero multiples are
nondegenerate too (`TauCeti.nondegenerate_smul_innerₗ`). The inner product is also
symmetric (`TauCeti.isSymm_innerₗ`) and positive definite
(`TauCeti.posDef_toQuadraticMap_innerₗ`), and it is the bilinear form of the continuous inner
product `innerSL ℝ` (`TauCeti.toBilinForm_innerSL`). In finite dimension it is
moreover a perfect pairing (`TauCeti.bijective_innerₗ`), as Mathlib's `exteriorPower.hodgeStar`
requires of its bilinear form, and the vector representing a continuous linear functional `η` has
inner square `‖η‖²` (`TauCeti.innerₗ_toDual_symm_toDual_symm`). Its pullback along an injective
linear map, such as the metric induced by an immersion, is again nondegenerate
(`TauCeti.nondegenerate_inner_comp`), so a vector is determined by its pairings with it
(`TauCeti.eq_of_forall_inner_comp`).

The dual basis of a basis `b` for the inner product pairs with a vector to give its coordinates
in `b` (`Module.Basis.inner_dualBasis_left`), and it is obtained from `b` by the inverse of the Gram
matrix (`Module.Basis.dualBasis_innerₗ_eq_sum`). In a coordinate frame `∂ᵢ` of a Riemannian metric
`g`, the `i`-th dual basis vector is thus the image `(dxⁱ)♯ = ∑ⱼ gⁱʲ ∂ⱼ` of the coordinate covector
`dxⁱ` under the sharp isomorphism.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product is a nondegenerate bilinear form. -/
theorem nondegenerate_inner : (innerₗ E).Nondegenerate :=
  ⟨fun x hx ↦ inner_self_eq_zero.mp (hx x), fun y hy ↦ inner_self_eq_zero.mp (hy y)⟩

/-- The real inner product is a symmetric bilinear form. -/
theorem isSymm_innerₗ : LinearMap.BilinForm.IsSymm (innerₗ E) :=
  LinearMap.BilinForm.isSymm_iff.2 isSymm_inner

/-- The real inner product is a positive-definite bilinear form: its quadratic form `v ↦ ⟪v, v⟫`
is positive away from `0`. -/
theorem posDef_toQuadraticMap_innerₗ : (LinearMap.BilinMap.toQuadraticMap (innerₗ E)).PosDef :=
  fun _ ↦ real_inner_self_pos.2

/-- The bilinear form of the continuous inner product `innerSL ℝ` is the inner product
`innerₗ E`. -/
@[simp]
theorem toBilinForm_innerSL : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).toBilinForm = innerₗ E := by
  ext u v
  simp [innerSL_apply_apply ℝ]

/-- A nonzero scalar multiple of the real inner product is nondegenerate. -/
theorem nondegenerate_smul_innerₗ {c : ℝ} (hc : c ≠ 0) :
    (c • innerₗ E : LinearMap.BilinForm ℝ E).Nondegenerate :=
  (BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)).2 nondegenerate_inner

/-- The bilinear form of a nonzero scalar multiple of the continuous inner product `innerSL ℝ` is
nondegenerate. -/
theorem nondegenerate_toBilinForm_smul_innerSL {c : ℝ} (hc : c ≠ 0) :
    (c • innerSL ℝ (E := E)).toBilinForm.Nondegenerate := by
  rw [ContinuousLinearMap.toBilinForm_smul, toBilinForm_innerSL]
  exact nondegenerate_smul_innerₗ hc

/-- In finite dimension the real inner product is a perfect pairing: `v ↦ ⟪v, ·⟫` is a bijection
onto the dual. -/
theorem bijective_innerₗ [FiniteDimensional ℝ E] : Function.Bijective (innerₗ E) := by
  convert (LinearMap.BilinForm.toDual (innerₗ E) nondegenerate_inner).bijective using 1
  ext v w
  exact (LinearMap.BilinForm.toDual_def nondegenerate_inner).symm

/-- The vector representing a continuous linear functional `η` through the inner product has inner
square `‖η‖²`. -/
theorem innerₗ_toDual_symm_toDual_symm [FiniteDimensional ℝ E] (η : E →L[ℝ] ℝ) :
    innerₗ E ((LinearMap.BilinForm.toDual (innerₗ E) nondegenerate_inner).symm η)
      ((LinearMap.BilinForm.toDual (innerₗ E) nondegenerate_inner).symm η) = ‖η‖ ^ 2 := by
  set x := (LinearMap.BilinForm.toDual (innerₗ E) nondegenerate_inner).symm η
  have hx : η = innerSL ℝ x := by
    ext y
    rw [innerSL_apply_apply, ← innerₗ_apply_apply, LinearMap.BilinForm.apply_toDual_symm_apply,
      ContinuousLinearMap.coe_coe]
  rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, hx, innerSL_apply_norm]

/-- The real inner product pulled back along an injective linear map is nondegenerate: a vector
`v` with `⟪L v, L w⟫ = 0` for every `w` has `⟪L v, L v⟫ = 0`, so `L v = 0`. -/
theorem nondegenerate_inner_comp {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] E}
    (hL : Function.Injective L) : (LinearMap.BilinForm.comp (innerₗ E) L L).Nondegenerate :=
  ⟨fun v hv ↦ hL <| by simpa using hv v, fun w hw ↦ hL <| by simpa using hw w⟩

/-- For an injective linear map `L`, a vector `u` is determined by the pairings `⟪L u, L w⟫` of the
pulled-back inner product. -/
theorem eq_of_forall_inner_comp {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] E}
    (hL : Function.Injective L) {u u' : V} (H : ∀ w, ⟪L u, L w⟫ = ⟪L u', L w⟫) : u = u' := by
  rw [← sub_eq_zero]
  refine (nondegenerate_inner_comp hL).1 _ fun w ↦ ?_
  simp [H]

end TauCeti

namespace Module.Basis

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product with the `i`-th vector of the dual basis of `b` is the `i`-th coordinate
in `b`. -/
@[simp]
theorem inner_dualBasis_left {ι : Type*} [DecidableEq ι] [Finite ι] (b : Basis ι ℝ E) (i : ι)
    (v : E) :
    ⟪LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_inner b i, v⟫ = b.repr v i := by
  rw [LinearMap.BilinForm.repr_apply_eq_apply_dualBasis nondegenerate_inner, innerₗ_apply_apply]

/-- **The dual basis through the inverse Gram matrix**: the `i`-th vector of the dual basis of
`b` is `∑ⱼ (G⁻¹)ᵢⱼ bⱼ`, where `G = (⟪bᵢ, bⱼ⟫)` is the Gram matrix of `b`. -/
theorem dualBasis_innerₗ_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (i : ι) :
    LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_inner b i =
      ∑ j, (Matrix.gram ℝ b)⁻¹ i j • b j := by
  rw [LinearMap.BilinForm.dualBasis_apply_eq_sum_inv_toMatrix_smul,
    LinearMap.BilinForm.toMatrix_innerₗ]

end Module.Basis
