/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting

/-!
# Hilbert algebras

A *Hilbert algebra* (Dixmier 1963, Définition 3, p. 229) is a `⋆`-algebra `𝔄` with an inner product
such that `⟪x⋆, y⋆⟫ = ⟪y, x⟫` and `⟪x y, z⟫ = ⟪y, x⋆ z⟫`, left multiplications are bounded, and the
span of the products `x y` is dense in `𝔄`. We record the inner product by a linear map `Λ : 𝔄 → H`
into an inner product space: `LinearMap.IsHilbertAlgebra Λ` says that the injective linear map `Λ`,
with dense range, makes `𝔄` a Hilbert algebra for the inner product `⟪Λ x, Λ y⟫`. In this way `𝔄`
can keep a norm of its own, for instance when it is an algebra of operators.

The space `H` need not be complete. If it is, it realizes the Hilbert space completion of `𝔄`, and
the operators below extend to it. Then a Hilbert algebra acts on `H` by left multiplication,
`λ(x) Λ(y) = Λ(x y)`. This is a faithful nondegenerate `⋆`-representation
(`LinearMap.IsHilbertAlgebra.leftMul`). The involution extends to a conjugate-linear isometric
involution `J` of `H` (`LinearMap.IsHilbertAlgebra.conj`). Right multiplications are bounded too
(`LinearMap.IsHilbertAlgebra.exists_norm_mul_right_le`). They are the operators `J λ(x) J`, since
`J λ(x) J Λ(y) = Λ(y x⋆)`, and commute with the left multiplications.

## Main definitions

* `LinearMap.IsHilbertAlgebra`: Hilbert algebras.
* `LinearMap.IsHilbertAlgebra.leftMul`: the representation by left multiplications.
* `LinearMap.IsHilbertAlgebra.conj`: the conjugation extending the involution.

## Main results

* `LinearMap.IsHilbertAlgebra.dense_span_leftMul`, `LinearMap.IsHilbertAlgebra.leftMul_injective`:
  the representation by left multiplications is nondegenerate and faithful.
* `LinearMap.IsHilbertAlgebra.exists_norm_mul_right_le`: right multiplications are bounded.
* `LinearMap.IsHilbertAlgebra.leftMul_conj_leftMul_conj`: `λ(x)` commutes with `J λ(y) J`.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Définition 3, p. 229.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 𝔄 H : Type*} [RCLike 𝕜] [NonUnitalRing 𝔄] [StarRing 𝔄] [Module 𝕜 𝔄]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {Λ : 𝔄 →ₗ[𝕜] H}

/-- A **Hilbert algebra**: a `⋆`-algebra `𝔄` with an injective linear map `Λ` onto a dense subspace
of an inner product space `H` such that, for the inner product `⟪Λ x, Λ y⟫`, the involution is
isometric, left multiplication by `x⋆` is adjoint to left multiplication by `x`, left
multiplications are bounded, and the products `x y` have dense span. -/
structure IsHilbertAlgebra (Λ : 𝔄 →ₗ[𝕜] H) : Prop where
  /-- The inner product on `𝔄` is definite. -/
  injective : Function.Injective Λ
  /-- The involution is conjugate-isometric. -/
  inner_star_star (x y : 𝔄) : ⟪Λ (star x), Λ (star y)⟫_𝕜 = ⟪Λ y, Λ x⟫_𝕜
  /-- Left multiplication by `x⋆` is adjoint to left multiplication by `x`. -/
  inner_mul_left (x y z : 𝔄) : ⟪Λ (x * y), Λ z⟫_𝕜 = ⟪Λ y, Λ (star x * z)⟫_𝕜
  /-- Left multiplications are bounded. -/
  exists_norm_mul_le (x : 𝔄) : ∃ C : ℝ, ∀ y, ‖Λ (x * y)‖ ≤ C * ‖Λ y‖
  /-- The products have dense span. -/
  dense_span_mul : Dense (Submodule.span 𝕜 (Set.range fun p : 𝔄 × 𝔄 ↦ Λ (p.1 * p.2)) : Set H)

namespace IsHilbertAlgebra

/-- The image of a Hilbert algebra in its inner product space `H` is dense. -/
theorem denseRange (h : IsHilbertAlgebra Λ) : DenseRange Λ :=
  h.dense_span_mul.mono <| by
    rw [← LinearMap.coe_range, SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Λ.mem_range_self _

/-- The involution of a Hilbert algebra preserves the norm. -/
theorem norm_star (h : IsHilbertAlgebra Λ) (x : 𝔄) : ‖Λ (star x)‖ = ‖Λ x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := 𝕜), h.inner_star_star]

/-- Right multiplication by `x⋆` is adjoint to right multiplication by `x`. -/
theorem inner_mul_right (h : IsHilbertAlgebra Λ) (x y z : 𝔄) :
    ⟪Λ (y * x), Λ z⟫_𝕜 = ⟪Λ y, Λ (z * star x)⟫_𝕜 := by
  rw [← h.inner_star_star z (y * x), star_mul, ← h.inner_mul_left x (star z) (star y),
    ← h.inner_star_star (z * star x) y, star_mul, star_star]

/-- Right multiplications of a Hilbert algebra are bounded. -/
theorem exists_norm_mul_right_le (h : IsHilbertAlgebra Λ) (x : 𝔄) :
    ∃ C : ℝ, ∀ y, ‖Λ (y * x)‖ ≤ C * ‖Λ y‖ := by
  obtain ⟨C, hC⟩ := h.exists_norm_mul_le (star x)
  refine ⟨C, fun y ↦ ?_⟩
  rw [← h.norm_star (y * x), star_mul, ← h.norm_star y]
  exact hC (star y)

/-- Two continuous semilinear maps out of the inner product space `H` of a Hilbert algebra agree
when they agree on `Λ x` for all `x`. -/
theorem continuousLinearMap_ext (h : IsHilbertAlgebra Λ) {R E : Type*} [Semiring R] {σ : 𝕜 →+* R}
    [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module R E] {S T : H →SL[σ] E}
    (hST : ∀ x, S (Λ x) = T (Λ x)) : S = T :=
  DFunLike.coe_injective (h.denseRange.equalizer S.continuous T.continuous (funext hST))

variable [CompleteSpace H]

/-! ### Left multiplications -/

section LeftMul

variable [SMulCommClass 𝕜 𝔄 𝔄]

/-- Left multiplication by `x`, extended to `H`. -/
private noncomputable def leftMulCLM (Λ : 𝔄 →ₗ[𝕜] H) (x : 𝔄) : H →L[𝕜] H :=
  (Λ ∘ₗ LinearMap.mulLeft 𝕜 x).extendOfNorm Λ

private theorem leftMulCLM_apply (h : IsHilbertAlgebra Λ) (x y : 𝔄) :
    leftMulCLM Λ x (Λ y) = Λ (x * y) :=
  LinearMap.extendOfNorm_eq h.denseRange (h.exists_norm_mul_le x) y

variable [IsScalarTower 𝕜 𝔄 𝔄]

/-- The **left multiplication representation** of a Hilbert algebra on its Hilbert space,
`λ(x) Λ(y) = Λ(x y)`. -/
noncomputable def leftMul (h : IsHilbertAlgebra Λ) : 𝔄 →⋆ₙₐ[𝕜] (H →L[𝕜] H) where
  toFun := leftMulCLM Λ
  map_smul' c x := h.continuousLinearMap_ext fun y ↦ by simp [h.leftMulCLM_apply, smul_mul_assoc]
  map_zero' := h.continuousLinearMap_ext fun y ↦ by simp [h.leftMulCLM_apply]
  map_add' x y := h.continuousLinearMap_ext fun z ↦ by simp [h.leftMulCLM_apply, add_mul]
  map_mul' x y := h.continuousLinearMap_ext fun z ↦ by simp [h.leftMulCLM_apply, mul_assoc]
  map_star' x := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w ↦ ?_
    induction v, w using h.denseRange.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h y z => rw [h.leftMulCLM_apply, h.leftMulCLM_apply, h.inner_mul_left, star_star]

/-- `λ(x) Λ(y) = Λ(x y)`. -/
@[simp]
theorem leftMul_apply (h : IsHilbertAlgebra Λ) (x y : 𝔄) : h.leftMul x (Λ y) = Λ (x * y) :=
  h.leftMulCLM_apply x y

/-- The representation of a Hilbert algebra by left multiplications is nondegenerate: the vectors
`λ(x) ξ` have dense span. -/
theorem dense_span_leftMul (h : IsHilbertAlgebra Λ) :
    Dense (Submodule.span 𝕜 (⋃ x, Set.range (h.leftMul x)) : Set H) := by
  refine h.dense_span_mul.mono (Submodule.span_mono ?_)
  rintro _ ⟨p, rfl⟩
  exact Set.mem_iUnion.2 ⟨p.1, Λ p.2, h.leftMul_apply p.1 p.2⟩

/-- The representation of a Hilbert algebra by left multiplications is faithful. -/
theorem leftMul_injective (h : IsHilbertAlgebra Λ) : Function.Injective h.leftMul := by
  refine (injective_iff_map_eq_zero h.leftMul).2 fun x hx ↦ h.injective ?_
  have hx' (y : 𝔄) : Λ (x * y) = 0 := by rw [← h.leftMul_apply, hx, zero_apply]
  -- `⟪Λ(y z), Λ(x)⟫ = ⟪Λ(y), Λ(x z⋆)⟫ = 0`, and the products have dense span.
  rw [map_zero]
  refine h.dense_span_mul.eq_zero_of_mem_orthogonal
    (Submodule.mem_orthogonal_span_range_iff.2 fun p ↦ ?_)
  rw [h.inner_mul_right, hx', inner_zero_right]

end LeftMul

/-! ### The conjugation -/

section Conj

variable [StarModule 𝕜 𝔄]

/-- The **conjugation** `J` of a Hilbert algebra: the conjugate-linear isometric involution of its
Hilbert space extending `Λ(x) ↦ Λ(x⋆)`. -/
noncomputable def conj (h : IsHilbertAlgebra Λ) : H ≃ₗᵢ⋆[𝕜] H :=
  (starLinearEquiv 𝕜 (A := 𝔄)).extendOfIsometry Λ Λ h.denseRange h.denseRange h.norm_star

/-- `J Λ(x) = Λ(x⋆)`. -/
@[simp]
theorem conj_apply (h : IsHilbertAlgebra Λ) (x : 𝔄) : h.conj (Λ x) = Λ (star x) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ h.denseRange h.denseRange h.norm_star x

/-- The conjugation is an involution, `J² = 1`. -/
@[simp]
theorem conj_conj (h : IsHilbertAlgebra Λ) (ξ : H) : h.conj (h.conj ξ) = ξ := by
  induction ξ using h.denseRange.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_id
  | ih x => simp

/-- The conjugation is its own inverse. -/
@[simp]
theorem conj_symm (h : IsHilbertAlgebra Λ) : h.conj.symm = h.conj :=
  LinearIsometryEquiv.ext fun ξ ↦ h.conj.symm_apply_eq.2 (h.conj_conj ξ).symm

variable [IsScalarTower 𝕜 𝔄 𝔄] [SMulCommClass 𝕜 𝔄 𝔄]

/-- Left multiplications commute with their conjugates by `J`. The conjugate `J λ(y) J` is the right
multiplication by `y⋆`, since `J λ(y) J Λ(z) = Λ(z y⋆)`. -/
theorem leftMul_conj_leftMul_conj (h : IsHilbertAlgebra Λ) (x y : 𝔄) (ξ : H) :
    h.leftMul x (h.conj (h.leftMul y (h.conj ξ))) =
      h.conj (h.leftMul y (h.conj (h.leftMul x ξ))) := by
  induction ξ using h.denseRange.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z => simp [mul_assoc]

end Conj

end IsHilbertAlgebra

end LinearMap
