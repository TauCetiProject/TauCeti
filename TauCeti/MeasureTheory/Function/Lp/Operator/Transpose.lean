/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
public import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The transpose of an operator between `L²` spaces

Let `J` be complex conjugation `f ↦ conj f` on `L²(μ)`, the conjugate-linear isometric involution
`starL 𝕜`. For a bounded operator `A : L²(ν) → L²(μ)` the transpose
`Aᵀ = J A† J : L²(μ) → L²(ν)` is the adjoint of `A` for the bilinear pairing `∫ f g`:
`∫ (Aᵀ f) g dν = ∫ f (A g) dμ`. Unlike the Hilbert adjoint it is linear, not conjugate linear.

## Main declarations

* `TauCeti.l2Transpose`: the transpose `Aᵀ = J A† J`.
* `TauCeti.inner_star_l2Transpose`, `TauCeti.integral_l2Transpose_mul`: the bilinear pairing
  identity `∫ (Aᵀ f) g dν = ∫ f (A g) dμ`, and `TauCeti.l2Transpose_eq_iff` characterizing `Aᵀ`
  by it.
* `TauCeti.l2Transposeₗᵢ`: `A ↦ Aᵀ` as a linear isometric equivalence, so
  `‖Aᵀ‖ = ‖A‖` (`TauCeti.norm_l2Transpose`) and `(Aᵀ)ᵀ = A`
  (`TauCeti.l2Transpose_l2Transpose`).
* `TauCeti.l2Transpose_comp`, `TauCeti.l2Transpose_id`, `TauCeti.l2Transpose_adjoint`:
  `(A B)ᵀ = Bᵀ Aᵀ`, `1ᵀ = 1` and `(A†)ᵀ = (Aᵀ)†`.
* `TauCeti.l2Transpose_multiplicationOperator`: a multiplication operator is its own transpose,
  `D_fᵀ = D_f`, while its adjoint is `D_{conj f}`.
* `TauCeti.swapKernel`, `TauCeti.l2Transpose_integralOperatorL2`: the transpose of the integral
  operator of `K ∈ L²(μ ⊗ ν)` is the integral operator of the flipped kernel
  `(y, x) ↦ K (x, y)`. On the way, conjugating an integral operator by `J` conjugates its kernel
  (`TauCeti.star_integralOperatorL2_star`).

These are the operator statements of SchattenClassesAndSchurMultipliers §2.3.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti

variable {α β γ 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

/-! ### The transpose -/

/-- **The transpose** `Aᵀ = J A† J` of a bounded operator `A : L²(ν) → L²(μ)`, where `J` is
pointwise complex conjugation. It is the adjoint of `A` for the bilinear pairing `∫ f g`
(`TauCeti.integral_l2Transpose_mul`). -/
def l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν :=
  (starL 𝕜 : Lp 𝕜 2 ν ≃L⋆[𝕜] Lp 𝕜 2 ν).toContinuousLinearMap.comp
    ((ContinuousLinearMap.adjoint A).comp
      (starL 𝕜 : Lp 𝕜 2 μ ≃L⋆[𝕜] Lp 𝕜 2 μ).toContinuousLinearMap)

/-- The transpose applied to `f` is `J (A† (J f))`. -/
theorem l2Transpose_apply (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    l2Transpose A f = star (ContinuousLinearMap.adjoint A (star f)) :=
  (rfl)

/-- **The bilinear pairing identity**, in inner-product form:
`⟪J (Aᵀ f), g⟫ = ⟪J f, A g⟫`. -/
theorem inner_star_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    ⟪star (l2Transpose A f), g⟫_𝕜 = ⟪star f, A g⟫_𝕜 := by
  rw [l2Transpose_apply, star_star, ContinuousLinearMap.adjoint_inner_left]

/-- `⟪J f, g⟫ = ∫ f g`: the inner product against a conjugate is the bilinear pairing. -/
theorem inner_star_eq_integral_mul (f g : Lp 𝕜 2 μ) : ⟪star f, g⟫_𝕜 = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_star f] with x hx
  rw [hx, Pi.star_apply, RCLike.inner_apply, RCLike.star_def, RCLike.conj_conj, mul_comm]

/-- **The bilinear pairing identity** `∫ (Aᵀ f) g dν = ∫ f (A g) dμ`. -/
theorem integral_l2Transpose_mul (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ)
    (g : Lp 𝕜 2 ν) : ∫ y, l2Transpose A f y * g y ∂ν = ∫ x, f x * A g x ∂μ := by
  rw [← inner_star_eq_integral_mul, ← inner_star_eq_integral_mul, inner_star_l2Transpose]

/-- The transpose is characterized by the bilinear pairing identity. -/
theorem l2Transpose_eq_iff {A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν} :
    l2Transpose A = B ↔ ∀ f g, ⟪star (B f), g⟫_𝕜 = ⟪star f, A g⟫_𝕜 := by
  refine ⟨fun h ↦ h ▸ inner_star_l2Transpose A, fun h ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  refine star_injective (ext_inner_right 𝕜 fun g ↦ ?_)
  rw [inner_star_l2Transpose, h]

/-- The transpose as a linear map. Its algebra and norm lemmas are proved through
`TauCeti.l2Transposeₗᵢ`. -/
private def l2Transposeₗ : (Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) →ₗ[𝕜] (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν) where
  toFun := l2Transpose
  map_add' A B := ContinuousLinearMap.ext fun f ↦ by
    simp only [l2Transpose_apply, map_add, add_apply, star_add]
  map_smul' c A := ContinuousLinearMap.ext fun f ↦ by
    simp only [l2Transpose_apply, smul_apply, star_smul, RCLike.star_def, RCLike.conj_conj,
      RingHom.id_apply, ContinuousLinearMap.adjoint.map_smulₛₗ]

/-- The bilinear pairing `⟪J f, g⟫ = ∫ f g` is symmetric. -/
theorem inner_star_comm (f g : Lp 𝕜 2 μ) : ⟪star f, g⟫_𝕜 = ⟪star g, f⟫_𝕜 := by
  simp only [inner_star_eq_integral_mul, mul_comm]

/-- The transpose is an involution: `(Aᵀ)ᵀ = A`. -/
@[simp]
theorem l2Transpose_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (l2Transpose A) = A :=
  l2Transpose_eq_iff.2 fun g f ↦ by
    rw [inner_star_comm, ← inner_star_l2Transpose, inner_star_comm]

/-- The transpose does not increase the operator norm. -/
private theorem norm_l2Transpose_le (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    ‖l2Transpose A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [l2Transpose_apply, norm_star, ← norm_star f, ← ContinuousLinearMap.adjoint.norm_map A]
  exact (ContinuousLinearMap.adjoint A).le_opNorm _

/-- **The transpose is a linear isometric equivalence** `A ↦ Aᵀ`, with inverse the transpose in
the other direction. -/
def l2Transposeₗᵢ : (Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) ≃ₗᵢ[𝕜] (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν) where
  toLinearMap := l2Transposeₗ
  invFun := l2Transpose
  left_inv := l2Transpose_l2Transpose
  right_inv := l2Transpose_l2Transpose
  norm_map' A := by
    change ‖l2Transpose A‖ = ‖A‖
    refine le_antisymm (norm_l2Transpose_le A) ?_
    simpa only [l2Transpose_l2Transpose] using norm_l2Transpose_le (l2Transpose A)

@[simp]
theorem l2Transposeₗᵢ_apply (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) : l2Transposeₗᵢ A = l2Transpose A :=
  (rfl)

/-- The transpose preserves the operator norm: `‖Aᵀ‖ = ‖A‖`. -/
@[simp]
theorem norm_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) : ‖l2Transpose A‖ = ‖A‖ :=
  l2Transposeₗᵢ.norm_map A

/-- The transpose is additive. -/
@[simp]
theorem l2Transpose_add (A B : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (A + B) = l2Transpose A + l2Transpose B :=
  map_add l2Transposeₗᵢ A B

/-- The transpose is linear, not conjugate linear: `(c • A)ᵀ = c • Aᵀ`. -/
@[simp]
theorem l2Transpose_smul (c : 𝕜) (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (c • A) = c • l2Transpose A :=
  map_smul l2Transposeₗᵢ c A

/-- The transpose of the zero operator is zero. -/
@[simp]
theorem l2Transpose_zero : l2Transpose (0 : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) = 0 :=
  map_zero l2Transposeₗᵢ

/-- The transpose reverses composition: `(A B)ᵀ = Bᵀ Aᵀ`. -/
theorem l2Transpose_comp (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (B : Lp 𝕜 2 ρ →L[𝕜] Lp 𝕜 2 ν) :
    l2Transpose (A.comp B) = (l2Transpose B).comp (l2Transpose A) :=
  ContinuousLinearMap.ext fun f ↦ by
    simp only [l2Transpose_apply, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply, star_star]

/-- The transpose of the identity is the identity. -/
@[simp]
theorem l2Transpose_id :
    l2Transpose (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ)) = ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) :=
  ContinuousLinearMap.ext fun f ↦ by
    simp only [l2Transpose_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      star_star]

/-- Conjugation reverses the inner product on `L²`: `⟪J f, J g⟫ = ⟪g, f⟫`. -/
theorem inner_star_star (f g : Lp 𝕜 2 μ) : ⟪star f, star g⟫_𝕜 = ⟪g, f⟫_𝕜 := by
  rw [inner_star_eq_integral_mul, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_star g] with x hx
  rw [hx, Pi.star_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- The adjoint of the transpose is `J A J`. -/
theorem adjoint_l2Transpose_apply (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    ContinuousLinearMap.adjoint (l2Transpose A) g = star (A (star g)) := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, l2Transpose_apply, ← inner_star_star,
    star_star, ContinuousLinearMap.adjoint_inner_left, ← inner_star_star (A (star g)),
    star_star]

/-- The transpose commutes with the adjoint: `(A†)ᵀ = (Aᵀ)†`. -/
theorem l2Transpose_adjoint (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.adjoint (l2Transpose A) :=
  ContinuousLinearMap.ext fun g ↦ by
    rw [adjoint_l2Transpose_apply, l2Transpose_apply, ContinuousLinearMap.adjoint_adjoint]

/-! ### Multiplication operators -/

/-- Conjugation of a product: `J (a f) = (star a) (J f)` for `a ∈ L∞`. -/
theorem star_multiplicationOperator (a : Lp 𝕜 ∞ μ) (f : Lp 𝕜 2 μ) :
    star (multiplicationOperator a f) = multiplicationOperator (star a) (star f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_star (multiplicationOperator a f), multiplicationOperator_ae a f,
    multiplicationOperator_ae (star a) (star f), coeFn_star a, coeFn_star f]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.star_apply, h₂, h₃, h₄, h₅, Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul,
    star_mul', RCLike.star_def]

/-- **A multiplication operator is its own transpose**, `D_aᵀ = D_a`, while its adjoint is
`D_{star a}` (`MeasureTheory.Lp.adjoint_multiplicationOperator`). -/
@[simp]
theorem l2Transpose_multiplicationOperator (a : Lp 𝕜 ∞ μ) :
    l2Transpose (multiplicationOperator (E := 𝕜) (p := 2) a) = multiplicationOperator a :=
  ContinuousLinearMap.ext fun f ↦ by
    rw [l2Transpose_apply, adjoint_multiplicationOperator, star_multiplicationOperator,
      star_star, star_star]

/-! ### Integral operators -/

section Kernel

variable [SFinite ν]

/-- **Conjugating an integral operator by `J`** conjugates its kernel:
`J T_K J = T_{conj K}`. -/
theorem star_integralOperatorL2_star (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    star (integralOperatorL2 μ ν K (star f)) = integralOperatorL2 μ ν (star K) f := by
  refine (integralOperatorL2_eq_iff.2 ?_).symm
  have hK := Measure.ae_ae_of_ae_prod (coeFn_star K)
  filter_upwards [coeFn_star (integralOperatorL2 μ ν K (star f)),
    coeFn_integralOperatorL2 K (star f), hK] with x h₁ h₂ h₃
  rw [h₁, Pi.star_apply, h₂, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [h₃, coeFn_star f] with y hy hf
  rw [hy, hf, Pi.star_apply, Pi.star_apply, map_mul, RCLike.star_def, RCLike.conj_conj]

variable [SFinite μ]

/-- The flipped kernel `(y, x) ↦ K (x, y)` of `K ∈ L²(μ ⊗ ν)`, an element of `L²(ν ⊗ μ)`. -/
def swapKernel (K : Lp 𝕜 2 (μ.prod ν)) : Lp 𝕜 2 (ν.prod μ) :=
  Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap K

/-- The flipped kernel computes `p ↦ K p.swap` almost everywhere. -/
theorem coeFn_swapKernel (K : Lp 𝕜 2 (μ.prod ν)) :
    swapKernel K =ᵐ[ν.prod μ] fun p ↦ K p.swap :=
  coeFn_compMeasurePreserving K Measure.measurePreserving_swap

/-- **The kernel of the transpose.** The transpose of the integral operator of
`K ∈ L²(μ ⊗ ν)` is the integral operator of the flipped kernel `(y, x) ↦ K (x, y)`. -/
@[simp]
theorem l2Transpose_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    l2Transpose (integralOperatorL2 μ ν K) = integralOperatorL2 ν μ (swapKernel K) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [l2Transpose_apply, adjoint_integralOperatorL2, star_integralOperatorL2_star]
  congr 2
  refine Lp.ext ?_
  filter_upwards [coeFn_star (adjointKernel K), coeFn_adjointKernel K, coeFn_swapKernel K]
    with p h₁ h₂ h₃
  rw [h₁, Pi.star_apply, h₂, h₃, RCLike.star_def, RCLike.conj_conj]

end Kernel

end TauCeti
