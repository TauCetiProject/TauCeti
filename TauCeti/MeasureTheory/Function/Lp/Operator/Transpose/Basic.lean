/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
public import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Analysis.InnerProductSpace.L2.Star

/-!
# The transpose of an operator between `L²` spaces

Let `J` be complex conjugation `f ↦ conj f` on `L²(μ)`, the conjugate-linear isometric involution
`starL 𝕜`. For a bounded operator `A : L²(ν) → L²(μ)` the transpose
`Aᵀ = J A† J : L²(μ) → L²(ν)` is the adjoint of `A` for the bilinear pairing `∫ f g`:
`∫ (Aᵀ f) g dν = ∫ f (A g) dμ`. Unlike the Hilbert adjoint it is linear, not conjugate linear.

## Main declarations

* `ContinuousLinearMap.l2Transpose`: the transpose `Aᵀ = J A† J`, written as a composition with
  the conjugate-linear isometry `J = starₗᵢ` in `ContinuousLinearMap.l2Transpose_eq_comp_starₗᵢ`.
* `ContinuousLinearMap.inner_star_l2Transpose`, `ContinuousLinearMap.integral_l2Transpose_mul`:
  the bilinear pairing identity `∫ (Aᵀ f) g dν = ∫ f (A g) dμ`, and
  `ContinuousLinearMap.l2Transpose_eq_iff` characterizing `Aᵀ` by it.
* `ContinuousLinearMap.l2Transposeₗᵢ`: `A ↦ Aᵀ` as a linear isometric equivalence, whose inverse
  is the transpose in the other direction (`ContinuousLinearMap.l2Transposeₗᵢ_symm_apply`), so
  `‖Aᵀ‖ = ‖A‖` (`ContinuousLinearMap.norm_l2Transpose`) and `(Aᵀ)ᵀ = A`
  (`ContinuousLinearMap.l2Transpose_l2Transpose`).
* `ContinuousLinearMap.l2Transpose_comp`, `ContinuousLinearMap.l2Transpose_id`,
  `ContinuousLinearMap.l2Transpose_adjoint`: `(A B)ᵀ = Bᵀ Aᵀ`, `1ᵀ = 1` and `(A†)ᵀ = (Aᵀ)†`, with
  `ContinuousLinearMap.l2Transpose_mul` and `ContinuousLinearMap.l2Transpose_one` for operators
  on one space.
* `ContinuousLinearMap.l2Transpose_rankOne`: `(⟪u, ·⟫ v)ᵀ = ⟪star v, ·⟫ star u`.
* `MeasureTheory.Lp.l2Transpose_multiplicationOperator`: a multiplication operator is its own
  transpose, `D_fᵀ = D_f`, while its adjoint is `D_{conj f}`.
* `TauCeti.l2Transpose_integralOperatorL2`: the transpose of the integral operator of
  `K ∈ L²(μ ⊗ ν)` is the integral operator of the flipped kernel
  `MeasureTheory.Lp.swapKernel K`, `(y, x) ↦ K (x, y)`.

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for the transpose through the
  bilinear pairing and the flip of `S₂` kernels (§1, Remark 1.3).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {α β γ 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

namespace ContinuousLinearMap

/-! ### The transpose -/

/-- **The transpose** `Aᵀ = J A† J` of a bounded operator `A : L²(ν) → L²(μ)`, where `J` is
pointwise complex conjugation. It is the adjoint of `A` for the bilinear pairing `∫ f g`
(`ContinuousLinearMap.integral_l2Transpose_mul`). -/
def l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν :=
  (starL 𝕜 : Lp 𝕜 2 ν ≃L⋆[𝕜] Lp 𝕜 2 ν).toContinuousLinearMap.comp
    ((ContinuousLinearMap.adjoint A).comp
      (starL 𝕜 : Lp 𝕜 2 μ ≃L⋆[𝕜] Lp 𝕜 2 μ).toContinuousLinearMap)

/-- The transpose applied to `f` is `J (A† (J f))`. -/
theorem l2Transpose_apply (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    l2Transpose A f = star (ContinuousLinearMap.adjoint A (star f)) :=
  (rfl)

/-- The transpose is the adjoint sandwiched between the conjugate-linear isometries
`J = starₗᵢ`. -/
theorem l2Transpose_eq_comp_starₗᵢ (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose A =
      (starₗᵢ 𝕜 : Lp 𝕜 2 ν ≃ₗᵢ⋆[𝕜] Lp 𝕜 2 ν).toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.adjoint A).comp
          (starₗᵢ 𝕜 : Lp 𝕜 2 μ ≃ₗᵢ⋆[𝕜] Lp 𝕜 2 μ).toLinearIsometry.toContinuousLinearMap) :=
  ContinuousLinearMap.ext fun f ↦ by simp [l2Transpose_apply]

/-- **The bilinear pairing identity**, in inner-product form:
`⟪J (Aᵀ f), g⟫ = ⟪J f, A g⟫`. -/
theorem inner_star_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    ⟪star (l2Transpose A f), g⟫_𝕜 = ⟪star f, A g⟫_𝕜 := by
  rw [l2Transpose_apply, star_star, ContinuousLinearMap.adjoint_inner_left]

/-- **The bilinear pairing identity** `∫ (Aᵀ f) g dν = ∫ f (A g) dμ`. -/
theorem integral_l2Transpose_mul (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ)
    (g : Lp 𝕜 2 ν) : ∫ y, l2Transpose A f y * g y ∂ν = ∫ x, f x * A g x ∂μ := by
  rw [← Lp.inner_star_eq_integral_mul, ← Lp.inner_star_eq_integral_mul, inner_star_l2Transpose]

/-- The transpose is characterized by the bilinear pairing identity. -/
theorem l2Transpose_eq_iff {A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν} :
    l2Transpose A = B ↔ ∀ f g, ⟪star (B f), g⟫_𝕜 = ⟪star f, A g⟫_𝕜 := by
  refine ⟨fun h ↦ h ▸ inner_star_l2Transpose A, fun h ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  refine star_injective (ext_inner_right 𝕜 fun g ↦ ?_)
  rw [inner_star_l2Transpose, h]

/-- The transpose as a linear map. Its algebra and norm lemmas are proved through
`ContinuousLinearMap.l2Transposeₗᵢ`. -/
private def l2Transposeₗ : (Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) →ₗ[𝕜] (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν) where
  toFun := l2Transpose
  map_add' A B := ContinuousLinearMap.ext fun f ↦ by
    simp only [l2Transpose_apply, map_add, add_apply, star_add]
  map_smul' c A := ContinuousLinearMap.ext fun f ↦ by
    simp only [l2Transpose_apply, smul_apply, star_smul, RCLike.star_def, RCLike.conj_conj,
      RingHom.id_apply, ContinuousLinearMap.adjoint.map_smulₛₗ]

/-- The transpose is an involution: `(Aᵀ)ᵀ = A`. -/
@[simp]
theorem l2Transpose_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (l2Transpose A) = A :=
  l2Transpose_eq_iff.2 fun g f ↦ by
    rw [Lp.inner_star_comm, ← inner_star_l2Transpose, Lp.inner_star_comm]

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
    -- The goal applies the coercion of the structure being built, whose `toFun` is
    -- `l2Transpose` by definition of `l2Transposeₗ`. No rewrite lemma matches this anonymous
    -- structure (`LinearEquiv.coe_mk` fails), so restate it by definitional unfolding.
    change ‖l2Transpose A‖ = ‖A‖
    refine le_antisymm (norm_l2Transpose_le A) ?_
    simpa only [l2Transpose_l2Transpose] using norm_l2Transpose_le (l2Transpose A)

@[simp]
theorem l2Transposeₗᵢ_apply (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) : l2Transposeₗᵢ A = l2Transpose A :=
  (rfl)

/-- The inverse of `ContinuousLinearMap.l2Transposeₗᵢ` is the transpose in the other direction. -/
@[simp]
theorem l2Transposeₗᵢ_symm_apply (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν) :
    l2Transposeₗᵢ.symm B = l2Transpose B :=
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

/-- The transpose commutes with negation. -/
@[simp]
theorem l2Transpose_neg (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (-A) = -l2Transpose A :=
  map_neg l2Transposeₗᵢ A

/-- The transpose commutes with subtraction. -/
@[simp]
theorem l2Transpose_sub (A B : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (A - B) = l2Transpose A - l2Transpose B :=
  map_sub l2Transposeₗᵢ A B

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
@[simp]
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

/-- The transpose reverses multiplication of operators on one space: `(A * B)ᵀ = Bᵀ * Aᵀ`. -/
@[simp]
theorem l2Transpose_mul (A B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (A * B) = l2Transpose B * l2Transpose A :=
  l2Transpose_comp A B

/-- The transpose of the unit operator is the unit operator. -/
@[simp]
theorem l2Transpose_one : l2Transpose (1 : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) = 1 :=
  l2Transpose_id

/-- **The transpose of a rank-one operator**: `(⟪u, ·⟫ v)ᵀ = ⟪star v, ·⟫ star u`. -/
@[simp]
theorem l2Transpose_rankOne (v : Lp 𝕜 2 μ) (u : Lp 𝕜 2 ν) :
    l2Transpose (InnerProductSpace.rankOne 𝕜 v u) =
      InnerProductSpace.rankOne 𝕜 (star u) (star v) := by
  ext1 f
  simp [l2Transpose_apply, star_smul, ← Lp.inner_star_star f]

/-- The adjoint of the transpose is `J A J`. -/
theorem adjoint_l2Transpose_apply (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    ContinuousLinearMap.adjoint (l2Transpose A) g = star (A (star g)) := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, l2Transpose_apply, ← Lp.inner_star_star,
    star_star, ContinuousLinearMap.adjoint_inner_left, ← Lp.inner_star_star (A (star g)),
    star_star]

/-- The transpose commutes with the adjoint: `(A†)ᵀ = (Aᵀ)†`. -/
theorem l2Transpose_adjoint (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.adjoint (l2Transpose A) :=
  ContinuousLinearMap.ext fun g ↦ by
    rw [adjoint_l2Transpose_apply, l2Transpose_apply, ContinuousLinearMap.adjoint_adjoint]

end ContinuousLinearMap

/-! ### Multiplication operators -/

namespace MeasureTheory.Lp

/-- **A multiplication operator is its own transpose**, `D_aᵀ = D_a`, while its adjoint is
`D_{star a}` (`MeasureTheory.Lp.adjoint_multiplicationOperator`). -/
@[simp]
theorem l2Transpose_multiplicationOperator (a : Lp 𝕜 ∞ μ) :
    (multiplicationOperator (E := 𝕜) (p := 2) a).l2Transpose = multiplicationOperator a :=
  ContinuousLinearMap.ext fun f ↦ by
    rw [ContinuousLinearMap.l2Transpose_apply, adjoint_multiplicationOperator,
      star_multiplicationOperator, star_star, star_star]

end MeasureTheory.Lp

/-! ### Integral operators -/

namespace TauCeti

variable [SFinite μ] [SFinite ν]

/-- **The kernel of the transpose.** The transpose of the integral operator of
`K ∈ L²(μ ⊗ ν)` is the integral operator of the flipped kernel `(y, x) ↦ K (x, y)`. -/
@[simp]
theorem l2Transpose_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperatorL2 μ ν K).l2Transpose = integralOperatorL2 ν μ (swapKernel K) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.l2Transpose_apply, adjoint_integralOperatorL2,
    star_integralOperatorL2_star, star_adjointKernel]

end TauCeti
