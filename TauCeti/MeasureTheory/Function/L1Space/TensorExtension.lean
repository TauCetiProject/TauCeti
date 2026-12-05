/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.ProjectiveTensor
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Extending operators on scalar `L¹` to Bochner spaces

Let `T : L¹(μ) → L^q(ν)` be a bounded operator between scalar Lebesgue spaces, `1 ≤ q ≤ ∞`, over
`𝕜 = ℝ` or `ℂ`, with arbitrary measures `μ` and `ν`. For every Banach space `X` there is a unique
bounded operator

`T_X : L¹(μ; X) → L^q(ν; X)`

acting on elementary tensors by `T_X (φ ⊗ x) = (T φ) ⊗ x`, where `φ ⊗ x` is the class of
`s ↦ φ(s) x`. It satisfies `‖T_X‖ ≤ ‖T‖`, with equality when `X ≠ 0`. No positivity of `T` is
needed: this is special to the source exponent `1`. Since Bochner `L¹(μ; X)` is the completed
projective tensor product `L¹(μ) ⊗̂π X` (`TauCeti.lpOneTensorEquiv`), the operator `T_X` is the
map induced, by the universal property of that tensor product, by the bounded bilinear map
`(φ, x) ↦ (T φ) ⊗ x`.

The construction is natural in the fibre: `T_X` commutes with every bounded operator `X → Y`
acting pointwise. At `q = ∞`, if `T` takes values in the classes supported on a σ-finite set
(`TauCeti.linftySigma`), then so does `T_X`.

## Main declarations

* `ContinuousLinearMap.lpOneTensorExtension`: the extension `T_X` of `T` to `X`-valued functions.
* `ContinuousLinearMap.lpOneTensorExtension_toSpanSingleton_compLp`: `T_X (φ ⊗ x) = (T φ) ⊗ x`.
* `ContinuousLinearMap.eq_lpOneTensorExtension_iff`: `T_X` is the only bounded operator with this
  property.
* `ContinuousLinearMap.norm_lpOneTensorExtension_le` and
  `ContinuousLinearMap.norm_lpOneTensorExtension`: `‖T_X‖ ≤ ‖T‖`, with equality for a nonzero
  fibre.
* `ContinuousLinearMap.compLpL_comp_lpOneTensorExtension`: naturality in the fibre.
* `ContinuousLinearMap.lpOneTensorExtension_id`, `ContinuousLinearMap.lpOneTensorExtension_comp`:
  functoriality in the operator.
* `ContinuousLinearMap.lpOneTensorExtension_mem_linftySigma`: preservation of σ-finite support at
  `q = ∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 2.1.3.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal TensorProduct

namespace ContinuousLinearMap

section ElementaryTensor

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {μ : Measure α} {p : ℝ≥0∞}

/-- The `Lᵖ` norm of the elementary tensor `φ ⊗ x`, the class of `s ↦ φ(s) x`, is `‖φ‖ ‖x‖`. -/
theorem norm_toSpanSingleton_compLp (φ : Lp 𝕜 p μ) (x : E) :
    ‖(toSpanSingleton 𝕜 x).compLp φ‖ = ‖φ‖ * ‖x‖ := by
  have hφ := Lp.aestronglyMeasurable φ
  have h : eLpNorm (fun s ↦ toSpanSingleton 𝕜 x (φ s)) p μ = ‖x‖ₑ * eLpNorm φ p μ := by
    rw [← eNorm_norm x, ← eLpNorm_norm _ hφ, ← eLpNorm_const_smul]
    exact eLpNorm_congr_norm_ae ((toSpanSingleton 𝕜 x).continuous.comp_aestronglyMeasurable hφ)
      (hφ.norm.const_smul _) (.of_forall fun s ↦ by simp [norm_smul, mul_comm])
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae ((toSpanSingleton 𝕜 x).coeFn_compLp φ), h,
    ENNReal.toReal_mul, toReal_eNorm, mul_comm]

end ElementaryTensor

variable {𝕜 S R X Y : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
  [CompleteSpace Y]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable (X) in
/-- The extension `T_X : L¹(μ; X) → L^q(ν; X)` of a bounded operator `T : L¹(μ) → L^q(ν)` to
`X`-valued functions. It is the unique bounded operator sending the class of `s ↦ φ(s) x` to the
class of `t ↦ (T φ)(t) x` (`ContinuousLinearMap.eq_lpOneTensorExtension_iff`), and
`‖T_X‖ ≤ ‖T‖`. -/
def lpOneTensorExtension (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) : Lp X 1 μ →L[𝕜] Lp X q ν :=
  CompletedProjectiveTensor.liftIsometry 𝕜 (Lp 𝕜 1 μ) X (Lp X q ν)
      (((lsmul 𝕜 𝕜).flip.compLpL₂ q ν).flip ∘L T) ∘L
    ((lpOneTensorEquiv 𝕜 X μ).symm.toContinuousLinearEquiv : Lp X 1 μ →L[𝕜] _)

/-- **The tensor identity.** The extension sends the class of `s ↦ φ(s) x` to the class of
`t ↦ (T φ)(t) x`. -/
@[simp]
theorem lpOneTensorExtension_toSpanSingleton_compLp (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν)
    (φ : Lp 𝕜 1 μ) (x : X) :
    T.lpOneTensorExtension X ((toSpanSingleton 𝕜 x).compLp φ) =
      (toSpanSingleton 𝕜 x).compLp (T φ) := by
  rw [lpOneTensorExtension, comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ← lpOneTensorEquiv_coe_tmul,
    LinearIsometryEquiv.symm_apply_apply, CompletedProjectiveTensor.liftIsometry_coe]
  simp [ProjectiveTensor.liftIsometry_apply_tmul]

/-- The extension sends the indicator class `𝟙_A x` to the class of `t ↦ (T 𝟙_A)(t) x`. -/
theorem lpOneTensorExtension_indicatorConstLp (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X) :
    T.lpOneTensorExtension X (indicatorConstLp 1 hA hμA x) =
      (toSpanSingleton 𝕜 x).compLp (T (indicatorConstLp 1 hA hμA (1 : 𝕜))) := by
  rw [← lpOneTensorExtension_toSpanSingleton_compLp, compLp_indicatorConstLp,
    toSpanSingleton_apply, one_smul]

/-- **Uniqueness.** A bounded operator `U : L¹(μ; X) → L^q(ν; X)` is the extension of `T` exactly
when it sends the class of `s ↦ φ(s) x` to the class of `t ↦ (T φ)(t) x` for all `φ` and `x`. -/
theorem eq_lpOneTensorExtension_iff (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν)
    (U : Lp X 1 μ →L[𝕜] Lp X q ν) :
    U = T.lpOneTensorExtension X ↔
      ∀ (φ : Lp 𝕜 1 μ) (x : X),
        U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) := by
  refine ⟨fun h φ x ↦ by rw [h, lpOneTensorExtension_toSpanSingleton_compLp], fun h ↦ ?_⟩
  refine ext_indicatorConstLp ENNReal.one_ne_top fun A hA hμA x ↦ ?_
  rw [lpOneTensorExtension_indicatorConstLp, ← h, compLp_indicatorConstLp, toSpanSingleton_apply,
    one_smul]

/-- The extension of `T` has norm at most `‖T‖`. -/
theorem norm_lpOneTensorExtension_le (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) :
    ‖T.lpOneTensorExtension X‖ ≤ ‖T‖ := by
  have he : ‖((lpOneTensorEquiv 𝕜 X μ).symm.toContinuousLinearEquiv :
      Lp X 1 μ →L[𝕜] CompletedProjectiveTensor 𝕜 (Lp 𝕜 1 μ) X)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun f ↦ by simp
  let B : Lp 𝕜 q ν →L[𝕜] X →L[𝕜] Lp X q ν := ((lsmul 𝕜 𝕜).flip.compLpL₂ q ν).flip
  have hB : ‖B ∘L T‖ ≤ ‖T‖ := by
    refine (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [opNorm_flip]
    exact (norm_compLpL₂_le _).trans ((opNorm_flip _).trans_le opNorm_lsmul_le)
  rw [lpOneTensorExtension]
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg (B ∘L T)) he).trans hB

/-- **The extension is isometric** on a nonzero fibre: `‖T_X‖ = ‖T‖`. -/
theorem norm_lpOneTensorExtension [Nontrivial X] (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) :
    ‖T.lpOneTensorExtension X‖ = ‖T‖ := by
  refine le_antisymm (norm_lpOneTensorExtension_le T) (opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_)
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine le_of_mul_le_mul_right ?_ hx'
  rw [← norm_toSpanSingleton_compLp, ← lpOneTensorExtension_toSpanSingleton_compLp, mul_assoc,
    ← norm_toSpanSingleton_compLp]
  exact le_opNorm _ _

/-- **Naturality in the fibre.** Extending `T` commutes with every bounded operator `L : X → Y`
acting pointwise. -/
theorem compLpL_comp_lpOneTensorExtension (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) (L : X →L[𝕜] Y) :
    L.compLpL q ν ∘L T.lpOneTensorExtension X = T.lpOneTensorExtension Y ∘L L.compLpL 1 μ := by
  refine ext_indicatorConstLp ENNReal.one_ne_top fun A hA hμA x ↦ ?_
  simp only [comp_apply, compLpL_apply, compLp_indicatorConstLp,
    lpOneTensorExtension_indicatorConstLp, compLp_compLp, comp_toSpanSingleton]

omit [Fact (1 ≤ q)] in
/-- The extension of the identity of `L¹(μ)` is the identity of `L¹(μ; X)`. -/
@[simp]
theorem lpOneTensorExtension_id :
    (ContinuousLinearMap.id 𝕜 (Lp 𝕜 1 μ)).lpOneTensorExtension X =
      ContinuousLinearMap.id 𝕜 (Lp X 1 μ) :=
  ((eq_lpOneTensorExtension_iff _ _).2 fun _ _ ↦ rfl).symm

/-- **Functoriality.** The extension of a composite `T ∘ T₁`, with `T₁ : L¹(μ') → L¹(μ)`, is the
composite of the extensions. -/
theorem lpOneTensorExtension_comp {S' : Type*} [MeasurableSpace S'] {μ' : Measure S'}
    (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) (T₁ : Lp 𝕜 1 μ' →L[𝕜] Lp 𝕜 1 μ) :
    (T ∘L T₁).lpOneTensorExtension X = T.lpOneTensorExtension X ∘L T₁.lpOneTensorExtension X :=
  ((eq_lpOneTensorExtension_iff _ _).2 fun _ _ ↦ by simp).symm

/-- At `q = ∞`, if `T` takes values in the classes supported on a σ-finite set, then so does its
extension. -/
theorem lpOneTensorExtension_mem_linftySigma (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 ∞ ν)
    (hT : ∀ φ, T φ ∈ linftySigma 𝕜 𝕜 ν) (f : Lp X 1 μ) :
    T.lpOneTensorExtension X f ∈ linftySigma 𝕜 X ν := by
  refine Lp.induction ENNReal.one_ne_top (fun f ↦ T.lpOneTensorExtension X f ∈ linftySigma 𝕜 X ν)
    (fun x A hA hμA ↦ ?_) (fun f g _ _ _ hf hg ↦ ?_)
    (isClosed_linftySigma.preimage (T.lpOneTensorExtension X).continuous) f
  · rw [Lp.simpleFunc.coe_indicatorConst, lpOneTensorExtension_indicatorConstLp]
    exact (toSpanSingleton 𝕜 x).compLp_mem_linftySigma (hT _)
  · rw [map_add]
    exact add_mem hf hg

end ContinuousLinearMap
