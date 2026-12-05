/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Tensor extensions of operators between scalar Lebesgue spaces

Let `T : Lᵖ(μ) → L^q(ν)` be a bounded operator between scalar Lebesgue spaces and let `X` be a
Banach space. Write `φ ⊗ x` for the class of `s ↦ φ(s) x`. We say that `T` *has a tensor
extension* to `X` (`ContinuousLinearMap.HasTensorExtension`) if some bounded operator
`T_X : Lᵖ(μ; X) → L^q(ν; X)` satisfies `T_X (φ ⊗ x) = (T φ) ⊗ x` for all `φ` and `x`. When
`p < ∞` the elementary tensors span a dense subspace of `Lᵖ(μ; X)`, so such an operator is unique.
`ContinuousLinearMap.tensorExtension` is this extension when it exists, and zero otherwise.

General properties of the extension:

* `ContinuousLinearMap.HasTensorExtension.tensorExtension_toSpanSingleton_compLp`: the tensor
  identity `T_X (φ ⊗ x) = (T φ) ⊗ x`, and
  `ContinuousLinearMap.HasTensorExtension.eq_tensorExtension_iff`: uniqueness for `p < ∞`.
* `ContinuousLinearMap.HasTensorExtension.compLpL_comp_tensorExtension`: naturality in the fibre,
  for bounded operators `X → Y` acting pointwise.
* `ContinuousLinearMap.HasTensorExtension.tensorExtension_comp`: functoriality in the operator.
* `ContinuousLinearMap.HasTensorExtension.norm_le_norm_tensorExtension`: `‖T‖ ≤ ‖T_X‖` for a
  nonzero fibre.
* `ContinuousLinearMap.HasTensorExtension.tensorExtension_mem_linftySigma`: at `q = ∞`, if `T`
  takes values in the classes supported on a σ-finite set (`TauCeti.linftySigma`), so does `T_X`.

The main result concerns positive operators over `𝕜 = ℝ` or `ℂ`: operators sending almost
everywhere nonnegative real classes to such classes. For `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and every
Banach space `X`, a positive `T` has a tensor extension to `X`
(`ContinuousLinearMap.hasTensorExtension_of_ae_nonneg`). It is dominated pointwise by `T`
(`ContinuousLinearMap.ae_norm_tensorExtension_le_of_ae_nonneg`): if `F ∈ Lᵖ(μ)` satisfies
`‖f(s)‖ ≤ F(s)` almost everywhere, then `‖T_X f(t)‖ ≤ (T F)(t)` almost everywhere, in the order
of `RCLike` (`open scoped ComplexOrder`). Hence `‖T_X‖ ≤ ‖T‖`, with equality for a nonzero fibre
(`ContinuousLinearMap.norm_tensorExtension_of_ae_nonneg`).

## Implementation notes

The extension is built on the algebraic tensor product `Lᵖ(μ) ⊗ X`, which maps onto the span of
the elementary tensors in `Lᵖ(μ; X)`. For a positive `T` the pointwise domination is first proved
on finite sums of elementary tensors. A finite sum `g = ∑ (T φᵢ) ⊗ xᵢ` is almost everywhere
separably valued, so countably many real functionals of norm at most one recover its norm
(`TopologicalSpace.IsSeparable.exists_countable_dual_norming`). Each such functional `ψ`, extended
to a `𝕜`-linear functional `φ` with real part `ψ`, satisfies `φ ∘ g = T (φ ∘ f)` for
`f = ∑ φᵢ ⊗ xᵢ`, and positivity bounds the real part of `T (φ ∘ f)` by `T ‖f‖`. This gives the
norm bound needed to extend by continuity (`LinearMap.extendOfBound`), and the domination passes
to all of `Lᵖ(μ; X)` because real `L^q` is order closed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (extension of positive operators).
-/

public section

noncomputable section

open MeasureTheory TauCeti RCLike
open scoped ENNReal TensorProduct ComplexOrder

namespace ContinuousLinearMap

section Field

variable {𝕜 S R X Y : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (X) in
/-- A bounded operator `T : Lᵖ(μ) → L^q(ν)` between scalar Lebesgue spaces *has a tensor
extension* to `X` if some bounded operator `Lᵖ(μ; X) → L^q(ν; X)` sends the class of `s ↦ φ(s) x`
to the class of `t ↦ (T φ)(t) x`, for all `φ` and `x`. -/
def HasTensorExtension (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Prop :=
  ∃ U : Lp X p μ →L[𝕜] Lp X q ν, ∀ (φ : Lp 𝕜 p μ) (x : X),
    U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)

variable (X) in
/-- The extension `T_X : Lᵖ(μ; X) → L^q(ν; X)` of a bounded operator `T : Lᵖ(μ) → L^q(ν)`,
sending the class of `s ↦ φ(s) x` to the class of `t ↦ (T φ)(t) x`, when `T` has a tensor
extension to `X`, and zero otherwise. For `p < ∞` it is the unique such bounded operator
(`ContinuousLinearMap.HasTensorExtension.eq_tensorExtension_iff`). -/
def tensorExtension (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Lp X p μ →L[𝕜] Lp X q ν :=
  open Classical in if h : T.HasTensorExtension X then h.choose else 0

/-- Without a tensor extension, `ContinuousLinearMap.tensorExtension` is zero. -/
theorem tensorExtension_of_not_hasTensorExtension {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : ¬T.HasTensorExtension X) : T.tensorExtension X = 0 := by
  simp [tensorExtension, h]

/-- **The tensor identity.** The extension sends the class of `s ↦ φ(s) x` to the class of
`t ↦ (T φ)(t) x`. -/
theorem HasTensorExtension.tensorExtension_toSpanSingleton_compLp
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (h : T.HasTensorExtension X) (φ : Lp 𝕜 p μ) (x : X) :
    T.tensorExtension X ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) := by
  simp only [tensorExtension, h, dite_true]
  exact h.choose_spec φ x

/-- An operator has a tensor extension exactly when `ContinuousLinearMap.tensorExtension`
satisfies the tensor identity. -/
theorem hasTensorExtension_iff {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} :
    T.HasTensorExtension X ↔ ∀ (φ : Lp 𝕜 p μ) (x : X),
      T.tensorExtension X ((toSpanSingleton 𝕜 x).compLp φ) =
        (toSpanSingleton 𝕜 x).compLp (T φ) :=
  ⟨fun h ↦ h.tensorExtension_toSpanSingleton_compLp, fun h ↦ ⟨_, h⟩⟩

/-- The extension sends the indicator class `𝟙_A x` to the class of `t ↦ (T 𝟙_A)(t) x`. -/
theorem HasTensorExtension.tensorExtension_indicatorConstLp {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension X) {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X) :
    T.tensorExtension X (indicatorConstLp p hA hμA x) =
      (toSpanSingleton 𝕜 x).compLp (T (indicatorConstLp p hA hμA (1 : 𝕜))) := by
  rw [← h.tensorExtension_toSpanSingleton_compLp, compLp_indicatorConstLp, toSpanSingleton_apply,
    one_smul]

/-- **Uniqueness.** For `p < ∞`, a bounded operator satisfying the tensor identity is the
extension. -/
theorem eq_tensorExtension_of_forall (hp : p ≠ ∞) {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    {U : Lp X p μ →L[𝕜] Lp X q ν}
    (hU : ∀ (φ : Lp 𝕜 p μ) (x : X),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)) :
    U = T.tensorExtension X := by
  have h : T.HasTensorExtension X := ⟨U, hU⟩
  refine ext_indicatorConstLp hp fun A hA hμA x ↦ ?_
  rw [h.tensorExtension_indicatorConstLp, ← hU, compLp_indicatorConstLp, toSpanSingleton_apply,
    one_smul]

/-- For `p < ∞`, a bounded operator `U : Lᵖ(μ; X) → L^q(ν; X)` is the extension of `T` exactly
when it sends the class of `s ↦ φ(s) x` to the class of `t ↦ (T φ)(t) x` for all `φ` and `x`. -/
theorem HasTensorExtension.eq_tensorExtension_iff (hp : p ≠ ∞) {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension X) (U : Lp X p μ →L[𝕜] Lp X q ν) :
    U = T.tensorExtension X ↔ ∀ (φ : Lp 𝕜 p μ) (x : X),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) :=
  ⟨fun hU ↦ hU ▸ h.tensorExtension_toSpanSingleton_compLp, eq_tensorExtension_of_forall hp⟩

/-- **Naturality in the fibre.** For `p < ∞`, extending `T` commutes with every bounded operator
`L : X → Y` acting pointwise. -/
theorem HasTensorExtension.compLpL_comp_tensorExtension (hp : p ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (hX : T.HasTensorExtension X) (hY : T.HasTensorExtension Y)
    (L : X →L[𝕜] Y) :
    L.compLpL q ν ∘L T.tensorExtension X = T.tensorExtension Y ∘L L.compLpL p μ := by
  refine ext_indicatorConstLp hp fun A hA hμA x ↦ ?_
  simp only [comp_apply, compLpL_apply, compLp_indicatorConstLp,
    hX.tensorExtension_indicatorConstLp, hY.tensorExtension_indicatorConstLp, compLp_compLp,
    comp_toSpanSingleton]

variable (X) in
/-- The identity of `Lᵖ(μ)` has a tensor extension, the identity of `Lᵖ(μ; X)`. -/
theorem hasTensorExtension_id : (ContinuousLinearMap.id 𝕜 (Lp 𝕜 p μ)).HasTensorExtension X :=
  ⟨.id 𝕜 _, fun _ _ ↦ rfl⟩

variable (X) in
/-- For `p < ∞`, the extension of the identity of `Lᵖ(μ)` is the identity of `Lᵖ(μ; X)`. -/
@[simp]
theorem tensorExtension_id (hp : p ≠ ∞) :
    (ContinuousLinearMap.id 𝕜 (Lp 𝕜 p μ)).tensorExtension X = ContinuousLinearMap.id 𝕜 _ :=
  (eq_tensorExtension_of_forall hp fun _ _ ↦ rfl).symm

section Comp

variable {S' : Type*} [MeasurableSpace S'] {μ' : Measure S'} {p' : ℝ≥0∞} [Fact (1 ≤ p')]
  {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {T₁ : Lp 𝕜 p' μ' →L[𝕜] Lp 𝕜 p μ}

/-- A composite of operators with tensor extensions has a tensor extension. -/
theorem HasTensorExtension.comp (h : T.HasTensorExtension X) (h₁ : T₁.HasTensorExtension X) :
    (T ∘L T₁).HasTensorExtension X :=
  ⟨T.tensorExtension X ∘L T₁.tensorExtension X, fun φ x ↦ by
    rw [comp_apply, h₁.tensorExtension_toSpanSingleton_compLp,
      h.tensorExtension_toSpanSingleton_compLp, comp_apply]⟩

/-- **Functoriality.** For `p' < ∞`, the extension of a composite `T ∘ T₁` is the composite of
the extensions. -/
theorem HasTensorExtension.tensorExtension_comp (hp' : p' ≠ ∞) (h : T.HasTensorExtension X)
    (h₁ : T₁.HasTensorExtension X) :
    (T ∘L T₁).tensorExtension X = T.tensorExtension X ∘L T₁.tensorExtension X :=
  (eq_tensorExtension_of_forall hp' fun φ x ↦ by
    rw [comp_apply, h₁.tensorExtension_toSpanSingleton_compLp,
      h.tensorExtension_toSpanSingleton_compLp, comp_apply]).symm

end Comp

/-- At `q = ∞` and `p < ∞`, if `T` takes values in the classes supported on a σ-finite set, then
so does its extension. -/
theorem HasTensorExtension.tensorExtension_mem_linftySigma (hp : p ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 ∞ ν} (h : T.HasTensorExtension X)
    (hT : ∀ φ, T φ ∈ linftySigma 𝕜 𝕜 ν) (f : Lp X p μ) :
    T.tensorExtension X f ∈ linftySigma 𝕜 X ν := by
  refine Lp.induction hp (fun f ↦ T.tensorExtension X f ∈ linftySigma 𝕜 X ν)
    (fun x A hA hμA ↦ ?_) (fun f g _ _ _ hf hg ↦ ?_)
    (isClosed_linftySigma.preimage (T.tensorExtension X).continuous) f
  · rw [Lp.simpleFunc.coe_indicatorConst, h.tensorExtension_indicatorConstLp]
    exact (toSpanSingleton 𝕜 x).compLp_mem_linftySigma (hT _)
  · rw [map_add]
    exact add_mem hf hg

variable (𝕜 X p μ) in
/-- The map sending `φ ⊗ x` in the algebraic tensor product to the class of `s ↦ φ(s) x`. -/
private def tensorToLp : Lp 𝕜 p μ ⊗[𝕜] X →ₗ[𝕜] Lp X p μ :=
  TensorProduct.lift <| LinearMap.mk₂ 𝕜 (fun φ x ↦ (toSpanSingleton 𝕜 x).compLp φ)
    (fun φ ψ x ↦ compLp_add _ φ ψ) (fun c φ x ↦ by simp)
    (fun φ x y ↦ by rw [toSpanSingleton_add, add_compLp])
    (fun c φ x ↦ by rw [toSpanSingleton_smul, smul_compLp])

omit [Fact (1 ≤ p)] in
private theorem tensorToLp_tmul (φ : Lp 𝕜 p μ) (x : X) :
    tensorToLp 𝕜 X μ p (φ ⊗ₜ x) = (toSpanSingleton 𝕜 x).compLp φ := by
  simp [tensorToLp]

private theorem denseRange_tensorToLp (hp : p ≠ ∞) : DenseRange (tensorToLp 𝕜 X μ p) := by
  have hle : Submodule.span 𝕜 {f : Lp X p μ | ∃ (φ : Lp 𝕜 p μ) (x : X),
      (toSpanSingleton 𝕜 x).compLp φ = f} ≤ LinearMap.range (tensorToLp 𝕜 X μ p) :=
    Submodule.span_le.2 fun _ ⟨φ, x, hf⟩ ↦ ⟨φ ⊗ₜ x, (tensorToLp_tmul φ x).trans hf⟩
  have h := Submodule.topologicalClosure_mono hle
  rw [Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top hp, top_le_iff] at h
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact h

/-- On finite sums of elementary tensors the extension acts termwise. -/
private theorem HasTensorExtension.tensorExtension_tensorToLp {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension X) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    T.tensorExtension X (tensorToLp 𝕜 X μ p t) =
      tensorToLp 𝕜 X ν q ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) := by
  have : (T.tensorExtension X : Lp X p μ →ₗ[𝕜] Lp X q ν) ∘ₗ tensorToLp 𝕜 X μ p =
      tensorToLp 𝕜 X ν q ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X :=
    TensorProduct.ext' fun φ x ↦ by
      simp [tensorToLp_tmul, h.tensorExtension_toSpanSingleton_compLp]
  exact LinearMap.congr_fun this t

end Field

section RCLike

variable {𝕜 S R X : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- For a nonzero fibre, the extension has norm at least `‖T‖`. -/
theorem HasTensorExtension.norm_le_norm_tensorExtension [Nontrivial X]
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (h : T.HasTensorExtension X) :
    ‖T‖ ≤ ‖T.tensorExtension X‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  set x : X := (‖y‖⁻¹ : 𝕜) • y
  have hx : Isometry (toSpanSingleton 𝕜 x) :=
    AddMonoidHomClass.isometry_of_norm _ fun c ↦ by
      rw [toSpanSingleton_apply, norm_smul, norm_smul_inv_norm hy, mul_one]
  refine opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
  rw [← norm_compLp_of_isometry hx (T φ), ← h.tensorExtension_toSpanSingleton_compLp,
    ← norm_compLp_of_isometry hx φ]
  exact le_opNorm _ _

omit [NormedSpace 𝕜 X] in
private theorem lipschitzWith_ofReal_norm : LipschitzWith 1 (fun x : X ↦ (‖x‖ : 𝕜)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, ← ofReal_sub, norm_ofReal, NNReal.coe_one, one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y

variable (𝕜) in
/-- The class of `s ↦ ‖f(s)‖` in scalar `Lᵖ`. -/
private def normLp (f : Lp X p μ) : Lp 𝕜 p μ :=
  (lipschitzWith_ofReal_norm (𝕜 := 𝕜)).compLp (by simp) f

omit [NormedSpace 𝕜 X] [Fact (1 ≤ p)] in
variable (𝕜) in
private theorem coeFn_normLp (f : Lp X p μ) : ∀ᵐ s ∂μ, normLp 𝕜 f s = (‖f s‖ : 𝕜) :=
  (lipschitzWith_ofReal_norm (𝕜 := 𝕜)).coeFn_compLp (by simp) f

omit [NormedSpace 𝕜 X] in
private theorem continuous_normLp : Continuous (normLp 𝕜 : Lp X p μ → Lp 𝕜 p μ) :=
  (lipschitzWith_ofReal_norm (𝕜 := 𝕜)).continuous_compLp (by simp)

omit [NormedSpace 𝕜 X] [Fact (1 ≤ p)] in
private theorem norm_normLp_le (f : Lp X p μ) : ‖normLp 𝕜 f‖ ≤ ‖f‖ :=
  ((lipschitzWith_ofReal_norm (𝕜 := 𝕜)).norm_compLp_le (by simp) f).trans_eq (by simp)

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}

/-- A positive operator is monotone for the almost everywhere order of `RCLike`. -/
private theorem ae_le_of_ae_nonneg (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t)
    {φ ψ : Lp 𝕜 p μ} (h : ∀ᵐ s ∂μ, φ s ≤ ψ s) : ∀ᵐ t ∂ν, T φ t ≤ T ψ t := by
  have hd := hT (ψ - φ) (by
    filter_upwards [h, Lp.coeFn_sub ψ φ] with s hs hs'
    rw [hs', Pi.sub_apply, sub_nonneg]
    exact hs)
  rw [map_sub] at hd
  filter_upwards [hd, Lp.coeFn_sub (T ψ) (T φ)] with t ht ht'
  rwa [ht', Pi.sub_apply, sub_nonneg] at ht

/-- A positive operator bounds the real part of `T h` by `T F` whenever `|h| ≤ F`. -/
private theorem ae_abs_re_le_of_ae_nonneg
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t)
    {h F : Lp 𝕜 p μ} (hF : ∀ᵐ s ∂μ, (‖h s‖ : 𝕜) ≤ F s) :
    ∀ᵐ t ∂ν, |re (T h t)| ≤ re (T F t) := by
  -- Split `h = a + I b` into real classes `a`, `b`, each squeezed between `-F` and `F`.
  set a := ((ofRealCLM : ℝ →L[ℝ] 𝕜).comp reCLM).compLp h
  set b := ((ofRealCLM : ℝ →L[ℝ] 𝕜).comp imCLM).compLp h
  have ha := ((ofRealCLM : ℝ →L[ℝ] 𝕜).comp reCLM).coeFn_compLp h
  have hb := ((ofRealCLM : ℝ →L[ℝ] 𝕜).comp imCLM).coeFn_compLp h
  have hab : h = a + (I : 𝕜) • b := by
    refine Lp.ext ?_
    filter_upwards [ha, hb, Lp.coeFn_add a ((I : 𝕜) • b), Lp.coeFn_smul (I : 𝕜) b]
      with s hs₁ hs₂ hs₃ hs₄
    rw [hs₃, Pi.add_apply, hs₄, Pi.smul_apply, hs₁, hs₂, smul_eq_mul, mul_comm]
    exact (re_add_im (h s)).symm
  have hle (c : Lp 𝕜 p μ) (r : 𝕜 → ℝ) (hr : ∀ z, |r z| ≤ ‖z‖)
      (hc : ∀ᵐ s ∂μ, c s = (r (h s) : 𝕜)) : ∀ᵐ t ∂ν, T c t ≤ T F t :=
    ae_le_of_ae_nonneg hT (by
      filter_upwards [hc, hF] with s hs hs'
      rw [hs]
      exact (ofReal_le_ofReal.2 ((le_abs_self _).trans (hr _))).trans hs')
  have hnegc (c : Lp 𝕜 p μ) (r : 𝕜 → ℝ) (hc : ∀ᵐ s ∂μ, c s = (r (h s) : 𝕜)) :
      ∀ᵐ s ∂μ, (-c) s = ((-r (h s) : ℝ) : 𝕜) := by
    filter_upwards [hc, Lp.coeFn_neg c] with s hs hs'
    rw [hs', Pi.neg_apply, hs, ofReal_neg]
  have h₁ := hle a _ abs_re_le_norm ha
  have h₂ := hle (-a) (fun z ↦ -re z) (fun z ↦ (abs_neg _).trans_le (abs_re_le_norm z))
    (hnegc a _ ha)
  have h₃ := hle b _ abs_im_le_norm hb
  have hF₀ : ∀ᵐ t ∂ν, 0 ≤ T F t := hT F (by
    filter_upwards [hF] with s hs
    exact (ofReal_nonneg.2 (norm_nonneg _)).trans hs)
  have hTh : T h = T a + (I : 𝕜) • T b := by rw [hab, map_add, map_smul]
  filter_upwards [h₁, h₂, h₃, hF₀, Lp.coeFn_add (T a) ((I : 𝕜) • T b),
    Lp.coeFn_smul (I : 𝕜) (T b), Lp.coeFn_neg (T a)] with t h₁ h₂ h₃ hF₀ hadd hsmul hneg
  rw [map_neg, hneg, Pi.neg_apply] at h₂
  rw [hTh, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  rw [le_iff_re_im] at h₁ h₂ h₃ hF₀
  simp only [map_zero, map_neg] at h₂ hF₀
  rw [map_add, mul_re, I_re, zero_mul, zero_sub, h₃.2, ← hF₀.2, mul_zero, neg_zero, add_zero]
  exact abs_le.2 ⟨by linarith [h₂.1], h₁.1⟩

/-- On finite sums of elementary tensors `f`, the termwise action of a positive operator is
dominated pointwise by `T ‖f‖`. -/
private theorem ae_norm_tensorToLp_rTensor_le
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    ∀ᵐ r ∂ν, ‖tensorToLp 𝕜 X ν q ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) r‖ ≤
      re (T (normLp 𝕜 (tensorToLp 𝕜 X μ p t)) r) := by
  set f := tensorToLp 𝕜 X μ p t
  set g := tensorToLp 𝕜 X ν q ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t)
  -- Scalar tests commute with the termwise action.
  have key (φ : StrongDual 𝕜 X) : φ.compLp g = T (φ.compLp f) := by
    have : (φ.compLpL q ν : Lp X q ν →ₗ[𝕜] Lp 𝕜 q ν) ∘ₗ tensorToLp 𝕜 X ν q ∘ₗ
        (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X =
        (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν) ∘ₗ (φ.compLpL p μ : Lp X p μ →ₗ[𝕜] Lp 𝕜 p μ) ∘ₗ
          tensorToLp 𝕜 X μ p :=
      TensorProduct.ext' fun ψ x ↦ by
        simp [tensorToLp_tmul]
    exact LinearMap.congr_fun this t
  -- Countably many real functionals recover the norm on an a.e. range of `g`.
  obtain ⟨K, hK, hgK⟩ := (Lp.aestronglyMeasurable g).isSeparable_ae_range
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨D, hDc, hD₁, hDn⟩ := hK.exists_countable_dual_norming (𝕜 := ℝ)
  have hψ : ∀ ψ ∈ D, ∀ᵐ r ∂ν, ‖ψ (g r)‖ ≤ re (T (normLp 𝕜 f) r) := by
    intro ψ hψ
    set φ : StrongDual 𝕜 X := ψ.extendRCLike
    have hφ : ‖φ‖ ≤ 1 := (StrongDual.norm_extendRCLike ψ).trans_le (hD₁ ψ hψ)
    have hre := ae_abs_re_le_of_ae_nonneg hT (h := φ.compLp f) (F := normLp 𝕜 f) (by
      filter_upwards [φ.coeFn_compLp f, coeFn_normLp 𝕜 f] with s hs hs'
      rw [hs, hs', ofReal_le_ofReal]
      exact (φ.le_of_opNorm_le hφ (f s)).trans_eq (one_mul _))
    rw [← key] at hre
    filter_upwards [hre, φ.coeFn_compLp g] with r hr hr'
    rwa [hr', StrongDual.re_extendRCLike_apply, ← Real.norm_eq_abs] at hr
  filter_upwards [hgK, (ae_ball_iff hDc).2 hψ] with r hr hr'
  exact (hDn _ hr).2 fun _ ⟨ψ, hψ, hψr⟩ ↦ hψr ▸ hr' ψ hψ

omit [NormedSpace 𝕜 X] in
/-- A positive operator sends the class of `s ↦ ‖f(s)‖` to an almost everywhere nonnegative
class. -/
private theorem ae_nonneg_normLp
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t) (f : Lp X p μ) :
    ∀ᵐ t ∂ν, 0 ≤ T (normLp 𝕜 f) t :=
  hT _ (by
    filter_upwards [coeFn_normLp 𝕜 f] with s hs
    rw [hs]
    exact ofReal_nonneg.2 (norm_nonneg _))

omit [NormedSpace 𝕜 X] in
/-- A pointwise bound by `re (T ‖f‖)` gives the norm bound `‖T‖ ‖f‖`. -/
private theorem norm_le_of_ae_norm_le_re {u : Lp X q ν} {f : Lp X p μ}
    (hu : ∀ᵐ r ∂ν, ‖u r‖ ≤ re (T (normLp 𝕜 f) r)) : ‖u‖ ≤ ‖T‖ * ‖f‖ :=
  calc ‖u‖ ≤ ‖T (normLp 𝕜 f)‖ :=
        Lp.norm_le_norm_of_ae_le (by
          filter_upwards [hu] with r hr
          exact hr.trans (re_le_norm _))
    _ ≤ ‖T‖ * ‖normLp 𝕜 f‖ := le_opNorm _ _
    _ ≤ ‖T‖ * ‖f‖ := by gcongr; exact norm_normLp_le f

variable (X) in
/-- **Positive operators extend to Bochner spaces.** For `p < ∞`, an operator `T : Lᵖ(μ) → L^q(ν)`
sending almost everywhere nonnegative classes to almost everywhere nonnegative classes has a tensor
extension to every Banach space `X`. -/
theorem hasTensorExtension_of_ae_nonneg [CompleteSpace X] (hp : p ≠ ∞)
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t) :
    T.HasTensorExtension X := by
  have hL (t : Lp 𝕜 p μ ⊗[𝕜] X) :
      ‖(tensorToLp 𝕜 X ν q ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X) t‖ ≤
        ‖T‖ * ‖tensorToLp 𝕜 X μ p t‖ := by
    rw [LinearMap.comp_apply]
    exact norm_le_of_ae_norm_le_re (ae_norm_tensorToLp_rTensor_le hT t)
  let U : Lp X p μ →L[𝕜] Lp X q ν :=
    (tensorToLp 𝕜 X ν q ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X).extendOfBound
      (tensorToLp 𝕜 X μ p) ‖T‖ hL
  have hU (t : Lp 𝕜 p μ ⊗[𝕜] X) : U (tensorToLp 𝕜 X μ p t) =
      tensorToLp 𝕜 X ν q ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) :=
    LinearMap.extendOfBound_apply _ _ _ hL (denseRange_tensorToLp hp) t
  refine ⟨U, fun φ x ↦ ?_⟩
  simpa only [LinearMap.rTensor_tmul, tensorToLp_tmul, coe_coe] using hU (φ ⊗ₜ x)

/-- The extension of a positive operator is dominated by `T ‖f‖`, with real parts. -/
private theorem ae_norm_tensorExtension_le_re (hp : p ≠ ∞)
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t) (f : Lp X p μ) :
    ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ re (T (normLp 𝕜 f) t) := by
  by_cases h : T.HasTensorExtension X
  swap
  · -- Without an extension, `T_X f = 0`.
    have h0 : T.tensorExtension X f = 0 := by
      rw [tensorExtension_of_not_hasTensorExtension h, zero_apply]
    filter_upwards [ae_nonneg_normLp hT f, Lp.coeFn_zero X q ν] with t ht ht0
    rw [h0, ht0, Pi.zero_apply, norm_zero]
    exact (nonneg_iff.1 ht).1
  -- Compare the two sides in real `L^q`, which is order closed.
  set N := (lipschitzWith_one_norm (E := X)).compLp (p := q) (μ := ν) norm_zero
  have hmem (f : Lp X p μ) : N (T.tensorExtension X f) ≤ Lp.reCLM 𝕜 q ν (T (normLp 𝕜 f)) ↔
      ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ re (T (normLp 𝕜 f) t) := by
    rw [← Lp.coeFn_le]
    refine Filter.eventually_congr ?_
    filter_upwards [(lipschitzWith_one_norm (E := X)).coeFn_compLp (p := q) (μ := ν) norm_zero
      (T.tensorExtension X f), Lp.coeFn_reCLM (T (normLp 𝕜 f))] with t ht ht'
    rw [ht, ht', Function.comp_apply]
  have hclosed : IsClosed {f : Lp X p μ |
      N (T.tensorExtension X f) ≤ Lp.reCLM 𝕜 q ν (T (normLp 𝕜 f))} :=
    isClosed_le
      (((lipschitzWith_one_norm (E := X)).continuous_compLp norm_zero).comp
        (T.tensorExtension X).continuous)
      ((Lp.reCLM 𝕜 q ν).continuous.comp (T.continuous.comp continuous_normLp))
  refine (hmem f).1 <| (denseRange_tensorToLp (𝕜 := 𝕜) hp).induction_on f hclosed fun t ↦ ?_
  rw [hmem, h.tensorExtension_tensorToLp]
  exact ae_norm_tensorToLp_rTensor_le hT t

/-- **Pointwise domination.** For `p < ∞`, the extension of a positive operator `T` satisfies
`‖T_X f(t)‖ ≤ (T F)(t)` almost everywhere whenever `‖f(s)‖ ≤ F(s)` almost everywhere, in the
order of `RCLike`. In particular this holds for `F` the class of `s ↦ ‖f(s)‖`. -/
theorem ae_norm_tensorExtension_le_of_ae_nonneg (hp : p ≠ ∞)
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t) {f : Lp X p μ}
    {F : Lp 𝕜 p μ} (hF : ∀ᵐ s ∂μ, (‖f s‖ : 𝕜) ≤ F s) :
    ∀ᵐ t ∂ν, (‖T.tensorExtension X f t‖ : 𝕜) ≤ T F t := by
  have hle := ae_le_of_ae_nonneg hT (φ := normLp 𝕜 f) (ψ := F) (by
    filter_upwards [coeFn_normLp 𝕜 f, hF] with s hs hs'
    rwa [hs])
  filter_upwards [ae_norm_tensorExtension_le_re hp hT f, hle, ae_nonneg_normLp hT f]
    with t ht hle hnonneg
  refine le_trans ?_ hle
  rw [le_iff_re_im] at hnonneg ⊢
  rw [ofReal_re, ofReal_im, ← hnonneg.2, map_zero]
  exact ⟨ht, rfl⟩

/-- For `p < ∞`, the extension of a positive operator has norm at most `‖T‖`. -/
theorem norm_tensorExtension_le_of_ae_nonneg (hp : p ≠ ∞)
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t) :
    ‖T.tensorExtension X‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun f ↦
    norm_le_of_ae_norm_le_re (ae_norm_tensorExtension_le_re hp hT f)

/-- **The extension is isometric.** For `p < ∞` and a nonzero fibre, the extension of a positive
operator `T` has norm `‖T‖`. -/
theorem norm_tensorExtension_of_ae_nonneg [Nontrivial X] [CompleteSpace X] (hp : p ≠ ∞)
    (hT : ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t) :
    ‖T.tensorExtension X‖ = ‖T‖ :=
  le_antisymm (norm_tensorExtension_le_of_ae_nonneg hp hT)
    (hasTensorExtension_of_ae_nonneg X hp hT).norm_le_norm_tensorExtension

end RCLike

end ContinuousLinearMap
