/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
public import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport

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
* `MeasureTheory.Lp.tensorToLp`: the map from the algebraic tensor product `Lᵖ(μ) ⊗ X` onto the
  span of the elementary tensors, dense for `p < ∞` (`MeasureTheory.Lp.denseRange_tensorToLp`).
  On it the extension acts termwise
  (`ContinuousLinearMap.HasTensorExtension.tensorExtension_tensorToLp`).

The main results hold over `𝕜 = ℝ` or `ℂ`, for `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and every Banach space
`X`. Positivity of an operator (`ContinuousLinearMap.IsPositiveOnLp`) means that it sends almost
everywhere nonnegative real classes to such classes, in the order of `RCLike`
(`open scoped ComplexOrder`).

* **Positive majorants.** Let `D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` be a positive real operator with
  `|T φ| ≤ D |φ|` almost everywhere for every `φ`. Then `T` has a tensor extension to `X`
  (`ContinuousLinearMap.hasTensorExtension_of_ae_norm_le`), dominated pointwise by `D`: if
  `‖f(s)‖ ≤ F(s)` almost everywhere, then `‖T_X f(t)‖ ≤ (D F)(t)` almost everywhere
  (`ContinuousLinearMap.ae_norm_tensorExtension_le_of_ae_norm_le`). Hence `‖T_X‖ ≤ ‖D‖`
  (`ContinuousLinearMap.norm_tensorExtension_le_of_ae_norm_le`). At `q = ∞`, if `D` takes values
  in `TauCeti.linftySigma`, so does `T_X`
  (`ContinuousLinearMap.tensorExtension_mem_linftySigma_of_ae_norm_le`).
* **Positive operators.** A positive `T` is monotone
  (`ContinuousLinearMap.IsPositiveOnLp.ae_le_of_ae_le`) and satisfies `|T h| ≤ re (T F)` whenever
  `|h| ≤ F` (`ContinuousLinearMap.IsPositiveOnLp.ae_norm_le_re_of_ae_norm_le`), so `g ↦ re (T g)`
  is a positive majorant of `T`. Hence `T` has a tensor extension to `X`
  (`ContinuousLinearMap.IsPositiveOnLp.hasTensorExtension`), dominated pointwise by `T`
  (`ContinuousLinearMap.IsPositiveOnLp.ae_norm_tensorExtension_le`), and `‖T_X‖ = ‖T‖` for a
  nonzero fibre (`ContinuousLinearMap.IsPositiveOnLp.norm_tensorExtension`).

## Implementation notes

The extension is built on the algebraic tensor product `Lᵖ(μ) ⊗ X`, which maps onto the span of
the elementary tensors in `Lᵖ(μ; X)`. For an operator `T` with a positive majorant `D` the
pointwise domination is first proved on finite sums of elementary tensors. A finite sum
`g = ∑ (T φᵢ) ⊗ xᵢ` is almost everywhere separably valued, so it is enough to bound the real
parts of its scalar tests of norm at most one: countably many real functionals recover its norm
(`TopologicalSpace.IsSeparable.exists_countable_dual_norming`), and each is the real part of a
`𝕜`-linear functional of the same norm. Each scalar test `l` satisfies `l ∘ g = T (l ∘ f)` for
`f = ∑ φᵢ ⊗ xᵢ`, and `|T (l ∘ f)| ≤ D |l ∘ f| ≤ D ‖f‖`. This gives the norm bound needed to
extend by continuity (`LinearMap.extendOfBound`), and the domination passes
to all of `Lᵖ(μ; X)` because real `L^q` is order closed. The same reduction to real parts of scalar
tests on the scalar field shows that a positive operator is majorized by its real part.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (extension of positive operators).
-/

public section

noncomputable section

open MeasureTheory TauCeti RCLike
open scoped ENNReal TensorProduct ComplexOrder

namespace MeasureTheory.Lp

section TensorToLp

open ContinuousLinearMap

variable (𝕜 : Type*) {S : Type*} (X : Type*) [NontriviallyNormedField 𝕜] [MeasurableSpace S]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ≥0∞) (μ : Measure S)

/-- The linear map from the algebraic tensor product `Lᵖ(μ) ⊗ X` to `Lᵖ(μ; X)` sending `φ ⊗ x`
to the class of `s ↦ φ(s) x`. Its range is the span of the elementary tensors, which is dense for
`p < ∞` (`MeasureTheory.Lp.denseRange_tensorToLp`). -/
def tensorToLp : Lp 𝕜 p μ ⊗[𝕜] X →ₗ[𝕜] Lp X p μ :=
  TensorProduct.lift ((lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip.compLpₗ₂ p μ).flip

variable {𝕜 X p μ}

/-- `MeasureTheory.Lp.tensorToLp` sends `φ ⊗ x` to the class of `s ↦ φ(s) x`. -/
@[simp]
theorem tensorToLp_tmul (φ : Lp 𝕜 p μ) (x : X) :
    tensorToLp 𝕜 X p μ (φ ⊗ₜ x) = (toSpanSingleton 𝕜 x).compLp φ := by
  simp [tensorToLp]

/-- For `p < ∞`, finite sums of elementary tensors are dense in `Lᵖ(μ; X)`. -/
theorem denseRange_tensorToLp [Fact (1 ≤ p)] (hp : p ≠ ∞) : DenseRange (tensorToLp 𝕜 X p μ) := by
  have hle : Submodule.span 𝕜 {f : Lp X p μ | ∃ (φ : Lp 𝕜 p μ) (x : X),
      (toSpanSingleton 𝕜 x).compLp φ = f} ≤ LinearMap.range (tensorToLp 𝕜 X p μ) :=
    Submodule.span_le.2 fun _ ⟨φ, x, hf⟩ ↦ ⟨φ ⊗ₜ x, (tensorToLp_tmul φ x).trans hf⟩
  have h := Submodule.topologicalClosure_mono hle
  rw [Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top hp, top_le_iff] at h
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact h

end TensorToLp

end MeasureTheory.Lp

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

/-- A bounded operator satisfying the tensor identity witnesses a tensor extension. -/
theorem HasTensorExtension.intro {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (U : Lp X p μ →L[𝕜] Lp X q ν)
    (hU : ∀ (φ : Lp 𝕜 p μ) (x : X),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)) :
    T.HasTensorExtension X :=
  ⟨U, hU⟩

variable (X) in
/-- The extension `T_X : Lᵖ(μ; X) → L^q(ν; X)` of a bounded operator `T : Lᵖ(μ) → L^q(ν)`,
sending the class of `s ↦ φ(s) x` to the class of `t ↦ (T φ)(t) x`, when `T` has a tensor
extension to `X`, and zero otherwise. For `p < ∞` it is the unique such bounded operator
(`ContinuousLinearMap.HasTensorExtension.eq_tensorExtension_iff`). -/
def tensorExtension (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Lp X p μ →L[𝕜] Lp X q ν :=
  open Classical in if h : T.HasTensorExtension X then h.choose else 0

/-- Without a tensor extension, `ContinuousLinearMap.tensorExtension` is zero. -/
@[simp]
theorem tensorExtension_zero_of_not_hasTensorExtension {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : ¬T.HasTensorExtension X) : T.tensorExtension X = 0 := by
  simp [tensorExtension, h]

/-- **The tensor identity.** The extension sends the class of `s ↦ φ(s) x` to the class of
`t ↦ (T φ)(t) x`. -/
@[simp]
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
  ⟨fun h ↦ h.tensorExtension_toSpanSingleton_compLp, HasTensorExtension.intro _⟩

/-- The extension sends the indicator class `𝟙_A x` to the class of `t ↦ (T 𝟙_A)(t) x`. -/
@[simp]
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
  have h : T.HasTensorExtension X := .intro U hU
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
  .intro (.id 𝕜 _) fun _ _ ↦ rfl

variable (X) in
/-- For `p < ∞`, the extension of the identity of `Lᵖ(μ)` is the identity of `Lᵖ(μ; X)`. -/
@[simp]
theorem tensorExtension_id (hp : p ≠ ∞) :
    (ContinuousLinearMap.id 𝕜 (Lp 𝕜 p μ)).tensorExtension X = ContinuousLinearMap.id 𝕜 _ :=
  (eq_tensorExtension_of_forall hp fun _ _ ↦ rfl).symm

section Comp

variable {S' : Type*} [MeasurableSpace S'] {μ' : Measure S'} {p' : ℝ≥0∞} [Fact (1 ≤ p')]
  {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {T₁ : Lp 𝕜 p' μ' →L[𝕜] Lp 𝕜 p μ}

/-- The composite of the extensions satisfies the tensor identity of the composite. -/
private theorem HasTensorExtension.comp_tensorExtension_toSpanSingleton_compLp
    (h : T.HasTensorExtension X) (h₁ : T₁.HasTensorExtension X) (φ : Lp 𝕜 p' μ') (x : X) :
    (T.tensorExtension X ∘L T₁.tensorExtension X) ((toSpanSingleton 𝕜 x).compLp φ) =
      (toSpanSingleton 𝕜 x).compLp ((T ∘L T₁) φ) := by
  rw [comp_apply, h₁.tensorExtension_toSpanSingleton_compLp,
    h.tensorExtension_toSpanSingleton_compLp, comp_apply]

/-- A composite of operators with tensor extensions has a tensor extension. -/
theorem HasTensorExtension.comp (h : T.HasTensorExtension X) (h₁ : T₁.HasTensorExtension X) :
    (T ∘L T₁).HasTensorExtension X :=
  .intro _ (h.comp_tensorExtension_toSpanSingleton_compLp h₁)

/-- **Functoriality.** For `p' < ∞`, the extension of a composite `T ∘ T₁` is the composite of
the extensions. -/
theorem HasTensorExtension.tensorExtension_comp (hp' : p' ≠ ∞) (h : T.HasTensorExtension X)
    (h₁ : T₁.HasTensorExtension X) :
    (T ∘L T₁).tensorExtension X = T.tensorExtension X ∘L T₁.tensorExtension X :=
  (eq_tensorExtension_of_forall hp' (h.comp_tensorExtension_toSpanSingleton_compLp h₁)).symm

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

/-- On finite sums of elementary tensors the extension acts termwise: it sends the image of
`t ∈ Lᵖ(μ) ⊗ X` to the image of `(T ⊗ id) t ∈ L^q(ν) ⊗ X`. -/
@[simp]
theorem HasTensorExtension.tensorExtension_tensorToLp {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension X) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    T.tensorExtension X (Lp.tensorToLp 𝕜 X p μ t) =
      Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) := by
  have : (T.tensorExtension X : Lp X p μ →ₗ[𝕜] Lp X q ν) ∘ₗ Lp.tensorToLp 𝕜 X p μ =
      Lp.tensorToLp 𝕜 X q ν ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X :=
    TensorProduct.ext' fun φ x ↦ by
      simp [h.tensorExtension_toSpanSingleton_compLp]
  exact LinearMap.congr_fun this t

/-- For a nonzero fibre, the extension has norm at least `‖T‖`. -/
theorem HasTensorExtension.norm_le_norm_tensorExtension [Nontrivial X]
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (h : T.HasTensorExtension X) :
    ‖T‖ ≤ ‖T.tensorExtension X‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  refine opNorm_le_bound _ (norm_nonneg _) fun φ ↦ le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hy)
  rw [← Lp.norm_toSpanSingleton_compLp, ← h.tensorExtension_toSpanSingleton_compLp, mul_assoc,
    ← Lp.norm_toSpanSingleton_compLp]
  exact le_opNorm _ _

end Field

section RCLike

variable {𝕜 S R X : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A bounded operator `T : Lᵖ(μ) → L^q(ν)` between scalar Lebesgue spaces is *positive* if it
sends almost everywhere nonnegative classes to almost everywhere nonnegative classes. The order is
that of `RCLike` (`open scoped ComplexOrder`), in which a scalar is nonnegative exactly when it is
a nonnegative real number. -/
def IsPositiveOnLp (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Prop :=
  ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}

/-- An operator is positive exactly when it sends almost everywhere nonnegative classes to almost
everywhere nonnegative classes. -/
theorem isPositiveOnLp_iff :
    T.IsPositiveOnLp ↔ ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t :=
  Iff.rfl

/-- A positive operator sends an almost everywhere nonnegative class to an almost everywhere
nonnegative class. -/
theorem IsPositiveOnLp.ae_nonneg (hT : T.IsPositiveOnLp) {φ : Lp 𝕜 p μ}
    (hφ : ∀ᵐ s ∂μ, 0 ≤ φ s) : ∀ᵐ t ∂ν, 0 ≤ T φ t :=
  hT φ hφ

/-- A positive operator is monotone for the almost everywhere order of `RCLike`. -/
theorem IsPositiveOnLp.ae_le_of_ae_le (hT : T.IsPositiveOnLp) {φ ψ : Lp 𝕜 p μ}
    (h : ∀ᵐ s ∂μ, φ s ≤ ψ s) : ∀ᵐ t ∂ν, T φ t ≤ T ψ t :=
  (Lp.coeFn_le _ _).2 <| (monotone_iff_map_nonneg T).2
    (fun a ha ↦ (Lp.coeFn_nonneg _).1 <| hT.ae_nonneg <| (Lp.coeFn_nonneg a).2 ha)
    ((Lp.coeFn_le _ _).1 h)

/-- A positive operator bounds the real part of `T h` by `T F` whenever `|h| ≤ F`. -/
theorem IsPositiveOnLp.ae_abs_re_le_of_ae_norm_le (hT : T.IsPositiveOnLp) {h F : Lp 𝕜 p μ}
    (hF : ∀ᵐ s ∂μ, (‖h s‖ : 𝕜) ≤ F s) : ∀ᵐ t ∂ν, |re (T h t)| ≤ re (T F t) := by
  -- Split `h = a + I b` into real classes `a`, `b`, each squeezed between `-F` and `F`.
  set a := Lp.ofRealLI 𝕜 p μ (Lp.reCLM 𝕜 p μ h)
  set b := Lp.ofRealLI 𝕜 p μ (Lp.imCLM 𝕜 p μ h)
  have ha : ∀ᵐ s ∂μ, a s = (re (h s) : 𝕜) := by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := 𝕜) (Lp.reCLM 𝕜 p μ h), Lp.coeFn_reCLM h]
      with s hs hs'
    rw [hs, hs']
  have hb : ∀ᵐ s ∂μ, b s = (im (h s) : 𝕜) := by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := 𝕜) (Lp.imCLM 𝕜 p μ h), Lp.coeFn_imCLM h]
      with s hs hs'
    rw [hs, hs']
  have hle (c : Lp 𝕜 p μ) (r : 𝕜 → ℝ) (hr : ∀ z, |r z| ≤ ‖z‖)
      (hc : ∀ᵐ s ∂μ, c s = (r (h s) : 𝕜)) : ∀ᵐ t ∂ν, T c t ≤ T F t :=
    hT.ae_le_of_ae_le (by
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
  have hF₀ : ∀ᵐ t ∂ν, 0 ≤ T F t := hT.ae_nonneg (by
    filter_upwards [hF] with s hs
    exact (ofReal_nonneg.2 (norm_nonneg _)).trans hs)
  have hTh : T h = T a + (I : 𝕜) • T b := by
    rw [← Lp.ofRealLI_reCLM_add_I_smul_imCLM h, map_add, map_smul]
  filter_upwards [h₁, h₂, h₃, hF₀, Lp.coeFn_add (T a) ((I : 𝕜) • T b),
    Lp.coeFn_smul (I : 𝕜) (T b), Lp.coeFn_neg (T a)] with t h₁ h₂ h₃ hF₀ hadd hsmul hneg
  rw [map_neg, hneg, Pi.neg_apply] at h₂
  rw [le_iff_re_im] at h₁ h₂ h₃ hF₀
  simp only [map_zero, map_neg] at h₂ hF₀
  -- The imaginary part of `T b` vanishes, so `re (T h) = re (T a)`.
  have him : im (T b t) = 0 := h₃.2.trans hF₀.2.symm
  have hre : re (T h t) = re (T a t) := by
    rw [hTh, hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    simp [him]
  rw [hre]
  exact abs_le.2 ⟨by linarith [h₂.1], h₁.1⟩

/-- If the real part of every scalar test `l ∘ g` with `‖l‖ ≤ 1` is bounded by `b` almost
everywhere, then so is `‖g‖`. Since `g` is almost everywhere separably valued, countably many
tests suffice to recover its norm. -/
private theorem ae_norm_le_of_forall_ae_abs_re_le {g : R → X} {b : R → ℝ}
    (hg : AEStronglyMeasurable g ν)
    (h : ∀ l : StrongDual 𝕜 X, ‖l‖ ≤ 1 → ∀ᵐ t ∂ν, |re (l (g t))| ≤ b t) :
    ∀ᵐ t ∂ν, ‖g t‖ ≤ b t := by
  obtain ⟨K, hK, hgK⟩ := hg.isSeparable_ae_range
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have := IsScalarTower.restrictScalars ℝ 𝕜 X
  -- A real functional `ψ` is the real part of its `𝕜`-linear extension, of the same norm.
  obtain ⟨C, hCc, hC₁, hCn⟩ := hK.exists_countable_dual_norming (𝕜 := ℝ)
  have hC : ∀ ψ ∈ C, ∀ᵐ t ∂ν, ‖ψ (g t)‖ ≤ b t := fun ψ hψ ↦ by
    filter_upwards [h ψ.extendRCLike ((StrongDual.norm_extendRCLike ψ).trans_le (hC₁ ψ hψ))]
      with t ht
    rwa [StrongDual.re_extendRCLike_apply, ← Real.norm_eq_abs] at ht
  filter_upwards [hgK, (ae_ball_iff hCc).2 hC] with t ht ht'
  exact (hCn _ ht).2 fun _ ⟨ψ, hψ, hψt⟩ ↦ hψt ▸ ht' ψ hψ

/-- **Positive operators dominate their action on moduli.** If `T` is positive and `|h| ≤ F`,
then `|T h| ≤ re (T F)` almost everywhere. -/
theorem IsPositiveOnLp.ae_norm_le_re_of_ae_norm_le (hT : T.IsPositiveOnLp) {h F : Lp 𝕜 p μ}
    (hF : ∀ᵐ s ∂μ, (‖h s‖ : 𝕜) ≤ F s) : ∀ᵐ t ∂ν, ‖T h t‖ ≤ re (T F t) := by
  -- A functional `l` on `𝕜` of norm at most one is multiplication by `c = l 1`, with `‖c‖ ≤ 1`,
  -- and `T` commutes with multiplication by `c`.
  refine ae_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜) (Lp.aestronglyMeasurable _) fun l hl ↦ ?_
  have hc : ‖l 1‖ ≤ 1 := by simpa using l.le_of_opNorm_le hl 1
  have hlz (z : 𝕜) : l z = l 1 * z := by simpa [mul_comm] using map_smul l z 1
  have hre := hT.ae_abs_re_le_of_ae_norm_le (h := l 1 • h) (F := F) (by
    filter_upwards [Lp.coeFn_smul (l 1) h, hF] with s hs hs'
    rw [hs, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (ofReal_le_ofReal.2 (mul_le_of_le_one_left (norm_nonneg _) hc)).trans hs')
  filter_upwards [hre, Lp.coeFn_smul (l 1) (T h)] with t ht ht'
  calc |re (l (T h t))| = |re (T (l 1 • h) t)| := by simp [hlz (T h t), ht']
    _ ≤ re (T F t) := ht

section Majorant

/-! ### Operators with a positive majorant -/

variable {D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν}

/-- On finite sums of elementary tensors `f`, the termwise action of an operator `T` with
`|T φ| ≤ D |φ|` is dominated pointwise by `D ‖f‖`, for a positive real operator `D`. -/
private theorem ae_norm_tensorToLp_rTensor_le (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    ∀ᵐ r ∂ν, ‖Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) r‖ ≤
      D (Lp.normLp (Lp.tensorToLp 𝕜 X p μ t)) r := by
  set f := Lp.tensorToLp 𝕜 X p μ t
  set g := Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t)
  -- Scalar tests commute with the termwise action.
  have key (l : StrongDual 𝕜 X) : l.compLp g = T (l.compLp f) := by
    have : (l.compLpL q ν : Lp X q ν →ₗ[𝕜] Lp 𝕜 q ν) ∘ₗ Lp.tensorToLp 𝕜 X q ν ∘ₗ
        (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X =
        (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν) ∘ₗ (l.compLpL p μ : Lp X p μ →ₗ[𝕜] Lp 𝕜 p μ) ∘ₗ
          Lp.tensorToLp 𝕜 X p μ :=
      TensorProduct.ext' fun ψ x ↦ by simp
    exact LinearMap.congr_fun this t
  -- Functionals of norm at most one recover the norm of `g`.
  refine ae_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜) (Lp.aestronglyMeasurable g) fun l hl ↦ ?_
  -- `‖l ∘ f‖ ≤ ‖f‖` pointwise, and the positive operator `D` is monotone.
  have hmono := hD.ae_le_of_ae_le (φ := Lp.normLp (l.compLp f)) (ψ := Lp.normLp f) (by
    filter_upwards [Lp.coeFn_normLp (l.compLp f), Lp.coeFn_normLp f, l.coeFn_compLp f]
      with s h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    exact (l.le_of_opNorm_le hl (f s)).trans_eq (one_mul _))
  filter_upwards [hTD (l.compLp f), hmono, l.coeFn_compLp g] with r hr hm hg
  rw [← key, hg] at hr
  exact (abs_re_le_norm _).trans (hr.trans hm)

omit [NormedSpace 𝕜 X] in
/-- A pointwise bound by `D ‖f‖` gives the norm bound `‖D‖ ‖f‖`. -/
private theorem norm_le_of_ae_norm_le {u : Lp X q ν} {f : Lp X p μ}
    (hu : ∀ᵐ r ∂ν, ‖u r‖ ≤ D (Lp.normLp f) r) : ‖u‖ ≤ ‖D‖ * ‖f‖ :=
  calc ‖u‖ ≤ ‖D (Lp.normLp f)‖ :=
        Lp.norm_le_norm_of_ae_le (by
          filter_upwards [hu] with r hr
          exact hr.trans (Real.le_norm_self _))
    _ ≤ ‖D‖ * ‖Lp.normLp f‖ := le_opNorm _ _
    _ = ‖D‖ * ‖f‖ := by rw [Lp.norm_normLp]

variable (X) in
/-- **Operators with a positive majorant extend to Bochner spaces.** For `p < ∞`, if a positive
real operator `D : Lᵖ(μ; ℝ) → L^q(ν; ℝ)` satisfies `|T φ| ≤ D |φ|` almost everywhere for every
`φ`, then `T : Lᵖ(μ) → L^q(ν)` has a tensor extension to every Banach space `X`. -/
theorem hasTensorExtension_of_ae_norm_le [CompleteSpace X] (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) : T.HasTensorExtension X := by
  have hL (t : Lp 𝕜 p μ ⊗[𝕜] X) :
      ‖(Lp.tensorToLp 𝕜 X q ν ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X) t‖ ≤
        ‖D‖ * ‖Lp.tensorToLp 𝕜 X p μ t‖ := by
    rw [LinearMap.comp_apply]
    exact norm_le_of_ae_norm_le (ae_norm_tensorToLp_rTensor_le hD hTD t)
  let U : Lp X p μ →L[𝕜] Lp X q ν :=
    (Lp.tensorToLp 𝕜 X q ν ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X).extendOfBound
      (Lp.tensorToLp 𝕜 X p μ) ‖D‖ hL
  have hU (t : Lp 𝕜 p μ ⊗[𝕜] X) : U (Lp.tensorToLp 𝕜 X p μ t) =
      Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) :=
    LinearMap.extendOfBound_apply _ _ _ hL (Lp.denseRange_tensorToLp hp) t
  refine .intro U fun φ x ↦ ?_
  simpa only [LinearMap.rTensor_tmul, Lp.tensorToLp_tmul, coe_coe] using hU (φ ⊗ₜ x)

/-- The extension of an operator with a positive majorant `D` is dominated by `D ‖f‖`. -/
private theorem ae_norm_tensorExtension_le_normLp (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) (f : Lp X p μ) :
    ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ D (Lp.normLp f) t := by
  by_cases h : T.HasTensorExtension X
  swap
  · -- Without an extension, `T_X f = 0`.
    have h0 : T.tensorExtension X f = 0 := by
      rw [tensorExtension_zero_of_not_hasTensorExtension h, zero_apply]
    filter_upwards [hD.ae_nonneg ((Lp.coeFn_nonneg _).2 (Lp.normLp_nonneg f)),
      Lp.coeFn_zero X q ν] with t ht ht0
    rwa [h0, ht0, Pi.zero_apply, norm_zero]
  -- Compare the two sides in real `L^q`, which is order closed.
  have hmem (f : Lp X p μ) : Lp.normLp (T.tensorExtension X f) ≤ D (Lp.normLp f) ↔
      ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ D (Lp.normLp f) t := by
    rw [← Lp.coeFn_le]
    refine Filter.eventually_congr ?_
    filter_upwards [Lp.coeFn_normLp (T.tensorExtension X f)] with t ht
    rw [ht]
  have hclosed : IsClosed {f : Lp X p μ | Lp.normLp (T.tensorExtension X f) ≤ D (Lp.normLp f)} :=
    isClosed_le (Lp.continuous_normLp.comp (T.tensorExtension X).continuous)
      (D.continuous.comp Lp.continuous_normLp)
  refine (hmem f).1 <| (Lp.denseRange_tensorToLp (𝕜 := 𝕜) hp).induction_on f hclosed fun t ↦ ?_
  rw [hmem, h.tensorExtension_tensorToLp]
  exact ae_norm_tensorToLp_rTensor_le hD hTD t

/-- **Pointwise domination by a positive majorant.** For `p < ∞`, if a positive real operator `D`
satisfies `|T φ| ≤ D |φ|` almost everywhere, then the extension of `T` satisfies
`‖T_X f(t)‖ ≤ (D F)(t)` almost everywhere whenever `‖f(s)‖ ≤ F(s)` almost everywhere. -/
theorem ae_norm_tensorExtension_le_of_ae_norm_le (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) {f : Lp X p μ}
    {F : Lp ℝ p μ} (hF : ∀ᵐ s ∂μ, ‖f s‖ ≤ F s) :
    ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ D F t := by
  have hle := hD.ae_le_of_ae_le (φ := Lp.normLp f) (ψ := F) (by
    filter_upwards [Lp.coeFn_normLp f, hF] with s hs hs'
    rwa [hs])
  filter_upwards [ae_norm_tensorExtension_le_normLp hp hD hTD f, hle] with t ht hle
  exact ht.trans hle

/-- For `p < ∞`, the extension of an operator with a positive majorant `D` has norm at most
`‖D‖`. -/
theorem norm_tensorExtension_le_of_ae_norm_le (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) :
    ‖T.tensorExtension X‖ ≤ ‖D‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun f ↦
    norm_le_of_ae_norm_le (ae_norm_tensorExtension_le_normLp hp hD hTD f)

/-- At `q = ∞` and `p < ∞`, if a positive majorant of `T` takes values in the classes supported
on a σ-finite set (`TauCeti.linftySigma`), then so does the extension of `T`. -/
theorem tensorExtension_mem_linftySigma_of_ae_norm_le (hp : p ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 ∞ ν} {D : Lp ℝ p μ →L[ℝ] Lp ℝ ∞ ν} (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t)
    (hDσ : ∀ g, D g ∈ linftySigma ℝ ℝ ν) (f : Lp X p μ) :
    T.tensorExtension X f ∈ linftySigma 𝕜 X ν := by
  refine mem_linftySigma_iff.2 <| AEFinStronglyMeasurable.mono
    (mem_linftySigma_iff.1 (hDσ (Lp.normLp f))) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [ae_norm_tensorExtension_le_normLp hp hD hTD f] with t ht
  exact ht.trans (Real.le_norm_self _)

end Majorant

/-! ### Positive operators -/

/-- The real operator `g ↦ re (T g)` on real classes: a positive majorant of `T` when `T` is
positive. -/
private def reRestrict (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Lp ℝ p μ →L[ℝ] Lp ℝ q ν :=
  Lp.reCLM 𝕜 q ν ∘L T.restrictScalars ℝ ∘L (Lp.ofRealLI 𝕜 p μ).toContinuousLinearMap

private theorem coeFn_reRestrict (g : Lp ℝ p μ) :
    reRestrict T g =ᵐ[ν] fun t ↦ re (T (Lp.ofRealLI 𝕜 p μ g) t) :=
  Lp.coeFn_reCLM _

private theorem norm_reRestrict_le : ‖reRestrict T‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun g ↦
    calc ‖reRestrict T g‖ ≤ ‖T (Lp.ofRealLI 𝕜 p μ g)‖ :=
          Lp.norm_le_norm_of_ae_le (by
            filter_upwards [coeFn_reRestrict (T := T) g] with t ht
            rw [ht, Real.norm_eq_abs]
            exact abs_re_le_norm _)
      _ ≤ ‖T‖ * ‖g‖ := (le_opNorm _ _).trans_eq (by rw [LinearIsometry.norm_map])

private theorem IsPositiveOnLp.isPositiveOnLp_reRestrict (hT : T.IsPositiveOnLp) :
    (reRestrict T).IsPositiveOnLp := fun g hg ↦ by
  filter_upwards [coeFn_reRestrict (T := T) g, hT.ae_nonneg (φ := Lp.ofRealLI 𝕜 p μ g) (by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := 𝕜) g, hg] with s hs hs'
    rw [hs]
    exact ofReal_nonneg.2 hs')] with t ht ht'
  rw [ht]
  exact (nonneg_iff.1 ht').1

private theorem IsPositiveOnLp.ae_norm_le_reRestrict (hT : T.IsPositiveOnLp) (φ : Lp 𝕜 p μ) :
    ∀ᵐ t ∂ν, ‖T φ t‖ ≤ reRestrict T (Lp.normLp φ) t := by
  filter_upwards [hT.ae_norm_le_re_of_ae_norm_le (Lp.coeFn_ofRealLI_normLp φ).symm.le,
    coeFn_reRestrict (T := T) (Lp.normLp φ)] with t ht ht'
  rwa [ht']

variable (X) in
/-- **Positive operators extend to Bochner spaces.** For `p < ∞`, a positive operator
`T : Lᵖ(μ) → L^q(ν)` has a tensor extension to every Banach space `X`. -/
theorem IsPositiveOnLp.hasTensorExtension [CompleteSpace X] (hp : p ≠ ∞)
    (hT : T.IsPositiveOnLp) : T.HasTensorExtension X :=
  hasTensorExtension_of_ae_norm_le X hp hT.isPositiveOnLp_reRestrict hT.ae_norm_le_reRestrict

omit [NormedSpace 𝕜 X] in
/-- A positive operator sends the class of `s ↦ ‖f(s)‖` to an almost everywhere nonnegative
class. -/
private theorem ae_nonneg_ofRealLI_normLp (hT : T.IsPositiveOnLp) (f : Lp X p μ) :
    ∀ᵐ t ∂ν, 0 ≤ T (Lp.ofRealLI 𝕜 p μ (Lp.normLp f)) t :=
  hT.ae_nonneg (by
    filter_upwards [Lp.coeFn_ofRealLI_normLp (𝕜 := 𝕜) f] with s hs
    rw [hs]
    exact ofReal_nonneg.2 (norm_nonneg _))

/-- **Pointwise domination.** For `p < ∞`, the extension of a positive operator `T` satisfies
`‖T_X f(t)‖ ≤ (T F)(t)` almost everywhere whenever `‖f(s)‖ ≤ F(s)` almost everywhere, in the
order of `RCLike`. In particular this holds for `F` the class of `s ↦ ‖f(s)‖`. -/
theorem IsPositiveOnLp.ae_norm_tensorExtension_le (hp : p ≠ ∞) (hT : T.IsPositiveOnLp)
    {f : Lp X p μ} {F : Lp 𝕜 p μ} (hF : ∀ᵐ s ∂μ, (‖f s‖ : 𝕜) ≤ F s) :
    ∀ᵐ t ∂ν, (‖T.tensorExtension X f t‖ : 𝕜) ≤ T F t := by
  have hle := hT.ae_le_of_ae_le (φ := Lp.ofRealLI 𝕜 p μ (Lp.normLp f)) (ψ := F) (by
    filter_upwards [Lp.coeFn_ofRealLI_normLp (𝕜 := 𝕜) f, hF] with s hs hs'
    rwa [hs])
  filter_upwards [ae_norm_tensorExtension_le_normLp hp hT.isPositiveOnLp_reRestrict
      hT.ae_norm_le_reRestrict f, coeFn_reRestrict (T := T) (Lp.normLp f), hle,
    ae_nonneg_ofRealLI_normLp hT f] with t ht hre hle hnonneg
  rw [hre] at ht
  refine le_trans ?_ hle
  rw [le_iff_re_im] at hnonneg ⊢
  rw [ofReal_re, ofReal_im, ← hnonneg.2, map_zero]
  exact ⟨ht, rfl⟩

/-- For `p < ∞`, the extension of a positive operator has norm at most `‖T‖`. -/
theorem IsPositiveOnLp.norm_tensorExtension_le (hp : p ≠ ∞) (hT : T.IsPositiveOnLp) :
    ‖T.tensorExtension X‖ ≤ ‖T‖ :=
  (norm_tensorExtension_le_of_ae_norm_le hp hT.isPositiveOnLp_reRestrict
    hT.ae_norm_le_reRestrict).trans norm_reRestrict_le

/-- **The extension is isometric.** For `p < ∞` and a nonzero fibre, the extension of a positive
operator `T` has norm `‖T‖`. -/
theorem IsPositiveOnLp.norm_tensorExtension [Nontrivial X] [CompleteSpace X] (hp : p ≠ ∞)
    (hT : T.IsPositiveOnLp) : ‖T.tensorExtension X‖ = ‖T‖ :=
  le_antisymm (hT.norm_tensorExtension_le hp)
    (hT.hasTensorExtension X hp).norm_le_norm_tensorExtension

end RCLike

end ContinuousLinearMap
