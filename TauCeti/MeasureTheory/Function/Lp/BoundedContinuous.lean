/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.Function.Lp.One
public import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

/-!
# Bounded continuous functions in `L∞`

Every bounded continuous function is essentially bounded, for any measure. Mathlib's
`BoundedContinuousFunction.toLp` sends bounded continuous functions to `Lp E p μ` only for a
finite measure; for `p = ∞` no finiteness is needed, and `BoundedContinuousFunction.toLpTop`
is the corresponding continuous linear map `(α →ᵇ E) →L[𝕜] Lp E ∞ μ`, of norm at most one.

When `μ` is positive on nonempty open sets, the essential supremum of a continuous function is
its supremum, so `toLpTop` preserves norms and is injective. For real-valued functions it is
monotone, an order embedding when `μ` is positive on open sets, and sends the constant
function one to the constant class `1`. This is the comparison between
supremum and essential-supremum norms used, for instance, to compare means on bounded
uniformly continuous functions on a locally compact group with means on Haar `L∞`.

On a discrete space `toLpTop` is onto for every measure: truncate a representative off its
almost-everywhere bound. If `μ` also charges every point, the only null set is empty, so
`toLpTop` is isometric and identifies bounded functions with `L∞` as normed spaces and, for
real values, as ordered spaces. For instance, `L∞` of a counting measure, or of a Haar measure
on a discrete group, consists of all bounded functions.

Composing `toLpTop` with Hölder's product `L∞ × Lᵖ → Lᵖ` makes multiplication of `Lᵖ` by bounded
continuous scalar functions a bounded bilinear map, again for every measure
(`BoundedContinuousFunction.mulLpL`), and so is the pointwise application of bounded continuous
operator-valued functions (`BoundedContinuousFunction.operatorMulLpL`).

## Main definitions

* `BoundedContinuousFunction.toLpTop μ 𝕜`: the class of a bounded continuous function in
  `Lp E ∞ μ`, as a continuous linear map.
* `BoundedContinuousFunction.toLpTopLinearIsometryEquiv μ 𝕜`: on a discrete space, for a
  measure charging every point, `toLpTop` as a linear isometry equivalence.
* `BoundedContinuousFunction.mulLpL μ p`: multiplication `(F, f) ↦ F • f` of `Lᵖ(μ, E)` by bounded
  continuous scalar functions, as a continuous bilinear map.
* `BoundedContinuousFunction.operatorMulLpL μ p`: pointwise application `(F, f) ↦ (x ↦ F x (f x))`
  of bounded continuous operator-valued functions to `Lᵖ(μ, E)`, as a continuous bilinear map.

## Main results

* `BoundedContinuousFunction.coeFn_toLpTop`: the class of `f` is almost everywhere `f`.
* `BoundedContinuousFunction.toLp_top_eq_toLpTop`: for a finite measure it agrees with
  `BoundedContinuousFunction.toLp`.
* `BoundedContinuousFunction.norm_toLpTop_le`: `‖[f]‖ ≤ ‖f‖` for every measure.
* `BoundedContinuousFunction.norm_toLpTop`: `‖[f]‖ = ‖f‖` when `μ` is positive on open sets.
* `BoundedContinuousFunction.toLpTop_le_toLpTop_iff`: for such `μ`, the map is an order
  embedding on real-valued functions.
* `BoundedContinuousFunction.toLpTop_surjective`: on a discrete space, every class in `L∞` is the
  class of a bounded function.
* `BoundedContinuousFunction.toLpTop_one`: the constant function one goes to the constant one.
* `BoundedContinuousFunction.coeFn_mulLpL`: `mulLpL μ p F f` is almost everywhere `F • f`.
* `BoundedContinuousFunction.coeFn_operatorMulLpL`: `operatorMulLpL μ p F f` is almost everywhere
  `x ↦ F x (f x)`.
* `BoundedContinuousFunction.lintegral_indicator_smul_rpow_le`: the bound
  `∫ ‖S.indicator (ψ • u)‖ₑ ^ q ≤ ‖ψ‖₊ ^ q ∫_S ‖u‖ₑ ^ q` on the mass of a cut-off product.
* `ContinuousMap.norm_toLp_top`: on a compact finite-measure space whose measure is positive on
  open sets, `‖ContinuousMap.toLp ∞ μ 𝕜 f‖ = ‖f‖`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {α E : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup E] [SecondCountableTopologyEither α E] (μ : Measure α)

/-- The almost-everywhere class of a bounded continuous function lies in `L∞`, whatever the
measure. -/
theorem mem_Lp_top (f : α →ᵇ E) : f.toContinuousMap.toAEEqFun μ ∈ Lp E ∞ μ := by
  rw [Lp.mem_Lp_iff_memLp]
  exact (memLp_top f).ae_eq (f.toContinuousMap.coeFn_toAEEqFun μ).symm

private theorem norm_toAEEqFun_le (f : α →ᵇ E) :
    ‖(⟨f.toContinuousMap.toAEEqFun μ, mem_Lp_top μ f⟩ : Lp E ∞ μ)‖ ≤ ‖f‖ := by
  refine Lp.norm_le_of_ae_bound_top (norm_nonneg f) ?_
  filter_upwards [f.toContinuousMap.coeFn_toAEEqFun μ] with x hx
  exact hx ▸ f.norm_coe_le_norm x

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The class in `L∞` of a bounded continuous function, as a continuous linear map. Unlike
`BoundedContinuousFunction.toLp`, no finiteness of the measure is required. -/
def toLpTop : (α →ᵇ E) →L[𝕜] Lp E ∞ μ :=
  LinearMap.mkContinuous
    (LinearMap.codRestrict (Lp.LpSubmodule 𝕜 E ∞ μ)
      ((ContinuousMap.toAEEqFunLinearMap μ).comp (toContinuousMapLinearMap α E 𝕜))
      (mem_Lp_top μ))
    1 fun f => (one_mul ‖f‖).symm ▸ norm_toAEEqFun_le μ f

variable {𝕜}

/-- The class of `f` in `L∞` is almost everywhere equal to `f`. -/
theorem coeFn_toLpTop (f : α →ᵇ E) : toLpTop μ 𝕜 f =ᵐ[μ] f :=
  f.toContinuousMap.coeFn_toAEEqFun μ

/-- For a finite measure, `toLpTop` is Mathlib's `BoundedContinuousFunction.toLp` with
exponent `∞`. -/
theorem toLp_top_eq_toLpTop [IsFiniteMeasure μ] :
    (toLp ∞ μ 𝕜 : (α →ᵇ E) →L[𝕜] Lp E ∞ μ) = toLpTop μ 𝕜 :=
  ContinuousLinearMap.ext fun f => Lp.ext ((coeFn_toLp ∞ μ 𝕜 f).trans (coeFn_toLpTop μ f).symm)

/-- The essential supremum norm of a bounded continuous function is at most its supremum norm. -/
theorem norm_toLpTop_le (f : α →ᵇ E) : ‖toLpTop μ 𝕜 f‖ ≤ ‖f‖ :=
  norm_toAEEqFun_le μ f

/-- The constant function one goes to the constant class one in `L∞`. -/
@[simp]
theorem toLpTop_one [One E] : toLpTop μ 𝕜 (1 : α →ᵇ E) = 1 :=
  Lp.ext ((coeFn_toLpTop μ 1).trans Lp.coeFn_one.symm)

variable [μ.IsOpenPosMeasure]

/-- If `μ` is positive on nonempty open sets, the essential supremum norm of a bounded continuous
function is its supremum norm. -/
@[simp]
theorem norm_toLpTop (f : α →ᵇ E) : ‖toLpTop μ 𝕜 f‖ = ‖f‖ := by
  exact (norm_toLpTop_le μ f).antisymm ((norm_le (norm_nonneg _)).2
    fun _ ↦ Lp.norm_le_norm_top_of_ae_eq_of_continuousAt (coeFn_toLpTop μ f)
      f.continuous.continuousAt)

/-- If `μ` is positive on nonempty open sets, a bounded continuous function is determined by its
class in `L∞`. -/
theorem toLpTop_injective : Function.Injective (toLpTop μ 𝕜 : (α →ᵇ E) →L[𝕜] Lp E ∞ μ) :=
  fun f g h => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_toLpTop μ (𝕜 := 𝕜), map_sub, h, sub_self,
      norm_zero]

section Discrete

variable [DiscreteTopology α]

omit [μ.IsOpenPosMeasure] in
/-- On a discrete space, every class in `L∞` is the class of a bounded function. -/
theorem toLpTop_surjective :
    Function.Surjective (toLpTop μ 𝕜 : (α →ᵇ E) →L[𝕜] Lp E ∞ μ) := by
  intro φ
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖φ x‖ ≤ C := ⟨_, ae_le_lpNorm_exponent_top (Lp.memLp φ)⟩
  have hψ : ∀ x, ‖(if ‖φ x‖ ≤ C then φ x else 0)‖ ≤ max C 0 := fun x => by
    split_ifs with hx
    · exact hx.trans (le_max_left _ _)
    · simp
  refine ⟨ofNormedAddCommGroupDiscrete (fun x => if ‖φ x‖ ≤ C then φ x else 0) _ hψ,
    Lp.ext ((coeFn_toLpTop μ _).trans ?_)⟩
  filter_upwards [hC] with x hx
  simp [hx]

variable (𝕜) in
/-- On a discrete space, if `μ` charges every point, taking classes identifies bounded functions
with `L∞`, isometrically. -/
def toLpTopLinearIsometryEquiv : (α →ᵇ E) ≃ₗᵢ[𝕜] Lp E ∞ μ :=
  LinearIsometryEquiv.ofSurjective ⟨(toLpTop μ 𝕜).toLinearMap, norm_toLpTop μ⟩
    (toLpTop_surjective μ)

@[simp]
theorem coe_toLpTopLinearIsometryEquiv :
    ⇑(toLpTopLinearIsometryEquiv μ 𝕜 : (α →ᵇ E) ≃ₗᵢ[𝕜] Lp E ∞ μ) = toLpTop μ 𝕜 :=
  (rfl)

@[simp]
theorem toLpTop_toLpTopLinearIsometryEquiv_symm (φ : Lp E ∞ μ) :
    toLpTop μ 𝕜 ((toLpTopLinearIsometryEquiv μ 𝕜).symm φ) = φ :=
  (toLpTopLinearIsometryEquiv μ 𝕜).apply_symm_apply φ

/-- The bounded function representing a class in `L∞` is its coercion to a function. -/
@[simp]
theorem coe_toLpTopLinearIsometryEquiv_symm (φ : Lp E ∞ μ) :
    ⇑((toLpTopLinearIsometryEquiv μ 𝕜).symm φ) = ⇑φ := by
  have h := coeFn_toLpTop μ (𝕜 := 𝕜) ((toLpTopLinearIsometryEquiv μ 𝕜).symm φ)
  rw [toLpTop_toLpTopLinearIsometryEquiv_symm, Filter.EventuallyEq,
    ae_eq_top_of_discreteTopology, eventually_top] at h
  exact funext fun x => (h x).symm

@[simp]
theorem toLpTopLinearIsometryEquiv_symm_toLpTop (f : α →ᵇ E) :
    (toLpTopLinearIsometryEquiv μ 𝕜).symm (toLpTop μ 𝕜 f) = f :=
  (toLpTopLinearIsometryEquiv μ 𝕜).symm_apply_apply f

end Discrete

end BoundedContinuousFunction

namespace BoundedContinuousFunction

/-! ### Multiplication of `Lᵖ` by bounded continuous functions -/

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [NontriviallyNormedField 𝕜] [SecondCountableTopologyEither α 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Multiplication of `Lᵖ(μ, E)` by bounded continuous scalar functions, as a continuous bilinear
map: Hölder's product `L∞ × Lᵖ → Lᵖ` (`ContinuousLinearMap.holderL`) applied to the class of the
multiplier in `L∞`. No finiteness of the measure is needed. -/
def mulLpL : (α →ᵇ 𝕜) →L[𝕜] Lp E p μ →L[𝕜] Lp E p μ :=
  ((ContinuousLinearMap.lsmul 𝕜 𝕜).holderL μ ∞ p p).comp (toLpTop μ 𝕜)

/-- `mulLpL μ p F f` is almost everywhere the pointwise product `F • f`. -/
theorem coeFn_mulLpL (F : α →ᵇ 𝕜) (f : Lp E p μ) :
    mulLpL μ p F f =ᵐ[μ] fun x ↦ F x • f x := by
  filter_upwards [(ContinuousLinearMap.lsmul 𝕜 𝕜).coeFn_holder (r := p) (toLpTop μ 𝕜 F) f,
    coeFn_toLpTop μ (𝕜 := 𝕜) F] with x h₁ h₂
  rw [mulLpL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply, h₁, h₂,
    ContinuousLinearMap.lsmul_apply]

section Operator

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SecondCountableTopologyEither α (E →L[𝕜] E')]

omit [SecondCountableTopologyEither α 𝕜] in
/-- Pointwise application of bounded continuous operator-valued functions to `Lᵖ(μ, E)`, as a
continuous bilinear map: Hölder's product `L∞ × Lᵖ → Lᵖ` applied to the class of the multiplier in
`L∞`. It is linear and continuous in the multiplier and allows `p = ∞`. For a single multiplier
that need not be strongly measurable, and `p < ∞`, see `BoundedContinuousFunction.mulLp`. -/
def operatorMulLpL : (α →ᵇ (E →L[𝕜] E')) →L[𝕜] Lp E p μ →L[𝕜] Lp E' p μ :=
  ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E')).holderL μ ∞ p p).comp (toLpTop μ 𝕜)

omit [SecondCountableTopologyEither α 𝕜] in
/-- `operatorMulLpL μ p F f` is almost everywhere the pointwise application `x ↦ F x (f x)`. -/
theorem coeFn_operatorMulLpL (F : α →ᵇ (E →L[𝕜] E')) (f : Lp E p μ) :
    operatorMulLpL μ p F f =ᵐ[μ] fun x ↦ F x (f x) := by
  filter_upwards [(ContinuousLinearMap.id 𝕜 (E →L[𝕜] E')).coeFn_holder (r := p)
    (toLpTop μ 𝕜 F) f, coeFn_toLpTop μ (𝕜 := 𝕜) F] with x h₁ h₂
  rw [operatorMulLpL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply, h₁,
    h₂, ContinuousLinearMap.id_apply]

end Operator

end BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α] [SeminormedAddCommGroup 𝕜]
  [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The `q`-th power mass of a product with a bounded continuous function, cut off to a set `S`
and extended by zero: `∫ ‖S.indicator (ψ • u)‖ₑ ^ q ≤ ‖ψ‖₊ ^ q ∫_S ‖u‖ₑ ^ q` for `q > 0`. Neither
`S` nor `u` needs to be measurable. -/
theorem lintegral_indicator_smul_rpow_le {μ : Measure α} {q : ℝ} (hq : 0 < q) (ψ : α →ᵇ 𝕜)
    (S : Set α) (u : α → E) :
    ∫⁻ x, ‖S.indicator (fun y ↦ ψ y • u y) x‖ₑ ^ q ∂μ ≤
      (‖ψ‖₊ : ℝ≥0∞) ^ q * ∫⁻ x in S, ‖u x‖ₑ ^ q ∂μ :=
  calc ∫⁻ x, ‖S.indicator (fun y ↦ ψ y • u y) x‖ₑ ^ q ∂μ
      = ∫⁻ x, S.indicator (fun y ↦ ‖ψ y • u y‖ₑ ^ q) x ∂μ :=
        lintegral_congr fun x ↦ TauCeti.eNorm_indicator_rpow S (fun y ↦ ψ y • u y) hq x
    _ ≤ ∫⁻ x in S, ‖ψ x • u x‖ₑ ^ q ∂μ := lintegral_indicator_le _ _
    _ ≤ ∫⁻ x in S, (‖ψ‖₊ : ℝ≥0∞) ^ q * ‖u x‖ₑ ^ q ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        gcongr
        refine eNorm_smul_le.trans ?_
        gcongr
        exact_mod_cast ψ.nnNorm_coe_le_nnNorm x
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

end BoundedContinuousFunction

namespace BoundedContinuousFunction

/-! ### Real-valued functions -/

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  (μ : Measure α)

/-- The class in `L∞` of a pointwise smaller bounded continuous function is smaller. -/
theorem toLpTop_mono {f g : α →ᵇ ℝ} (h : f ≤ g) : toLpTop μ ℝ f ≤ toLpTop μ ℝ g := by
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_toLpTop μ (𝕜 := ℝ) f, coeFn_toLpTop μ (𝕜 := ℝ) g] with x hf hg
  exact hf ▸ hg ▸ h x

/-- If `μ` is positive on nonempty open sets, comparing classes in `L∞` compares bounded
continuous functions pointwise. -/
@[simp]
theorem toLpTop_le_toLpTop_iff [μ.IsOpenPosMeasure] {f g : α →ᵇ ℝ} :
    toLpTop μ ℝ f ≤ toLpTop μ ℝ g ↔ f ≤ g := by
  refine ⟨fun h x => ?_, toLpTop_mono μ⟩
  have hclosed : IsClosed {x | f x ≤ g x} := isClosed_le (by fun_prop) (by fun_prop)
  have hae : ∀ᵐ x ∂μ, f x ≤ g x := by
    filter_upwards [coeFn_toLpTop μ (𝕜 := ℝ) f, coeFn_toLpTop μ (𝕜 := ℝ) g,
      (Lp.coeFn_le _ _).2 h] with x hf hg hfg
    exact hf ▸ hg ▸ hfg
  exact Set.eq_univ_iff_forall.1 (hclosed.ae_eq_univ_iff_eq.1 (ae_eq_univ.2 hae)) x

/-- On a discrete space, if `μ` charges every point, the inverse identification of `L∞` with
bounded functions preserves and reflects the order. -/
@[simp]
theorem toLpTopLinearIsometryEquiv_symm_le_symm_iff [DiscreteTopology α] [μ.IsOpenPosMeasure]
    {φ ψ : Lp ℝ ∞ μ} :
    (toLpTopLinearIsometryEquiv μ ℝ).symm φ ≤ (toLpTopLinearIsometryEquiv μ ℝ).symm ψ ↔ φ ≤ ψ := by
  rw [← toLpTop_le_toLpTop_iff μ, toLpTop_toLpTopLinearIsometryEquiv_symm,
    toLpTop_toLpTopLinearIsometryEquiv_symm]

/-- On a discrete space, if `μ` charges every point, the constant class one in `L∞` is
represented by the constant function one. -/
@[simp]
theorem toLpTopLinearIsometryEquiv_symm_one [DiscreteTopology α] [μ.IsOpenPosMeasure] :
    (toLpTopLinearIsometryEquiv μ ℝ).symm 1 = (1 : α →ᵇ ℝ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, coe_toLpTopLinearIsometryEquiv, toLpTop_one]

end BoundedContinuousFunction

namespace ContinuousMap

variable {α E 𝕜 : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup E] [SecondCountableTopologyEither α E] (μ : Measure α) [IsFiniteMeasure μ]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- On a compact finite-measure space, the `L∞` norm of a continuous function is at most its
supremum norm. -/
theorem norm_toLp_top_le (f : C(α, E)) : ‖toLp ∞ μ 𝕜 f‖ ≤ ‖f‖ := by
  rw [toLp_def, BoundedContinuousFunction.toLp_top_eq_toLpTop,
    ← (linearIsometryBoundedOfCompact α E 𝕜).norm_map f]
  exact BoundedContinuousFunction.norm_toLpTop_le μ _

/-- On a compact finite-measure space whose measure is positive on nonempty open sets, the `L∞`
norm of a continuous function equals its supremum norm. -/
@[simp] theorem norm_toLp_top [μ.IsOpenPosMeasure] (f : C(α, E)) : ‖toLp ∞ μ 𝕜 f‖ = ‖f‖ := by
  rw [toLp_def, BoundedContinuousFunction.toLp_top_eq_toLpTop,
    BoundedContinuousFunction.norm_toLpTop, LinearIsometryEquiv.norm_map]

end ContinuousMap
