/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Integral operators with product indicator kernels: sharpness of Schur's test

Let `s ⊆ α` and `t ⊆ β` be measurable sets and `L : F →L[𝕜] G` a bounded operator. The kernel

`K(x, y) = 1_s(x) 1_t(y) L`, written `curry ((s ×ˢ t).indicator fun _ ↦ L)`,

has operator-norm row integrals `1_s(x) ‖L‖ ν(t)` and column integrals `1_t(y) ‖L‖ μ(s)`
(`TauCeti.lintegral_enorm_curry_indicator_prod_row`,
`TauCeti.lintegral_enorm_curry_indicator_prod_column`). For s-finite `μ` and `ν`, its integral
operator on `Lᵖ` sends `u` to `1_s ⬝ ∫_t L (u y) dν(y)`
(`TauCeti.integralOperatorLp_curry_indicator_prod_ae_eq`), and in particular, for complete `G` and
`s`, `t` of finite measure, the indicator `1_t v` to `ν(t) 1_s L v`
(`TauCeti.integralOperatorLp_curry_indicator_prod_indicatorConstLp`).

For these kernels and complete `G`, Schur's test (`TauCeti.norm_integralOperatorLp_le`) is an
equality: with the row and column bounds `A = ‖L‖ ν(t)` and `B = ‖L‖ μ(s)`, for every
`1 ≤ p ≤ ∞`,

`‖u ↦ ∫ K(·, y) u(y) dν(y)‖_{Lᵖ → Lᵖ} = A ^ (1 - 1/p) B ^ (1/p) = ‖L‖ μ(s) ^ (1/p) ν(t) ^ (1 - 1/p)`

(`TauCeti.norm_integralOperatorLp_curry_indicator_prod`), provided `μ(s)` and `ν(t)` are nonzero.
The upper bound, for sets of finite measure, is Schur's test with these bounds
(`TauCeti.norm_integralOperatorLp_curry_indicator_prod_le`); the lower bound, for sets of finite
nonzero measure, comes from the inputs `1_t v`
(`TauCeti.le_norm_integralOperatorLp_curry_indicator_prod`). So neither the exponents of the bound
nor the use of the operator norm `‖L‖`, rather than some entry of a matrix kernel, can be improved,
and for `p < ∞` a bound on the row integrals alone does not bound the operator: for
`∞ > μ(s) > ν(t) = 1` the row integrals are at most `‖L‖`, but the norm is `‖L‖ μ(s) ^ (1/p)`.

The nondegeneracy assumptions are needed at the endpoints. For `μ(s) = 0` the operator vanishes,
while the formula gives `‖L‖ ν(t)` at `p = ∞`; for `ν(t) = 0` it vanishes too, while the formula
gives `‖L‖ μ(s)` at `p = 1`.

**Standing assumptions.** `F` and `G` are normed spaces over a nontrivially normed field `𝕜`. The
results on the operator itself, from `TauCeti.integralOperatorLp_curry_indicator_prod_ae_eq` on,
also assume that `μ` and `ν` are s-finite, that `1 ≤ p ≤ ∞`, that `G` is a real normed space whose
real scalars commute with those of `𝕜`, that the kernel is almost everywhere strongly measurable for
`μ.prod ν`, and that its row and column integrals are almost everywhere at most finite constants `A`
and `B`; these are the data of `TauCeti.integralOperatorLp`. Completeness of `G` is assumed only in
`TauCeti.integralOperatorLp_curry_indicator_prod_indicatorConstLp`,
`TauCeti.le_norm_integralOperatorLp_curry_indicator_prod` and
`TauCeti.norm_integralOperatorLp_curry_indicator_prod`.

## Main declarations

* `TauCeti.integralOperatorLp_curry_indicator_prod_ae_eq`: the integral operator of the kernel
  `1_s(x) 1_t(y) L` sends `u` to `1_s ⬝ ∫_t L (u y) dν(y)`.
* `TauCeti.ae_lintegral_enorm_curry_indicator_prod_row_le`,
  `TauCeti.ae_lintegral_enorm_curry_indicator_prod_column_le`: the row and column bounds of the
  kernel, in the form taken by `TauCeti.integralOperatorLp`.
* `TauCeti.norm_integralOperatorLp_curry_indicator_prod`: for complete `G` and sets `s`, `t` of
  nonzero measure, its norm on `Lᵖ` is `‖L‖ μ(s) ^ (1/p) ν(t) ^ (1 - 1/p)`, the bound of Schur's
  test for the row and column bounds `‖L‖ ν(t)` and `‖L‖ μ(s)`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.18 (Schur's test).
-/

public section

noncomputable section

open MeasureTheory Function Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α β 𝕜 F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {s : Set α} {t : Set β}

omit [MeasurableSpace α] in
/-- For measurable `t`, the row integrals of the operator norm of the kernel `1_s(x) 1_t(y) L` are
`1_s(x) ‖L‖ ν(t)`. -/
theorem lintegral_enorm_curry_indicator_prod_row (ht : MeasurableSet t) (L : F →L[𝕜] G)
    (x : α) :
    ∫⁻ y, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂ν =
      s.indicator (fun _ ↦ ‖L‖ₑ * ν t) x := by
  have h (y : β) : ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ =
      s.indicator (fun _ ↦ t.indicator (fun _ ↦ ‖L‖ₑ) y) x := by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy, ← ofReal_norm]
  rw [lintegral_congr h]
  by_cases hx : x ∈ s
  · simpa [hx] using lintegral_indicator_const ht (μ := ν) ‖L‖ₑ
  · simp [hx]

omit [MeasurableSpace β] in
/-- For measurable `s`, the column integrals of the operator norm of the kernel `1_s(x) 1_t(y) L`
are `1_t(y) ‖L‖ μ(s)`. -/
theorem lintegral_enorm_curry_indicator_prod_column (hs : MeasurableSet s) (L : F →L[𝕜] G)
    (y : β) :
    ∫⁻ x, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂μ =
      t.indicator (fun _ ↦ ‖L‖ₑ * μ s) y := by
  have h (x : α) : ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ =
      t.indicator (fun _ ↦ s.indicator (fun _ ↦ ‖L‖ₑ) x) y := by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy, ← ofReal_norm]
  rw [lintegral_congr h]
  by_cases hy : y ∈ t
  · simpa [hy] using lintegral_indicator_const hs (μ := μ) ‖L‖ₑ
  · simp [hy]

/-- The kernel `1_s(x) 1_t(y) L` of measurable sets `s` and `t` is almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_uncurry_curry_indicator_prod (hs : MeasurableSet s)
    (ht : MeasurableSet t) (L : F →L[𝕜] G) :
    AEStronglyMeasurable (uncurry (curry ((s ×ˢ t).indicator fun _ ↦ L))) (μ.prod ν) := by
  rw [uncurry_curry]
  exact (stronglyMeasurable_const.indicator (hs.prod ht)).aestronglyMeasurable

/-- For measurable `t`, the row integrals of the operator norm of the kernel `1_s(x) 1_t(y) L` are
almost everywhere at most any bound `A` of `‖L‖ ν(t)`. -/
theorem ae_lintegral_enorm_curry_indicator_prod_row_le (ht : MeasurableSet t)
    {L : F →L[𝕜] G} {A : ℝ≥0∞} (h : ‖L‖ₑ * ν t ≤ A) :
    ∀ᵐ x ∂μ, ∫⁻ y, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂ν ≤ A :=
  .of_forall fun x ↦ (lintegral_enorm_curry_indicator_prod_row ht L x).trans_le
    ((indicator_le_self _ _ x).trans h)

/-- For measurable `s`, the column integrals of the operator norm of the kernel `1_s(x) 1_t(y) L`
are almost everywhere at most any bound `B` of `‖L‖ μ(s)`. -/
theorem ae_lintegral_enorm_curry_indicator_prod_column_le (hs : MeasurableSet s)
    {L : F →L[𝕜] G} {B : ℝ≥0∞} (h : ‖L‖ₑ * μ s ≤ B) :
    ∀ᵐ y ∂ν, ∫⁻ x, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂μ ≤ B :=
  .of_forall fun y ↦ (lintegral_enorm_curry_indicator_prod_column hs L y).trans_le
    ((indicator_le_self _ _ y).trans h)

/-- If `t` is measurable, `L ≠ 0` and `μ(s) ≠ 0`, a finite almost everywhere bound on the row
integrals of the kernel `1_s(x) 1_t(y) L` forces `ν(t) < ∞`. -/
private theorem measure_ne_top_of_ae_lintegral_row_le {L : F →L[𝕜] G} {A : ℝ≥0}
    (ht : MeasurableSet t) (hL : L ≠ 0) (hμs : μ s ≠ 0)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂ν ≤ A) : ν t ≠ ∞ := by
  intro hνt
  refine hμs (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hA))
  rw [mem_ofPred_eq, lintegral_enorm_curry_indicator_prod_row ht, indicator_of_mem hx, hνt,
    ENNReal.mul_top (by simpa [← ofReal_norm] using hL), not_le]
  exact ENNReal.coe_lt_top

/-- If `s` is measurable, `L ≠ 0` and `ν(t) ≠ 0`, a finite almost everywhere bound on the column
integrals of the kernel `1_s(x) 1_t(y) L` forces `μ(s) < ∞`. -/
private theorem measure_ne_top_of_ae_lintegral_column_le {L : F →L[𝕜] G} {B : ℝ≥0}
    (hs : MeasurableSet s) (hL : L ≠ 0) (hνt : ν t ≠ 0)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂μ ≤ B) : μ s ≠ ∞ := by
  intro hμs
  refine hνt (measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hB))
  rw [mem_ofPred_eq, lintegral_enorm_curry_indicator_prod_column hs, indicator_of_mem hy, hμs,
    ENNReal.mul_top (by simpa [← ofReal_norm] using hL), not_le]
  exact ENNReal.coe_lt_top

variable [SFinite μ] [SFinite ν] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : F →L[𝕜] G}
  {hK : AEStronglyMeasurable (uncurry (curry ((s ×ˢ t).indicator fun _ ↦ L))) (μ.prod ν)}
  {A B : ℝ≥0} {hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂ν ≤ A}
  {hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂μ ≤ B}

/-- For measurable `t`, the integral operator of the kernel `1_s(x) 1_t(y) L` sends `u` to the
function almost everywhere equal to `∫_t L (u y) dν(y)` on `s` and to `0` off `s`. -/
theorem integralOperatorLp_curry_indicator_prod_ae_eq (ht : MeasurableSet t) (u : Lp F p ν) :
    integralOperatorLp (curry ((s ×ˢ t).indicator fun _ ↦ L)) p hK hA hB u =ᵐ[μ]
      s.indicator fun _ ↦ ∫ y in t, L (u y) ∂ν := by
  filter_upwards [coeFn_integralOperatorLp (hK := hK) (hA := hA) (hB := hB) u] with x hx
  rw [hx]
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, ← integral_indicator ht]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ t <;> simp [hxs, hy]
  · simp [hxs]

/-- For measurable sets `s` and `t` of finite measure and complete `G`, the integral operator of the
kernel `1_s(x) 1_t(y) L` sends the indicator `1_t v` to the indicator `ν(t) 1_s L v`. -/
theorem integralOperatorLp_curry_indicator_prod_indicatorConstLp [CompleteSpace G]
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (v : F) :
    integralOperatorLp (curry ((s ×ˢ t).indicator fun _ ↦ L)) p hK hA hB
        (indicatorConstLp p ht hνt v) =
      indicatorConstLp p hs hμs (ν.real t • L v) := by
  have hint : ∫ y in t, L (indicatorConstLp p ht hνt v y) ∂ν = ν.real t • L v := by
    rw [← setIntegral_const]
    refine setIntegral_congr_ae ht ?_
    filter_upwards [indicatorConstLp_coeFn_mem (p := p) (hs := ht) (hμs := hνt) (c := v)]
      with y hy hyt
    rw [hy hyt]
  refine Lp.ext ?_
  filter_upwards [integralOperatorLp_curry_indicator_prod_ae_eq (hK := hK) (hA := hA)
    (hB := hB) ht (indicatorConstLp p ht hνt v), indicatorConstLp_coeFn (p := p) (hs := hs)
    (hμs := hμs) (c := ν.real t • L v)] with x h₁ h₂
  rw [h₁, h₂, hint]

/-- **Schur's test** for the kernel `1_s(x) 1_t(y) L` of measurable sets of finite measure: with the
row and column bounds `‖L‖ ν(t)` and `‖L‖ μ(s)`, the integral operator on `Lᵖ` has norm at
most `‖L‖ μ(s) ^ (1/p) ν(t) ^ (1 - 1/p)`. -/
theorem norm_integralOperatorLp_curry_indicator_prod_le (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) :
    ‖integralOperatorLp (curry ((s ×ˢ t).indicator fun _ ↦ L)) p hK hA hB‖ ≤
      ‖L‖ * μ.real s ^ p.toReal⁻¹ * ν.real t ^ (1 - p.toReal⁻¹) := by
  have hA' : ∀ᵐ x ∂μ, ∫⁻ y, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂ν ≤
      ((‖L‖₊ * (ν t).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ae_lintegral_enorm_curry_indicator_prod_row_le ht <| by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hνt, ← eNorm_eq_nnNorm]
  have hB' : ∀ᵐ y ∂ν, ∫⁻ x, ‖curry ((s ×ˢ t).indicator fun _ ↦ L) x y‖ₑ ∂μ ≤
      ((‖L‖₊ * (μ s).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ae_lintegral_enorm_curry_indicator_prod_column_le hs <| by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hμs, ← eNorm_eq_nnNorm]
  -- The operator does not depend on the bounds, so Schur's test applies with the sharp ones.
  rw [integralOperatorLp_congr_bounds hA' hB']
  refine norm_integralOperatorLp_le.trans_eq ?_
  have hL0 : 0 ≤ ‖L‖ := norm_nonneg L
  push_cast
  rw [← measureReal_def, ← measureReal_def, Real.mul_rpow hL0 measureReal_nonneg,
    Real.mul_rpow hL0 measureReal_nonneg]
  set r := p.toReal⁻¹
  calc ‖L‖ ^ (1 - r) * ν.real t ^ (1 - r) * (‖L‖ ^ r * μ.real s ^ r)
      = (‖L‖ ^ (1 - r) * ‖L‖ ^ r) * μ.real s ^ r * ν.real t ^ (1 - r) := by ring
    _ = ‖L‖ * μ.real s ^ r * ν.real t ^ (1 - r) := by
      rw [← Real.rpow_add' hL0 (by simp), sub_add_cancel, Real.rpow_one]

/-- For measurable sets `s` and `t` of finite nonzero measure and complete `G`, the integral
operator on `Lᵖ` of the kernel `1_s(x) 1_t(y) L` has norm at least
`‖L‖ μ(s) ^ (1/p) ν(t) ^ (1 - 1/p)`: on the inputs `1_t v` it multiplies norms by
`μ(s) ^ (1/p) ν(t) ^ (1 - 1/p) ‖L v‖ / ‖v‖`. -/
theorem le_norm_integralOperatorLp_curry_indicator_prod [CompleteSpace G] (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ 0) (hνt : ν t ≠ 0) (hμs' : μ s ≠ ∞) (hνt' : ν t ≠ ∞) :
    ‖L‖ * μ.real s ^ p.toReal⁻¹ * ν.real t ^ (1 - p.toReal⁻¹) ≤
      ‖integralOperatorLp (curry ((s ×ˢ t).indicator fun _ ↦ L)) p hK hA hB‖ := by
  set T := integralOperatorLp (curry ((s ×ˢ t).indicator fun _ ↦ L)) p hK hA hB
  set r := p.toReal⁻¹
  have hν : 0 < ν.real t := ENNReal.toReal_pos hνt hνt'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hc : 0 < μ.real s ^ r * ν.real t ^ (1 - r) := by
    have hμ : 0 < μ.real s := ENNReal.toReal_pos hμs hμs'
    positivity
  rw [mul_assoc, ← le_div_iff₀ hc]
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have h := T.le_opNorm (indicatorConstLp p ht hνt' v)
  rw [integralOperatorLp_curry_indicator_prod_indicatorConstLp hs ht hμs' hνt' v,
    norm_indicatorConstLp' hp0 hμs, norm_indicatorConstLp' hp0 hνt, norm_smul,
    Real.norm_of_nonneg hν.le, one_div] at h
  -- Cancel the factor `ν(t) ^ (1/p)`, using `ν(t) = ν(t) ^ (1/p) ν(t) ^ (1 - 1/p)`.
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hν r)
  calc ‖L v‖ * (μ.real s ^ r * ν.real t ^ (1 - r)) * ν.real t ^ r
      = ν.real t ^ (1 - r + r) * ‖L v‖ * μ.real s ^ r := by
        rw [Real.rpow_add hν]; ring
    _ ≤ ‖T‖ * (‖v‖ * ν.real t ^ r) := by rwa [sub_add_cancel, Real.rpow_one]
    _ = ‖T‖ * ‖v‖ * ν.real t ^ r := by ring

/-- **Schur's test is sharp**, for complete `G`. For measurable sets `s ⊆ α` and `t ⊆ β` of nonzero
measure and `1 ≤ p ≤ ∞`, the integral operator on `Lᵖ` of the kernel `1_s(x) 1_t(y) L` has norm
`‖L‖ μ(s) ^ (1/p) ν(t) ^ (1 - 1/p)`. This is the bound `A ^ (1 - 1/p) B ^ (1/p)` of
`TauCeti.norm_integralOperatorLp_le` for the row and column bounds `A = ‖L‖ ν(t)` and
`B = ‖L‖ μ(s)`. For `s` and `t` of finite measure it is the supremum of the factors by which the
operator multiplies the norms of the inputs `1_t v`. -/
theorem norm_integralOperatorLp_curry_indicator_prod [CompleteSpace G] (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ 0) (hνt : ν t ≠ 0) :
    ‖integralOperatorLp (curry ((s ×ˢ t).indicator fun _ ↦ L)) p hK hA hB‖ =
      ‖L‖ * μ.real s ^ p.toReal⁻¹ * ν.real t ^ (1 - p.toReal⁻¹) := by
  set T := integralOperatorLp (curry ((s ×ˢ t).indicator fun _ ↦ L)) p hK hA hB
  -- For `L = 0` the operator vanishes.
  rcases eq_or_ne L 0 with rfl | hL
  · suffices T = 0 by simp [this]
    exact integralOperatorLp_eq_zero (by ext; simp)
  -- Otherwise the row and column bounds force `μ(s)` and `ν(t)` to be finite.
  have hνt' := measure_ne_top_of_ae_lintegral_row_le ht hL hμs hA
  have hμs' := measure_ne_top_of_ae_lintegral_column_le hs hL hνt hB
  exact (norm_integralOperatorLp_curry_indicator_prod_le hs ht hμs' hνt').antisymm
    (le_norm_integralOperatorLp_curry_indicator_prod hs ht hμs hνt hμs' hνt')

end TauCeti
