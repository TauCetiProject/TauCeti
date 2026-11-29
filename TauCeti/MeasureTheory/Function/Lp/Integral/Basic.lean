/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Integrals of pointwise expressions in `Lᵖ` classes

The representative of `-g` for an `Lᵖ` class `g` agrees with `-g x` only almost everywhere
(`MeasureTheory.Lp.coeFn_neg`), so integrals of expressions in `(-g) x` do not simplify
pointwise. This file records the resulting integral identity
`∫ (-g) x * h x ∂μ = -∫ g x * h x ∂μ` (`MeasureTheory.Lp.integral_neg_mul`), which applies to set
integrals by taking `μ` to be a restricted measure. Likewise the representative of the zero class
vanishes only almost everywhere, so its integral (`MeasureTheory.Lp.integral_coeFn_zero`) and its
integral against any function (`MeasureTheory.Lp.integral_zero_mul`) are recorded as well.

For an `Lᵖ(μ; L^q(ν; X))` rectangle tensor `𝟙_{A'} (𝟙_{B'} x)`, integrating over `A` and the
resulting class over `B` gives `μ(A' ∩ A) ν(B' ∩ B) x`
(`TauCeti.setIntegral_setIntegral_indicatorConstLp_indicatorConstLp`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NonUnitalNormedRing E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- Negating an `Lᵖ` class negates its integral against any function `h`. -/
theorem integral_neg_mul (g : Lp E p μ) (h : α → E) :
    ∫ x, (-g) x * h x ∂μ = -∫ x, g x * h x ∂μ := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg g] with x hx
  rw [hx, Pi.neg_apply, neg_mul]

/-- The zero `Lᵖ` class has integral zero against any function `h`. -/
theorem integral_zero_mul (h : α → E) : ∫ x, (0 : Lp E p μ) x * h x ∂μ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero E p μ] with x hx
  rw [hx, Pi.zero_apply, zero_mul]

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {α E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- The zero `Lᵖ` class has integral zero. -/
theorem integral_coeFn_zero : ∫ x, (0 : Lp E p μ) x ∂μ = 0 :=
  integral_eq_zero_of_ae (Lp.coeFn_zero E p μ)

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory

variable {S T X : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S}
  {ν : Measure T} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {p q : ℝ≥0∞}
  [Fact (1 ≤ q)]

/-- The iterated integral of the rectangle tensor `𝟙_{A'} (𝟙_{B'} x) ∈ Lᵖ(μ; L^q(ν; X))` over
measurable sets `A` and `B` is `μ(A' ∩ A) ν(B' ∩ B) x`. -/
theorem setIntegral_setIntegral_indicatorConstLp_indicatorConstLp
    {A A' : Set S} {B B' : Set T} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA' : MeasurableSet A') (hB' : MeasurableSet B') (hμA' : μ A' ≠ ∞) (hνB' : ν B' ≠ ∞)
    (x : X) :
    ∫ t in B, (∫ s in A, indicatorConstLp p hA' hμA' (indicatorConstLp q hB' hνB' x) s ∂μ) t ∂ν =
      μ.real (A' ∩ A) • ν.real (B' ∩ B) • x := by
  rw [setIntegral_indicatorConstLp hA, ← indicatorConstLp_smul, setIntegral_indicatorConstLp hB]
  exact smul_comm _ _ _

end TauCeti
