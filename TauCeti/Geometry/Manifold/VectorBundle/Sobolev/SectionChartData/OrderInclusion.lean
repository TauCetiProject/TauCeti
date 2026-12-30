/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.Basic

/-!
# The inclusions of Sobolev sections of order `m` into those of order `k ≤ m`

Let `C` be chart data for sections (`TauCeti.SectionChartData`). For `k ≤ m` a Sobolev section of
order `m` is one of order `k`. This file records the bounded operator
`TauCeti.SectionChartData.orderInclusionL` between the Banach spaces, which depends only on the
inequality `k ≤ m`. For consecutive orders and for `m = k + d` it is
`TauCeti.SectionChartData.lowerOrderL` and `TauCeti.SectionChartData.lowerOrdersL`, which forget the
highest weak derivatives of the chartwise components; an inclusion indexed by an inequality avoids
transports along equalities of natural numbers when the orders are not of this form.

## Main definitions

* `TauCeti.SectionChartData.orderInclusionL`: the inclusion of the Sobolev sections of order `m`
  into those of order `k`, for `k ≤ m`.

## Main results

* `TauCeti.SectionChartData.chartValuesL_orderInclusionL`: the inclusions keep the chart data.
* `TauCeti.SectionChartData.orderInclusionL_self`,
  `TauCeti.SectionChartData.orderInclusionL_orderInclusionL`: functoriality.
* `TauCeti.SectionChartData.orderInclusionL_succ`, `TauCeti.SectionChartData.orderInclusionL_add`:
  the comparison with `TauCeti.SectionChartData.lowerOrderL` and
  `TauCeti.SectionChartData.lowerOrdersL`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

universe u

namespace TauCeti.SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {S : Type*} [AddCommGroup S] [Module ℝ S]
  (C : SectionChartData E F S) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {k l m : ℕ}

/-- The identity between the Sobolev sections of equal orders `m = n`. -/
private def castL {n : ℕ} (h : m = n) : C.sobolevSections μ p m →L[ℝ] C.sobolevSections μ p n :=
  h.rec (motive := fun n _ ↦ C.sobolevSections μ p m →L[ℝ] C.sobolevSections μ p n)
    (ContinuousLinearMap.id ℝ _)

private theorem chartValuesL_castL {n : ℕ} (h : m = n) (w : C.sobolevSections μ p m) :
    C.chartValuesL μ p n (C.castL μ p h w) = C.chartValuesL μ p m w := by
  subst h
  rw [castL, ContinuousLinearMap.id_apply]

/-- **The inclusion of Sobolev sections of higher order.** For `k ≤ m`, the bounded operator which
regards a Sobolev section of order `m` as one of order `k`: an element and its image have the same
chart data (`TauCeti.SectionChartData.chartValuesL_orderInclusionL`). -/
def orderInclusionL (h : k ≤ m) : C.sobolevSections μ p m →L[ℝ] C.sobolevSections μ p k :=
  (C.lowerOrdersL μ p k (m - k)).comp (C.castL μ p (Nat.add_sub_of_le h).symm)

/-- The inclusion into the Sobolev sections of lower order does not change the chart data. -/
@[simp]
theorem chartValuesL_orderInclusionL (h : k ≤ m) (w : C.sobolevSections μ p m) :
    C.chartValuesL μ p k (C.orderInclusionL μ p h w) = C.chartValuesL μ p m w := by
  rw [orderInclusionL, ContinuousLinearMap.comp_apply, chartValuesL_lowerOrdersL,
    chartValuesL_castL]

/-- The inclusion into the Sobolev sections of lower order preserves the reading in each chart. -/
@[simp]
theorem chartValueL_orderInclusionL (h : k ≤ m) (w : C.sobolevSections μ p m) (i : Fin C.n) :
    C.chartValueL μ p k i (C.orderInclusionL μ p h w) = C.chartValueL μ p m i w :=
  chartValuesL_eq_iff.1 (C.chartValuesL_orderInclusionL μ p h w) i

/-- The inclusion of the Sobolev sections of order `k` into themselves is the identity. -/
@[simp]
theorem orderInclusionL_self (w : C.sobolevSections μ p k) :
    C.orderInclusionL μ p le_rfl w = w :=
  C.chartValuesL_injective μ p k (C.chartValuesL_orderInclusionL μ p le_rfl w)

/-- The inclusions compose. -/
@[simp]
theorem orderInclusionL_orderInclusionL (h : k ≤ l) (h' : l ≤ m) (w : C.sobolevSections μ p m) :
    C.orderInclusionL μ p h (C.orderInclusionL μ p h' w) = C.orderInclusionL μ p (h.trans h') w :=
  C.chartValuesL_injective μ p k <| by simp only [chartValuesL_orderInclusionL]

/-- The inclusion into the sections of the preceding order forgets the highest weak derivative. -/
theorem orderInclusionL_succ (w : C.sobolevSections μ p (k + 1)) :
    C.orderInclusionL μ p k.le_succ w = C.lowerOrderL μ p k w :=
  C.chartValuesL_injective μ p k <| by rw [chartValuesL_orderInclusionL, chartValuesL_lowerOrderL]

/-- The inclusion from order `k + d` to order `k` forgets the `d` highest weak derivatives. -/
theorem orderInclusionL_add (d : ℕ) (w : C.sobolevSections μ p (k + d)) :
    C.orderInclusionL μ p (k.le_add_right d) w = C.lowerOrdersL μ p k d w :=
  C.chartValuesL_injective μ p k <| by rw [chartValuesL_orderInclusionL, chartValuesL_lowerOrdersL]

/-- Forgetting the highest weak derivative after an inclusion is the inclusion into the sections of
the preceding order. -/
@[simp]
theorem lowerOrderL_orderInclusionL (h : k + 1 ≤ m) (w : C.sobolevSections μ p m) :
    C.lowerOrderL μ p k (C.orderInclusionL μ p h w) =
      C.orderInclusionL μ p (k.le_succ.trans h) w := by
  rw [← orderInclusionL_succ, orderInclusionL_orderInclusionL]

/-- The inclusion after forgetting the highest weak derivative is the inclusion from the sections
of the original order. -/
@[simp]
theorem orderInclusionL_lowerOrderL (h : k ≤ m) (w : C.sobolevSections μ p (m + 1)) :
    C.orderInclusionL μ p h (C.lowerOrderL μ p m w) =
      C.orderInclusionL μ p (h.trans m.le_succ) w := by
  rw [← orderInclusionL_succ, orderInclusionL_orderInclusionL]

/-- The inclusions are injective. -/
theorem orderInclusionL_injective (h : k ≤ m) :
    Function.Injective (C.orderInclusionL μ p h) := fun w w' h' ↦
  C.chartValuesL_injective μ p m <| by
    rw [← C.chartValuesL_orderInclusionL μ p h, h', chartValuesL_orderInclusionL]

end TauCeti.SectionChartData
