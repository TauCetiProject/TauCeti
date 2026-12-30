/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic

/-!
# The inclusions `W^{m,p}(V) → W^{k,p}(V)` for `k ≤ m`

Let `V → M` be a real vector bundle with finite-dimensional model fibre and a finite bundle atlas
`A`. For `k ≤ m` a Sobolev section of order `m` is one of order `k`. This file records the bounded
operator `TauCeti.SobolevSection.orderInclusionL` between the Banach spaces, which depends only on
the inequality `k ≤ m`. For consecutive orders and for `m = k + d` it is
`TauCeti.SectionChartData.lowerOrderL` and `TauCeti.SectionChartData.lowerOrdersL`, which forget the
highest weak derivatives of the chartwise components; an inclusion indexed by an inequality avoids
transports along equalities of natural numbers when the orders are not of this form.

## Main definitions

* `TauCeti.SobolevSection.orderInclusionL`: the inclusion `W^{m,p}(V) → W^{k,p}(V)` for `k ≤ m`.

## Main results

* `TauCeti.SobolevSection.represents_orderInclusionL_iff`: an element and its image are represented
  by the same sections.
* `TauCeti.SobolevSection.orderInclusionL_self`,
  `TauCeti.SobolevSection.orderInclusionL_orderInclusionL`: functoriality.
* `TauCeti.SobolevSection.orderInclusionL_succ`, `TauCeti.SobolevSection.orderInclusionL_add`: the
  comparison with `TauCeti.SectionChartData.lowerOrderL` and
  `TauCeti.SectionChartData.lowerOrdersL`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {k l m : ℕ}

/-- The identity from `W^{m,p}(V)` to `W^{n,p}(V)` for equal orders `m = n`. -/
private def castL {n : ℕ} (h : m = n) : SobolevSection A μ p m →L[ℝ] SobolevSection A μ p n :=
  h.rec (motive := fun n _ ↦ SobolevSection A μ p m →L[ℝ] SobolevSection A μ p n)
    (ContinuousLinearMap.id ℝ _)

/-- **The inclusion of Sobolev sections of higher order.** For `k ≤ m`, the bounded operator
`W^{m,p}(V) → W^{k,p}(V)` which regards a Sobolev section of order `m` as one of order `k`: an
element and its image are represented by the same sections
(`TauCeti.SobolevSection.represents_orderInclusionL_iff`). -/
def orderInclusionL (h : k ≤ m) : SobolevSection A μ p m →L[ℝ] SobolevSection A μ p k :=
  (A.sectionChartData.lowerOrdersL μ p k (m - k)).comp (castL A μ p (Nat.add_sub_of_le h).symm)

variable {A μ p}

/-- A Sobolev section and its image under the inclusion into a space of lower order are represented
by the same sections. -/
@[simp]
theorem represents_orderInclusionL_iff (h : k ≤ m) {w : SobolevSection A μ p m} {s : ∀ x, V x} :
    (orderInclusionL A μ p h w).Represents s ↔ w.Represents s := by
  have hcast {n : ℕ} (e : m = n) : (castL A μ p e w).Represents s ↔ w.Represents s := by
    subst e
    exact Iff.rfl
  exact (represents_lowerOrdersL_iff _).trans (hcast _)

/-- An element represented by a representative of `w` is the image of `w` under the inclusion. -/
private theorem eq_orderInclusionL (h : k ≤ m) {w : SobolevSection A μ p m}
    {v : SobolevSection A μ p k} (hv : v.Represents w.representative) :
    v = orderInclusionL A μ p h w :=
  eq_of_ae_eq_coord hv ((represents_orderInclusionL_iff h).2 w.represents_representative)

/-- The inclusion of `W^{k,p}(V)` into itself is the identity. -/
@[simp]
theorem orderInclusionL_self (w : SobolevSection A μ p k) :
    orderInclusionL A μ p le_rfl w = w :=
  (eq_orderInclusionL le_rfl w.represents_representative).symm

/-- The inclusions compose. -/
@[simp]
theorem orderInclusionL_orderInclusionL (h : k ≤ l) (h' : l ≤ m) (w : SobolevSection A μ p m) :
    orderInclusionL A μ p h (orderInclusionL A μ p h' w) = orderInclusionL A μ p (h.trans h') w :=
  eq_orderInclusionL _ (by simpa using w.represents_representative)

/-- The inclusion into the space of the preceding order forgets the highest weak derivative. -/
theorem orderInclusionL_succ (w : SobolevSection A μ p (k + 1)) :
    orderInclusionL A μ p k.le_succ w = A.sectionChartData.lowerOrderL μ p k w :=
  (eq_orderInclusionL _ w.represents_representative.lowerOrderL).symm

/-- The inclusion from order `k + d` to order `k` forgets the `d` highest weak derivatives. -/
theorem orderInclusionL_add (d : ℕ) (w : SobolevSection A μ p (k + d)) :
    orderInclusionL A μ p (k.le_add_right d) w = A.sectionChartData.lowerOrdersL μ p k d w :=
  (eq_orderInclusionL _ (w.represents_representative.lowerOrdersL d)).symm

/-- Forgetting the highest weak derivative after an inclusion is the inclusion into the space of the
preceding order. -/
@[simp]
theorem lowerOrderL_orderInclusionL (h : k + 1 ≤ m) (w : SobolevSection A μ p m) :
    A.sectionChartData.lowerOrderL μ p k (orderInclusionL A μ p h w) =
      orderInclusionL A μ p (k.le_succ.trans h) w := by
  rw [← orderInclusionL_succ, orderInclusionL_orderInclusionL]

/-- The inclusions are injective. -/
theorem orderInclusionL_injective (h : k ≤ m) :
    Function.Injective (orderInclusionL A μ p h) := fun w _ h' ↦
  eq_of_ae_eq_coord w.represents_representative <| (represents_orderInclusionL_iff h).1 <|
    h' ▸ (represents_orderInclusionL_iff h).2 w.represents_representative

end TauCeti.SobolevSection
