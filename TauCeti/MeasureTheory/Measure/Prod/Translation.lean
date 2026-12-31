/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.AESection

/-!
# Functions on a product almost invariant under the translations of one factor

Let `G` be a group with a left-invariant s-finite measure `ν ≠ 0`. A measurable function on `X × G`
that is almost everywhere invariant under each translation `(x, s) ↦ (x, s * t)` is almost
everywhere a measurable function of `x`. The exceptional null set may depend on `t`.

## Main results

* `Measurable.exists_measurable_ae_eq_comp_fst_of_forall_mul`, and its additive form
  `Measurable.exists_measurable_ae_eq_comp_fst_of_forall_add`.
-/

public section

open MeasureTheory

variable {X G E : Type*} [MeasurableSpace X] [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableSpace E] [MeasurableEq E] {μ : Measure X} [SFinite μ] {ν : Measure G} [SFinite ν]
  [NeZero ν] [ν.IsMulLeftInvariant]

/-- If a measurable function `F` on `X × G` satisfies `F (x, s * t) = F (x, s)` for almost every
`(x, s)`, for each `t`, then it is almost everywhere a measurable function of `x`. -/
@[to_additive /-- If a measurable function `F` on `X × G` satisfies `F (x, s + t) = F (x, s)` for
almost every `(x, s)`, for each `t`, then it is almost everywhere a measurable function of `x`. -/]
theorem Measurable.exists_measurable_ae_eq_comp_fst_of_forall_mul {F : X × G → E}
    (hF : Measurable F) (h : ∀ t : G, ∀ᵐ p ∂μ.prod ν, F (p.1, p.2 * t) = F p) :
    ∃ g : X → E, Measurable g ∧ ∀ᵐ p ∂μ.prod ν, F p = g p.1 := by
  -- For almost every `(x, s)`, the function is almost everywhere `F (x, s)` on the fibre of `x`.
  have h₁ : ∀ᵐ p ∂μ.prod ν, ∀ᵐ u ∂ν, F (p.1, u) = F p := by
    have h₂ : ∀ᵐ p ∂μ.prod ν, ∀ᵐ t ∂ν, F (p.1, p.2 * t) = F p :=
      (Measure.ae_ae_comm (measurableSet_eq_fun (f := fun q : (X × G) × G ↦ F (q.1.1, q.1.2 * q.2))
        (g := fun q ↦ F q.1) (by fun_prop) (by fun_prop))).2 (.of_forall h)
    exact h₂.mono fun p hp ↦ (eventually_mul_left_iff ν p.2 (p := fun u ↦ F (p.1, u) = F p)).1 hp
  have hm : MeasurableSet {p : X × G | ∀ᵐ u ∂ν, F (p.1, u) = F p} :=
    TauCeti.measurableSet_setOfPred_ae (P := fun (p : X × G) u ↦ F (p.1, u) = F p)
      (measurableSet_eq_fun (f := fun q : (X × G) × G ↦ F (q.1.1, q.2)) (g := fun q ↦ F q.1)
        (by fun_prop) (by fun_prop))
  -- Take the values of `F` on `X × {s}`, for a suitable `s`.
  obtain ⟨s, hs⟩ := ((Measure.ae_ae_comm (p := fun x s ↦ ∀ᵐ u ∂ν, F (x, u) = F (x, s)) hm).1
    (Measure.ae_ae_of_ae_prod h₁)).exists
  have hg : Measurable fun x ↦ F (x, s) := by fun_prop
  exact ⟨fun x ↦ F (x, s), hg,
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hF (hg.comp measurable_fst))).2 hs⟩
