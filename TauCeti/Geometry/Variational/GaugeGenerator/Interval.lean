/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Calculus.Deriv.Mul
public import TauCeti.Geometry.Variational.GaugeGenerator.Current
public import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic.Abel

/-!
# The Gauss functional on a spatial interval

Use the coordinate density on the unit interval, with no endpoint restriction on the
parameter or on the momentum. The smeared Gauss expression contains a spatial derivative
of momentum. Adding the signed endpoint term eliminates it. The resulting integral has
a smooth extension to continuous phase data.

The spatial derivatives below are supplied on the interval by ambient representatives.
Only the restrictions of the phase fields and parameter jets occur in the final integral.
-/

public section

noncomputable section

open MeasureTheory Set ContinuousLinearMap unitInterval

namespace TauCeti.GaugeGenerator

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- A real covector given by the left endpoint pairing minus the right endpoint pairing. -/
def surface (α : C(I, L)) : Phase I L →L[ℝ] ℝ where
  toFun z := (z 0).2 (α 0) - (z 1).2 (α 1)
  map_add' z v := by simp; abel
  map_smul' c z := by simp [mul_sub]
  cont := by fun_prop

theorem surface_apply (α : C(I, L)) (z : Phase I L) :
    surface α z = (z 0).2 (α 0) - (z 1).2 (α 1) :=
  (rfl)

variable (B : L →L[ℝ] L →L[ℝ] L)

/-- The Gauss covector, acting by `u ↦ p' u + p [u, q]`. -/
def gauss (q : L) (p dp : StrongDual ℝ L) : StrongDual ℝ L :=
  dp + p.comp (B.flip q)

theorem gauss_apply (q : L) (p dp : StrongDual ℝ L) (a : L) :
    gauss B q p dp a = dp a + p (B a q) :=
  (rfl)

variable (α dα q : C(ℝ, L)) (p dp : C(ℝ, StrongDual ℝ L))

/-- Smeared Gauss expression with the momentum derivative `dp`. -/
def bulk : ℝ :=
  ∫ x in (0 : ℝ)..1, gauss B (q x) (p x) (dp x) (α x)

theorem bulk_eq_integral :
    bulk B α q p dp = ∫ x in (0 : ℝ)..1, gauss B (q x) (p x) (dp x) (α x) :=
  (rfl)

/-- A spatial field restricted to the interval. -/
def onInterval : Phase I L :=
  ⟨fun x ↦ (q x, p x), (q.continuous.prodMk p.continuous).comp continuous_subtypeVal⟩

theorem onInterval_apply (x : I) : onInterval q p x = (q x, p x) :=
  (rfl)

theorem current_onInterval :
    current B (α.restrict I) (dα.restrict I) volume (onInterval q p) =
      ∫ x in (0 : ℝ)..1, p x (B (α x) (q x) - dα x) := by
  rw [current_eq_integral, intervalIntegral_eq_integral_unitInterval]
  simp only [onInterval_apply, ContinuousMap.restrict_apply]

variable (hα : ∀ x ∈ I, HasDerivAt α (dα x) x) (hp : ∀ x ∈ I, HasDerivAt p (dp x) x)

include hα hp in
/-- The bulk and the signed surface term give the order-zero generator. -/
theorem bulk_add_surface :
    bulk B α q p dp + surface (α.restrict I) (onInterval q p) =
      current B (α.restrict I) (dα.restrict I) volume (onInterval q p) := by
  have H : Continuous fun x ↦ B (α x) (q x) :=
    (B.continuous.comp α.continuous).clm_apply q.continuous
  have h₁ : Continuous fun x ↦ dp x (α x) + p x (B (α x) (q x)) :=
    (dp.continuous.clm_apply α.continuous).add (p.continuous.clm_apply H)
  have h₂ : Continuous fun x ↦ p x (B (α x) (q x) - dα x) :=
    p.continuous.clm_apply (H.sub dα.continuous)
  have h : bulk B α q p dp - current B (α.restrict I) (dα.restrict I) volume
      (onInterval q p) = p 1 (α 1) - p 0 (α 0) := by
    rw [current_onInterval, bulk_eq_integral]
    simp only [gauss_apply]
    rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ p x (α x)) ?_
      ((h₁.sub h₂).intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [map_sub, add_sub_assoc, sub_sub_cancel]
    exact (hp x hx).clm_apply (hα x hx)
  rw [surface_apply, onInterval_apply, onInterval_apply, ContinuousMap.restrict_apply,
    ContinuousMap.restrict_apply]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem bulk_eq_zero_of_gauss_zero
    (h : ∀ x ∈ I, gauss B (q x) (p x) (dp x) = 0) : bulk B α q p dp = 0 := by
  rw [bulk_eq_integral, intervalIntegral_eq_integral_unitInterval]
  refine (integral_congr_ae ?_).trans (integral_zero I ℝ)
  filter_upwards with x
  exact congrArg (fun u : StrongDual ℝ L ↦ u (α x)) (h x x.property)

include hα hp in
theorem current_eq_surface_of_gauss_zero
    (h : ∀ x ∈ I, gauss B (q x) (p x) (dp x) = 0) :
    current B (α.restrict I) (dα.restrict I) volume (onInterval q p) =
      surface (α.restrict I) (onInterval q p) := by
  rw [← bulk_add_surface B α dα q p dp hα hp]
  rw [bulk_eq_zero_of_gauss_zero _ _ _ _ _ h, zero_add]

end TauCeti.GaugeGenerator
