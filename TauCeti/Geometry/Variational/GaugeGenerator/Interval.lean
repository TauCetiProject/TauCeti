/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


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
We require derivatives only in the interior.

## References

* T. Regge and C. Teitelboim, *Role of surface integrals in the Hamiltonian
  formulation of general relativity*, Ann. Phys. **88** (1974), 286–318,
  DOI 10.1016/0003-4916(74)90404-7.

The calculation here adapts their surface-term method to a one-dimensional gauge system.
The power tests for the endpoints in `GaugeGenerator.Trace` are specific to this model.
-/

public section

noncomputable section

open MeasureTheory Set ContinuousLinearMap unitInterval

namespace TauCeti.GaugeGenerator

open CotangentField

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- A real covector given by the left endpoint pairing minus the right endpoint pairing. -/
def surface (α : C(I, L)) : Phase I L →L[ℝ] ℝ where
  toFun z := (z 0).2 (α 0) - (z 1).2 (α 1)
  map_add' z v := by simp; abel
  map_smul' c z := by simp [mul_sub]
  cont := by fun_prop

@[simp] theorem surface_apply (α : C(I, L)) (z : Phase I L) :
    surface α z = (z 0).2 (α 0) - (z 1).2 (α 1) :=
  (rfl)

variable (B : L →L[ℝ] L →L[ℝ] L)

/-- The Gauss covector, acting by `u ↦ p' u + p [u, q]`. -/
def gauss (q : L) (p dp : StrongDual ℝ L) : StrongDual ℝ L :=
  dp + p.comp (B.flip q)

@[simp] theorem gauss_apply (q : L) (p dp : StrongDual ℝ L) (a : L) :
    gauss B q p dp a = dp a + p (B a q) :=
  (rfl)

variable (α dα q : C(ℝ, L)) (p dp : C(ℝ, StrongDual ℝ L))

/-- Smeared Gauss expression with the momentum derivative `dp`. -/
def bulk : ℝ :=
  ∫ x in (0 : ℝ)..1, gauss B (q x) (p x) (dp x) (α x)

theorem bulk_eq_integral :
    bulk B α q p dp = ∫ x in (0 : ℝ)..1, gauss B (q x) (p x) (dp x) (α x) :=
  (rfl)

/-- The phase field on the unit interval combining configuration `q` and momentum `p`. -/
def onInterval : Phase I L :=
  ⟨fun x ↦ (q x, p x), (q.continuous.prodMk p.continuous).comp continuous_subtypeVal⟩

@[simp] theorem onInterval_apply (x : I) : onInterval q p x = (q x, p x) :=
  (rfl)

/-- Restricting the sum of two phase fields gives the sum of their restrictions. -/
theorem onInterval_add (v : C(ℝ, L)) (w : C(ℝ, StrongDual ℝ L)) :
    onInterval (q + v) (p + w) = onInterval q p + onInterval v w := by
  apply ContinuousMap.ext
  intro x
  simp only [onInterval_apply, add_apply, Prod.mk_add_mk]

/-- Restricting both scaled components scales the resulting phase field. -/
theorem onInterval_smul (t : ℝ) :
    onInterval (t • q) (t • p) = t • onInterval q p := by
  apply ContinuousMap.ext
  intro x
  simp only [onInterval_apply, smul_apply, Prod.smul_mk]

/-- The gauge variation commutes with restriction to the interval. -/
theorem variation_restrict :
    variation B (α.restrict I) (dα.restrict I) (onInterval q p) =
      (variation B α dα (q.prodMk p)).restrict I := by
  apply ContinuousMap.ext
  intro x
  apply Prod.ext
  · simp only [ContinuousMap.restrict_apply, variation_fst, onInterval_apply,
      ContinuousMap.prod_eval]
  · simp only [ContinuousMap.restrict_apply, variation_snd_eq_neg_comp, onInterval_apply,
      ContinuousMap.prod_eval]

/-- The generator on restricted phase data is an interval integral. -/
theorem gaugeGenerator_onInterval :
    gaugeGenerator B (α.restrict I) (dα.restrict I) volume (onInterval q p) =
      ∫ x in (0 : ℝ)..1, p x (B (α x) (q x) - dα x) := by
  rw [gaugeGenerator_eq_integral, intervalIntegral_eq_integral_unitInterval]
  simp only [onInterval_apply, ContinuousMap.restrict_apply]

/-- The difference between the bulk and the generator is independent of the
configuration. The derivative slots need not come from differentiable fields. -/
theorem bulk_sub_gaugeGenerator :
    bulk B α q p dp - gaugeGenerator B (α.restrict I) (dα.restrict I) volume (onInterval q p) =
      ∫ x in (0 : ℝ)..1, dp x (α x) + p x (dα x) := by
  have H : Continuous fun x ↦ B (α x) (q x) :=
    (B.continuous.comp α.continuous).clm_apply q.continuous
  have h₁ : Continuous fun x ↦ dp x (α x) + p x (B (α x) (q x)) :=
    (dp.continuous.clm_apply α.continuous).add (p.continuous.clm_apply H)
  have h₂ : Continuous fun x ↦ p x (B (α x) (q x) - dα x) :=
    p.continuous.clm_apply (H.sub dα.continuous)
  rw [gaugeGenerator_onInterval, bulk_eq_integral]
  simp only [gauss_apply]
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  simp only [map_sub, add_sub_assoc, sub_sub_cancel]

variable (hα : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt α (dα x) x)
  (hp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt p (dp x) x)

include hα hp in
/-- The bulk and the signed surface term give the order-zero generator. -/
theorem bulk_add_surface :
    bulk B α q p dp + surface (α.restrict I) (onInterval q p) =
      gaugeGenerator B (α.restrict I) (dα.restrict I) volume (onInterval q p) := by
  have h : bulk B α q p dp - gaugeGenerator B (α.restrict I) (dα.restrict I) volume
      (onInterval q p) = p 1 (α 1) - p 0 (α 0) := by
    rw [bulk_sub_gaugeGenerator]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (p.continuous.clm_apply α.continuous).continuousOn
      (fun x hx ↦ (hp x hx).clm_apply (hα x hx))
      (((dp.continuous.clm_apply α.continuous).add
        (p.continuous.clm_apply dα.continuous)).intervalIntegrable _ _)
  rw [surface_apply, onInterval_apply, onInterval_apply, ContinuousMap.restrict_apply,
    ContinuousMap.restrict_apply]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  rw [sub_eq_iff_eq_add.mp h]
  abel

/-- The bulk vanishes when the Gauss covector is zero throughout the interval. -/
theorem bulk_eq_zero_of_gauss_eq_zero
    (h : ∀ x ∈ I, gauss B (q x) (p x) (dp x) = 0) : bulk B α q p dp = 0 := by
  rw [bulk_eq_integral, intervalIntegral_eq_integral_unitInterval]
  refine (integral_congr_ae ?_).trans (integral_zero I ℝ)
  filter_upwards with x
  exact congrArg (fun u : StrongDual ℝ L ↦ u (α x)) (h x x.property)

include hα hp in
/-- On Gauss data the generator is the signed endpoint pairing. -/
theorem gaugeGenerator_eq_surface_of_gauss_eq_zero
    (h : ∀ x ∈ I, gauss B (q x) (p x) (dp x) = 0) :
    gaugeGenerator B (α.restrict I) (dα.restrict I) volume (onInterval q p) =
      surface (α.restrict I) (onInterval q p) := by
  rw [← bulk_add_surface B α dα q p dp hα hp]
  rw [bulk_eq_zero_of_gauss_eq_zero _ _ _ _ _ h, zero_add]

end TauCeti.GaugeGenerator
