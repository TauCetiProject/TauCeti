/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Symplectic.Cotangent.Affine
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel

/-!
# The bracket of gauge generators

The sign convention is that the configuration changes by `[α, q] - dα`. Here the
parameter and its derivative are continuous coefficients. Their bracket uses the
product rule. Contracting two cotangent lifts gives the momentum paired with the
variation for this bracket, with no integration by parts.

The fibre bracket is supplied as a continuous bilinear map. Its Lie identities
enter only in computing the bracket of two generators. For background on differentiable
generators, see the reference in `GaugeGenerator.BoundaryBracket`.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace TauCeti.GaugeGenerator

open CotangentField

variable {X L : Type*} [TopologicalSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L]
  (B : L →L[ℝ] L →L[ℝ] L) (α dα β dβ : C(X, L))

/-- The pointwise bracket of the parameters. -/
def bracket (α β : C(X, L)) : C(X, L) :=
  ⟨fun x ↦ B (α x) (β x), (B.continuous.comp α.continuous).clm_apply β.continuous⟩

@[simp] theorem bracket_apply (x : X) : bracket B α β x = B (α x) (β x) :=
  (rfl)

/-- Taking the pointwise bracket commutes with restriction to a subset. -/
theorem bracket_restrict (U : Set X) :
    bracket B (α.restrict U) (β.restrict U) = (bracket B α β).restrict U := by
  ext x
  simp

/-- The spatial derivative of a bracket is the sum of the two product-rule terms. -/
theorem hasDerivAt_bracket {α β : C(ℝ, L)} {a b : L} {x : ℝ}
    (ha : HasDerivAt α a x) (hb : HasDerivAt β b x) :
    HasDerivAt (bracket B α β) (B a (β x) + B (α x) b) x := by
  rw [funext (bracket_apply B α β), add_comm]
  exact B.hasDerivAt_of_bilinear (fun _ ↦ ha) (fun _ ↦ hb)

private theorem action_apply (x : X) : B.compLeftContinuous ℝ X α x = B (α x) :=
  (rfl)

/-- Infinitesimal gauge action, including the contragredient variation of momentum. -/
def variation : Phase X L → Phase X L :=
  lift (B.compLeftContinuous ℝ X α) (-dα)

@[simp] theorem variation_fst (z : Phase X L) (x : X) :
    (variation B α dα z x).1 = B (α x) (z x).1 - dα x := by
  simp only [variation, lift_apply, action_apply, neg_apply, sub_eq_add_neg]

/-- The momentum component is the negative composite with the parameter action. -/
theorem variation_snd_eq_neg_comp (z : Phase X L) (x : X) :
    (variation B α dα z x).2 = -(z x).2.comp (B (α x)) := by
  simp only [variation, lift_apply, action_apply]

@[simp] theorem variation_snd (z : Phase X L) (x : X) (u : L) :
    (variation B α dα z x).2 u = -(z x).2 (B (α x) u) := by
  rw [variation_snd_eq_neg_comp, neg_apply, comp_apply]

/-- The gauge variation preserves spatial regularity of the parameter,
its derivative and the two phase components. -/
theorem contDiff_variation {n : WithTop ℕ∞} {α dα q : C(ℝ, L)} {p : C(ℝ, StrongDual ℝ L)}
    (hα : ContDiff ℝ n α) (hdα : ContDiff ℝ n dα) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (variation B α dα (q.prodMk p)) := by
  have ha := B.contDiff.comp hα
  have h := ((ha.clm_apply hq).sub hdα).prodMk (hp.clm_comp ha).neg
  convert h using 1
  funext x
  apply Prod.ext
  · simp only [variation_fst, ContinuousMap.prod_eval, Function.comp_apply]
  · simp only [variation_snd_eq_neg_comp, ContinuousMap.prod_eval, Function.comp_apply]

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
  [IsFiniteMeasure μ]

/-- The integral of momentum against the gauge variation `[α, q] - dα` of the configuration. -/
def gaugeGenerator : Phase X L → ℝ :=
  generator (B.compLeftContinuous ℝ X α) (-dα) μ

theorem gaugeGenerator_eq_integral (z : Phase X L) :
    gaugeGenerator B α dα μ z = ∫ x, (z x).2 (B (α x) (z x).1 - dα x) ∂μ := by
  rw [gaugeGenerator, generator_eq_integral]
  simp only [action_apply, neg_apply, sub_eq_add_neg]

/-- The integrated gauge generator is smooth in the continuous phase fields. -/
theorem contDiff_gaugeGenerator : ContDiff ℝ ∞ (gaugeGenerator B α dα μ) :=
  contDiff_generator _ _ _

/-- Pairing the gauge variation with a velocity gives the derivative of the generator. -/
theorem hasFDerivAt_gaugeGenerator (z : Phase X L) :
    HasFDerivAt (gaugeGenerator B α dα μ)
      ((strongDualCotangentSymplecticFormL L).integralPairing μ (variation B α dα z)) z :=
  hasFDerivAt_generator _ _ _ _

variable (hB : ∀ a b, B a b = -B b a)
  (hJ : ∀ a b u, B a (B b u) = B (B a b) u + B b (B a u))

include hB hJ

private theorem bracket_variation (a da b db q : L) :
    B a (B b q - db) - B b (B a q - da) = B (B a b) q - (B da b + B a db) := by
  rw [map_sub, map_sub, hJ, hB b da]
  abel

/-- The derivative of the `α` generator along the `β` variation is the generator
of `[α, β]` with derivative coefficient `[dα, β] + [α, dβ]`. -/
theorem fderiv_gaugeGenerator_variation (z : Phase X L) :
    fderiv ℝ (gaugeGenerator B α dα μ) z (variation B β dβ z) =
      gaugeGenerator B (bracket B α β) (bracket B dα β + bracket B α dβ) μ z := by
  rw [(hasFDerivAt_gaugeGenerator _ _ _ _ z).fderiv, integralPairing_apply,
    gaugeGenerator_eq_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [strongDualCotangentSymplecticFormL_apply, strongDualCotangentSymplecticForm_apply,
    variation_snd, variation_snd, variation_fst, variation_fst, neg_sub_neg, ← map_sub,
    bracket_variation B hB hJ]
  simp

end TauCeti.GaugeGenerator
