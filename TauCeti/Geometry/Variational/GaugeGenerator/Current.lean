/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Variational.GaugeGenerator.Affine
import Mathlib.Tactic.Abel

/-!
# The bracket of gauge generators

The sign convention is that the configuration changes by `[α, q] - dα`. Here the
parameter and its derivative are continuous coefficients. Their bracket uses the
product rule. Contracting two cotangent lifts gives the momentum paired with the
variation for this bracket, with no integration by parts.

The fibre bracket is supplied as a continuous bilinear map. Its Lie identities
enter only in computing the bracket of two generators.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace TauCeti.GaugeGenerator

variable {X L : Type*} [TopologicalSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L]
  (B : L →L[ℝ] L →L[ℝ] L) (α dα β dβ : C(X, L))

/-- The pointwise bracket of the parameters. -/
def bracket (α β : C(X, L)) : C(X, L) :=
  ⟨fun x ↦ B (α x) (β x), (B.continuous.comp α.continuous).clm_apply β.continuous⟩

@[simp] theorem bracket_apply (x : X) : bracket B α β x = B (α x) (β x) :=
  (rfl)

/-- Infinitesimal gauge action, including the contragredient variation of momentum. -/
def variation : Phase X L → Phase X L :=
  lift (B.compLeftContinuous ℝ X α) (-dα)

theorem variation_fst (z : Phase X L) (x : X) :
    (variation B α dα z x).1 = B (α x) (z x).1 - dα x := by
  rw [variation, lift_apply, sub_eq_add_neg]
  rfl

theorem variation_snd (z : Phase X L) (x : X) (u : L) :
    (variation B α dα z x).2 u = -(z x).2 (B (α x) u) := by
  rw [variation, lift_apply]
  rfl

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
  [IsFiniteMeasure μ]

/-- The charge with the parameter convention `δq = -dα - [q, α]`. -/
def current : Phase X L → ℝ :=
  generator (B.compLeftContinuous ℝ X α) (-dα) μ

theorem current_eq_integral (z : Phase X L) :
    current B α dα μ z = ∫ x, (z x).2 (B (α x) (z x).1 - dα x) ∂μ := by
  rw [current, generator_eq_integral]
  simp only [sub_eq_add_neg]
  rfl

theorem contDiff_current : ContDiff ℝ ∞ (current B α dα μ) :=
  contDiff_generator _ _ _

theorem hasFDerivAt_current (z : Phase X L) :
    HasFDerivAt (current B α dα μ)
      ((strongDualCotangentSymplecticFormL L).integralPairing μ (variation B α dα z)) z :=
  hasFDerivAt_generator _ _ _ _

variable (hB : ∀ a b, B a b = -B b a)
  (hJ : ∀ a b u, B a (B b u) = B (B a b) u + B b (B a u))

include hB hJ

private theorem bracket_variation (a da b db q : L) :
    B a (B b q - db) - B b (B a q - da) = B (B a b) q - (B da b + B a db) := by
  rw [map_sub, map_sub, hJ, hB b da]
  abel

/-- With the right Hamiltonian action, the bracket has the parameter order `[α, β]`. -/
theorem fderiv_current_variation (z : Phase X L) :
    fderiv ℝ (current B α dα μ) z (variation B β dβ z) =
      current B (bracket B α β) (bracket B dα β + bracket B α dβ) μ z := by
  rw [(hasFDerivAt_current _ _ _ _ z).fderiv, integralPairing_apply, current_eq_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [strongDualCotangentSymplecticFormL_apply, strongDualCotangentSymplecticForm_apply,
    variation_snd, variation_snd, variation_fst, variation_fst, neg_sub_neg, ← map_sub,
    bracket_variation B hB hJ]
  simp

end TauCeti.GaugeGenerator
