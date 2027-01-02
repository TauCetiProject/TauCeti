/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Linear
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
import Mathlib.Tactic.Ring

/-!
# Smeared position and momentum

A test covector `a` smears the position, a test vector `u` smears the
momentum. Keeping both slots in one observable gives the mixed and the two
same-kind brackets by setting the unused weights to zero. The formula uses
the natural pairing and requires no inner product on the configuration space.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a c : S → StrongDual ℝ V} {u w : S → V}

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ V] [MeasurableSpace S]
  [OpensMeasurableSpace S] (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {b : S → V × StrongDual ℝ V} (hne : (sections b).Nonempty)
  (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
  (hu : ContDiff ℝ ∞ u) (ku : HasCompactSupport u)

/-- Simultaneous smearing of the position and momentum on a linear cotangent fibre. -/
def cotangentSmear : admissible μ hne :=
  smear strongDualCotangentSymplecticForm (hu.prodMk ha.neg) μ hne
    (ku.comp₂_left ka (m := fun u a ↦ (u, -a)) (by simp))

variable {μ hne}

/-- The smearing is the integral of position paired with `a` and momentum paired with `u`. -/
@[simp] theorem cotangentSmear_apply (t : sections b) :
    (cotangentSmear μ hne ha ka hu ku).val.val t =
      ∫ x, a x (t.val x).1 + (t.val x).2 (u x) ∂μ := by
  rw [cotangentSmear, smear_apply]
  apply integral_congr_ae
  filter_upwards with x
  simp only [strongDualCotangentSymplecticForm_apply, _root_.neg_apply]
  ring

/-- The Hamiltonian field of the smearing translates position by `u` and momentum by `-a`. -/
@[simp] theorem hamiltonianField_cotangentSmear (s : S → V × StrongDual ℝ V) :
    hamiltonianField strongDualCotangentSymplecticForm
      (cotangentSmear μ hne ha ka hu ku).val hne s = fun x ↦ (u x, -a x) :=
  hamiltonianField_smear _ (hu.prodMk ha.neg)
    (ku.comp₂_left ka (m := fun u a ↦ (u, -a)) (by simp)) s

/-- The bracket of the two smearings is the constant functional `∫ a(w) − c(u)`. -/
theorem bracket_cotangentSmear (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)
    (hw : ContDiff ℝ ∞ w) (kw : HasCompactSupport w) (t : sections b) :
    (bracket strongDualCotangentSymplecticForm (cotangentSmear μ hne ha ka hu ku)
      (cotangentSmear μ hne hc kc hw kw)).val.val t =
      ∫ x, a x (w x) - c x (u x) ∂μ := by
  rw [cotangentSmear, cotangentSmear, bracket_smear_smear]
  apply integral_congr_ae
  filter_upwards with x
  simp only [strongDualCotangentSymplecticForm_apply, _root_.neg_apply]
  ring

end TauCeti.OrderZero
