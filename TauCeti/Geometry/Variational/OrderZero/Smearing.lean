/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Linear
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual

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

omit [NormedSpace ℝ S] in
private theorem compact_generator (ka : HasCompactSupport a) (ku : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ (u x, -a x)) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  filter_upwards [hasCompactSupport_iff_eventuallyEq.mp ka,
    hasCompactSupport_iff_eventuallyEq.mp ku] with x ha hu
  change a x = 0 at ha
  change u x = 0 at hu
  exact Prod.ext hu (neg_eq_zero.mpr ha)

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ V] [MeasurableSpace S]
  [OpensMeasurableSpace S] (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {b : S → V × StrongDual ℝ V} (hne : (sections b).Nonempty)
  (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
  (hu : ContDiff ℝ ∞ u) (ku : HasCompactSupport u)

/-- Simultaneous smearing of the position and momentum on a linear cotangent fibre. -/
def cotangentProbe : admissible μ hne :=
  smear strongDualCotangentSymplecticForm (hu.prodMk ha.neg) μ hne (compact_generator ka ku)

variable {μ hne}

theorem cotangentProbe_apply (t : sections b) :
    (cotangentProbe μ hne ha ka hu ku).val.val t =
      ∫ x, a x (t.val x).1 + (t.val x).2 (u x) ∂μ := by
  rw [cotangentProbe, smear_apply]
  apply integral_congr_ae
  filter_upwards with x
  refine (strongDualCotangentSymplecticForm_apply (u x, -a x) (t.val x)).trans ?_
  change (t.val x).2 (u x) - -(a x (t.val x).1) = _
  rw [sub_neg_eq_add, add_comm]

theorem hamiltonianField_cotangentProbe (s : S → V × StrongDual ℝ V) :
    hamiltonianField strongDualCotangentSymplecticForm
      (cotangentProbe μ hne ha ka hu ku).val hne s = fun x ↦ (u x, -a x) :=
  hamiltonianField_smear _ (hu.prodMk ha.neg) (compact_generator ka ku) s

theorem bracket_cotangentProbe (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)
    (hw : ContDiff ℝ ∞ w) (kw : HasCompactSupport w) (t : sections b) :
    (bracket strongDualCotangentSymplecticForm (cotangentProbe μ hne ha ka hu ku)
      (cotangentProbe μ hne hc kc hw kw)).val.val t =
      ∫ x, a x (w x) - c x (u x) ∂μ := by
  rw [cotangentProbe, cotangentProbe, bracket_smear_smear]
  apply integral_congr_ae
  filter_upwards with x
  refine (strongDualCotangentSymplecticForm_apply (u x, -a x) (w x, -c x)).trans ?_
  change -(c x (u x)) - -(a x (w x)) = _
  rw [neg_sub_neg]

end TauCeti.OrderZero
