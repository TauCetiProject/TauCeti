/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Root-counting measures of real polynomials

`Polynomial.rootMeasure` averages the Dirac measures at the entries of `Polynomial.roots`,
counting multiplicity. `Polynomial.integral_rootMeasure` expresses integration as a finite average
using `Multiset.integral_sum_map_dirac`. `Polynomial.rootMeasure_univ` computes the total mass, and
`Polynomial.isProbabilityMeasure_rootMeasure` gives
normalization for a nonempty multiset of roots.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Polynomial

/-- The average of the Dirac measures at the real roots of `p`, counted with multiplicity.
It is the zero measure when `p.roots` is empty. -/
noncomputable def rootMeasure (p : ℝ[X]) : Measure ℝ :=
  (p.roots.card : ℝ≥0∞)⁻¹ • (p.roots.map Measure.dirac).sum

/-- The measure is the normalized sum of Dirac masses at the roots of `p`.
It is the zero measure when `p.roots` is empty. -/
@[simp] theorem rootMeasure_def (p : ℝ[X]) :
    p.rootMeasure = (p.roots.card : ℝ≥0∞)⁻¹ • (p.roots.map Measure.dirac).sum := by
  simp only [rootMeasure]

/-- The integral of `f` against `p.rootMeasure` is its average over `p.roots`, with multiplicity.
Both sides are zero when the multiset of roots is empty. -/
theorem integral_rootMeasure (p : ℝ[X]) (f : ℝ → ℝ) :
    ∫ x, f x ∂p.rootMeasure = (p.roots.map f).sum / p.roots.card := by
  have hsum : ∫ x, f x ∂(p.roots.map Measure.dirac).sum = (p.roots.map f).sum :=
    Multiset.integral_sum_map_dirac p.roots f
  rw [rootMeasure_def, integral_smul_measure, hsum, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact (div_eq_inv_mul _ _).symm

/-- The total mass of `p.rootMeasure` is zero if there are no roots and one otherwise. -/
theorem rootMeasure_univ (p : ℝ[X]) :
    p.rootMeasure Set.univ = if p.roots.card = 0 then 0 else 1 := by
  rw [rootMeasure_def, _root_.smul_apply, smul_eq_mul, Multiset.measure_univ_sum_map_dirac]
  by_cases hcard : p.roots.card = 0
  · simp [hcard]
  · rw [ite_eq_right hcard]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _)

/-- If `p.roots` is nonempty, its root-counting measure has total mass one. -/
theorem isProbabilityMeasure_rootMeasure {p : ℝ[X]} (hp : p.roots ≠ 0) :
    IsProbabilityMeasure p.rootMeasure := by
  have hcard : p.roots.card ≠ 0 := fun h ↦ hp (Multiset.card_eq_zero.mp h)
  exact ⟨p.rootMeasure_univ.trans (ite_eq_right hcard)⟩

end Polynomial
