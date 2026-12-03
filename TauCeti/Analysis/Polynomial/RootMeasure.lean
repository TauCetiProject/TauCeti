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

`Polynomial.rootMeasure` is the normalized zero-counting measure, with multiplicities.
Its weak limits describe the asymptotic distribution of polynomial zeros, for example for
sequences of orthogonal polynomials. `Polynomial.integral_rootMeasure` computes integrals as
finite averages, and `Polynomial.rootMeasure_univ` computes the total mass.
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
theorem rootMeasure_eq_inv_card_smul (p : ℝ[X]) :
    p.rootMeasure = (p.roots.card : ℝ≥0∞)⁻¹ • (p.roots.map Measure.dirac).sum :=
  rootMeasure.eq_def p

open Classical in
/-- The mass assigned to `s` is the fraction of root entries that belong to `s`. -/
@[simp] theorem rootMeasure_apply (p : ℝ[X]) (s : Set ℝ) :
    p.rootMeasure s = ((p.roots.filter (· ∈ s)).card : ℝ≥0∞) / p.roots.card := by
  rw [rootMeasure_eq_inv_card_smul, _root_.smul_apply, smul_eq_mul,
    Multiset.measure_apply_sum_map_dirac]
  rw [div_eq_mul_inv, mul_comm]

/-- The integral of `f` against `p.rootMeasure` is its average over `p.roots`, with multiplicity.
Both sides are zero when the multiset of roots is empty. -/
@[simp] theorem integral_rootMeasure (p : ℝ[X]) (f : ℝ → ℝ) :
    ∫ x, f x ∂p.rootMeasure = (p.roots.map f).sum / p.roots.card := by
  rw [rootMeasure_eq_inv_card_smul, integral_smul_measure, Multiset.integral_sum_map_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact (div_eq_inv_mul _ _).symm

/-- The total mass of `p.rootMeasure` is zero if there are no roots and one otherwise. -/
theorem rootMeasure_univ (p : ℝ[X]) :
    p.rootMeasure Set.univ = if p.roots.card = 0 then 0 else 1 := by
  rw [rootMeasure_eq_inv_card_smul, _root_.smul_apply, smul_eq_mul,
    Multiset.measure_univ_sum_map_dirac]
  by_cases hcard : p.roots.card = 0
  · simp [hcard]
  · rw [ite_eq_right hcard]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _)

/-- If `p.roots` is nonempty, its root-counting measure has total mass one. -/
theorem isProbabilityMeasure_rootMeasure {p : ℝ[X]} (hp : p.roots ≠ 0) :
    IsProbabilityMeasure p.rootMeasure := by
  have hcard : p.roots.card ≠ 0 := fun h ↦ hp (Multiset.card_eq_zero.mp h)
  exact ⟨p.rootMeasure_univ.trans (ite_eq_right hcard)⟩

/-- Every polynomial root measure is zero or a probability measure. -/
instance (p : ℝ[X]) : IsZeroOrProbabilityMeasure p.rootMeasure := by
  rw [isZeroOrProbabilityMeasure_iff]
  rw [p.rootMeasure_univ]
  split_ifs <;> simp

/-- The root-counting measure vanishes exactly when the multiset of roots is empty. -/
@[simp] theorem rootMeasure_eq_zero_iff (p : ℝ[X]) : p.rootMeasure = 0 ↔ p.roots = 0 := by
  rw [← Measure.measure_univ_eq_zero, rootMeasure_univ]
  rw [← Multiset.card_eq_zero]
  split_ifs <;> simp_all

/-- Constant polynomials have zero root-counting measure. -/
@[simp] theorem rootMeasure_C (c : ℝ) : (C c).rootMeasure = 0 :=
  (rootMeasure_eq_zero_iff _).mpr (roots_C c)

/-- The zero polynomial has zero root-counting measure. -/
@[simp] theorem rootMeasure_zero : (0 : ℝ[X]).rootMeasure = 0 :=
  (rootMeasure_eq_zero_iff _).mpr roots_zero

/-- Multiplication by a nonzero constant leaves the root-counting measure unchanged. -/
@[simp] theorem rootMeasure_C_mul (p : ℝ[X]) {c : ℝ} (hc : c ≠ 0) :
    (C c * p).rootMeasure = p.rootMeasure := by
  simp only [rootMeasure_eq_inv_card_smul, roots_C_mul p hc]

/-- Precomposition by an invertible affine polynomial pushes the root-counting measure forward
under the inverse affine map. -/
theorem rootMeasure_comp_affine (p : ℝ[X]) {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    (p.comp (C a * X + C b)).rootMeasure = p.rootMeasure.map (fun x ↦ a⁻¹ * (x - b)) := by
  classical
  have hf : Measurable (fun x : ℝ ↦ a⁻¹ * (x - b)) := by fun_prop
  have hr : (p.comp (C a * X + C b)).roots = p.roots.map (fun x ↦ a⁻¹ * (x - b)) := by
    simpa only [Ring.inverse_eq_inv] using p.roots_comp_C_mul_X_add_C a b ha.isUnit
  ext s hs
  rw [Measure.map_apply hf hs, rootMeasure_apply, rootMeasure_apply, hr, Multiset.filter_map]
  simp only [Multiset.card_map, Function.comp_apply, Set.mem_preimage]

end Polynomial
