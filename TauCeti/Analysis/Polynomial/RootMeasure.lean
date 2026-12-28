/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Multiset.Fintype
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Process.Empirical.Measure

/-!
# Root-counting measures of real polynomials

`Polynomial.rootMeasure` uses `TauCeti.Probability.empiricalFiniteMeasure` to normalize
the zero-counting measure, with multiplicities.
Its weak limits describe the asymptotic distribution of polynomial zeros, for example for
sequences of orthogonal polynomials. `Polynomial.integral_rootMeasure` computes integrals as
finite averages, and `Polynomial.rootMeasure_univ` computes the total mass.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace Polynomial

/-- The average of the Dirac measures at the real roots of `p`, counted with multiplicity.
It is the zero measure when `p.roots` is empty. -/
noncomputable def rootMeasure (p : ℝ[X]) : Measure ℝ :=
  ↑(empiricalFiniteMeasure fun z : p.roots ↦ (z : ℝ))

/-- The measure is the normalized sum of Dirac masses at the roots of `p`.
It is the zero measure when `p.roots` is empty. -/
theorem rootMeasure_eq_inv_card_smul (p : ℝ[X]) :
    p.rootMeasure = (p.roots.card : ℝ≥0∞)⁻¹ • (p.roots.map Measure.dirac).sum := by
  rw [rootMeasure, empiricalFiniteMeasure_toMeasure, ← Finset.smul_sum]
  simp only [Finset.sum_eq_multiset_sum, Multiset.map_univ, Multiset.card_coe]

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
  rw [rootMeasure, integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    div_eq_inv_mul, smul_eq_mul]
  simp only [Finset.sum_eq_multiset_sum, Multiset.map_univ, Multiset.card_coe]

/-- The total mass of `p.rootMeasure` is zero if there are no roots and one otherwise. -/
theorem rootMeasure_univ (p : ℝ[X]) :
    p.rootMeasure Set.univ = if p.roots.card = 0 then 0 else 1 := by
  rw [rootMeasure, ← Multiset.card_coe]
  split_ifs with h
  · have : IsEmpty (↑p.roots) := Fintype.card_eq_zero_iff.mp h
    simp only [empiricalFiniteMeasure_of_isEmpty, FiniteMeasure.toMeasure_zero, FunLike.coe_zero,
      Pi.zero_apply]
  · have : Nonempty (↑p.roots) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
    exact measure_univ

/-- If `p.roots` is nonempty, its root-counting measure has total mass one. -/
theorem isProbabilityMeasure_rootMeasure {p : ℝ[X]} (hp : p.roots ≠ 0) :
    IsProbabilityMeasure p.rootMeasure := by
  have : Nonempty (↑p.roots) := Fintype.card_pos_iff.mp (by
    rw [Multiset.card_coe]
    exact Nat.pos_of_ne_zero (fun h ↦ hp (Multiset.card_eq_zero.mp h)))
  exact isProbabilityMeasure_empiricalFiniteMeasure _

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
  rw [rootMeasure, rootMeasure]
  exact congrArg (fun μ : FiniteMeasure ℝ ↦ (μ : Measure ℝ))
    (empiricalFiniteMeasure_eq_of_map_univ_val_eq (by
      simp only [Multiset.map_univ_coe, roots_C_mul p hc]))

/-- Precomposition by an invertible affine polynomial pushes the root-counting measure forward
under the inverse affine map. -/
theorem rootMeasure_comp_C_mul_X_add_C (p : ℝ[X]) {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    (p.comp (C a * X + C b)).rootMeasure = p.rootMeasure.map (fun x ↦ a⁻¹ * (x - b)) := by
  have hf : Measurable (fun x : ℝ ↦ a⁻¹ * (x - b)) := by fun_prop
  have hr : (p.comp (C a * X + C b)).roots = p.roots.map (fun x ↦ a⁻¹ * (x - b)) := by
    simpa only [Ring.inverse_eq_inv] using p.roots_comp_C_mul_X_add_C a b ha.isUnit
  rw [rootMeasure, rootMeasure, ← FiniteMeasure.toMeasure_map, map_empiricalFiniteMeasure hf]
  exact congrArg (fun μ : FiniteMeasure ℝ ↦ (μ : Measure ℝ))
    (empiricalFiniteMeasure_eq_of_map_univ_val_eq (by
      rw [Multiset.map_univ_coe, Multiset.map_univ_comp_coe, hr]))

end Polynomial
