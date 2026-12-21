/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.SignCube
public import TauCeti.Probability.RandomSums.AngularProfile
public import TauCeti.Probability.RandomSums.Realization
import Mathlib.Probability.HasLawExists

/-!
# Circular random sums on sign cubes

The coordinate signs, regarded as vectors in the complex supremum-norm space of
functions on an `n`-dimensional sign cube, have Rademacher moment exactly `n`.
For a circular scalar law, the moment of the same synthesis divided by `n`
converges to the mean absolute real projection of one coefficient, at every
finite exponent at least one.

Consequently, a lower comparison multiplier valid for all complex Banach spaces
cannot exceed that mean projection. Testing only these finite sign-cube spaces
already imposes this restriction. The angular profile identity and the Banach-valued
law of large numbers handle unbounded coefficients with a finite moment directly.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 10–14 (comparison of circular coefficients with signs).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace TauCeti

variable {ν : Measure ℂ} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- For a circular law, the normalized moments of its coordinate-sign syntheses
converge to the mean absolute real projection of one coefficient. -/
theorem tendsto_inv_mul_lawNorm_intCast_apply (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hν : MemLp id p ν) (hs : SymmetricLaw ℂ id ν) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ *
      ν.lawNorm p (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)))
      atTop (𝓝 (ENNReal.ofReal (∫ z, |z.re| ∂ν))) := by
  obtain ⟨Ω, m, P, Z, hm, hZ, hi, hP⟩ := exists_iid ℕ ν
  have hmem (i : ℕ) : MemLp (Z i) p P := (hZ i).memLp hν
  have hid (i : ℕ) : IdentDistrib (Z i) (Z 0) P P := (hZ i).identDistrib (hZ 0)
  have hsym : SymmetricLaw ℂ (Z 0) P := hs.of_identDistrib ((hZ 0).identDistrib HasLaw.id)
  have hlim := tendsto_eLpNorm_angularProfile_average hp hp' (hmem 0)
    (fun _ _ hij ↦ hi.indepFun hij) hid hsym
  have hmean : (∫ ω, |(Z 0 ω).re| ∂P) = ∫ z, |z.re| ∂ν :=
    ((hZ 0).identDistrib HasLaw.id).comp
      (by fun_prop : Measurable fun z : ℂ ↦ |z.re|) |>.integral_eq
  rw [hmean] at hlim
  have heq (n : ℕ) : ν.lawNorm p
      (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) =
      eLpNorm (fun ω ↦ ∑ i : Fin n, Complex.angularProfile (Z i ω)) p P := by
    rw [← (hi.precomp Fin.val_injective).eLpNorm_sum_smul_eq_lawNorm
      (fun i : Fin n ↦ hZ i) p]
    exact eLpNorm_congr_norm_ae (by fun_prop)
      (Finset.aestronglyMeasurable_fun_sum _
        fun i _ ↦ (hmem i).angularProfile.aestronglyMeasurable)
      (.of_forall fun ω ↦ (norm_sum_angularProfile_eq_norm_sum_smul_intCast_apply
        (fun i : Fin n ↦ Z i ω)).symm)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [heq]
  have hsum : (fun ω ↦ (n : ℝ)⁻¹ •
      ∑ j ∈ Finset.range n, Complex.angularProfile (Z j ω)) =
      (n : ℝ)⁻¹ • (fun ω ↦ ∑ i : Fin n, Complex.angularProfile (Z i ω)) := by
    funext ω
    rw [Pi.smul_apply, Fin.sum_univ_eq_sum_range (fun j ↦ Complex.angularProfile (Z j ω))]
  rw [hsum]
  simpa only [← ofReal_norm, norm_inv, Real.norm_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn : 0 < (n : ℝ))] using
    eLpNorm_const_smul (n : ℝ)⁻¹
      (fun ω ↦ ∑ i : Fin n, Complex.angularProfile (Z i ω)) p P

/-- A lower circular-law comparison tested just on the complex coordinate-sign
families forces its multiplier to be at most the mean absolute real projection.
In particular, this bounds every multiplier valid on all complex Banach spaces. -/
theorem le_integral_abs_re_of_forall_mul_le_lawNorm_intCast_apply (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hν : MemLp id p ν) (hs : SymmetricLaw ℂ id ν) {a : ℝ≥0∞}
    (ha : ∀ n : ℕ, a * n ≤
      ν.lawNorm p (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ))) :
    a ≤ ENNReal.ofReal (∫ z, |z.re| ∂ν) := by
  apply ge_of_tendsto (tendsto_inv_mul_lawNorm_intCast_apply hp hp' hν hs)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    a = (n : ℝ≥0∞)⁻¹ * (a * n) := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hn0 (by simp), mul_one]
    _ ≤ (n : ℝ≥0∞)⁻¹ * ν.lawNorm p
        (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) := by
      gcongr
      exact ha n

/-- Any lower circular-to-sign multiplier that works for all finite families in the
complex sign-cube spaces is at most the mean absolute real projection of the circular law.
In particular this is necessary for a multiplier valid on all complex Banach spaces. -/
theorem le_integral_abs_re_of_forall_rademacherMoment_le_lawNorm
    {q : ℝ} (hq : 1 ≤ q) (hν : MemLp id (.ofReal q) ν)
    (hs : SymmetricLaw ℂ id ν) {C : ℝ≥0}
    (hC : ∀ (n : ℕ) (x : Fin n → (Fin n → ℤˣ) → ℂ),
      (C : ℝ≥0∞) * ENNReal.ofReal (rademacherMoment q x) ≤ ν.lawNorm (.ofReal q) x) :
    (C : ℝ) ≤ ∫ z, |z.re| ∂ν := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have h := le_integral_abs_re_of_forall_mul_le_lawNorm_intCast_apply
    (by simpa using ENNReal.ofReal_le_ofReal hq) ENNReal.ofReal_ne_top hν hs
    (a := C) fun n ↦ by
      simpa [rademacherMoment_intCast_apply_eq_card hq0] using
        hC n fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z : ℂ ↦ abs_nonneg z.re)).mp
    (by simpa only [ENNReal.ofReal_coe_nnreal] using h)

end TauCeti
