/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind
-- Reuse the private Heine base and square-root estimates from SecondKind.
import all TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Legendre's equation for the function of the second kind

For complex degree `ν` with `-1 < re ν`, Heine's integral defines `Q_ν(t)` on the real
interval `1 < t`. Its argument derivative is expressed in terms of `Q_ν` and `Q_{ν+1}`.
We also give the divergence form of Legendre's differential equation, as needed for radial
Green functions on the hyperbolic plane.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Chapter II, §2.
* NIST Digital Library of Mathematical Functions, §§14.2, 14.10.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

private abbrev heineBase (t u : ℝ) := t + √(t ^ 2 - 1) * Real.cosh u

private abbrev heineKernel (ν : ℂ) (t u : ℝ) := (heineBase t u : ℂ) ^ (-(ν + 1))

private lemma norm_heineKernel_antitone {ν : ℂ} (hν : -1 ≤ ν.re) {a x : ℝ} (ha : 1 < a)
    (hax : a ≤ x) (u : ℝ) : ‖heineKernel ν x u‖ ≤ ‖heineKernel ν a u‖ := by
  have hbase : heineBase a u ≤ heineBase x u := by
    exact add_le_add hax (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith))
      (Real.cosh_pos u).le)
  simp only [heineKernel, heineBase, norm_cpow_base (ha.trans_le hax), norm_cpow_base ha,
    neg_re, add_re, one_re]
  exact Real.rpow_le_rpow_of_nonpos (base_pos ha u) hbase (by linarith)

private lemma hasDerivAt_heineKernel (ν : ℂ) {t : ℝ} (ht : 1 < t) (u : ℝ) :
    HasDerivAt (fun x ↦ heineKernel ν x u)
      ((ν + 1) / ((t : ℂ) ^ 2 - 1) * (heineKernel (ν + 1) t u - t * heineKernel ν t u)) t := by
  have hpos : 0 < t ^ 2 - 1 := by nlinarith
  have hb := base_pos ht u
  have hbase : HasDerivAt (heineBase · u)
      (1 + t / √(t ^ 2 - 1) * Real.cosh u) t := by
    refine ((hasDerivAt_id' t).add
      (((((hasDerivAt_id' t).pow 2).sub_const 1).sqrt hpos.ne').mul_const _)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
    field_simp
  have hd := (hasStrictDerivAt_cpow_const (c := -(ν + 1))
    (ofReal_mem_slitPlane.mpr hb)).hasDerivAt.comp t hbase.ofReal_comp
  refine hd.congr_deriv ?_
  have hpow : heineKernel ν t u = (heineBase t u : ℂ) * heineKernel (ν + 1) t u := by
    calc
      _ = (heineBase t u : ℂ) ^ (1 + -(ν + 1 + 1)) := by
        unfold heineKernel
        congr 1
        ring
      _ = _ := by rw [cpow_add _ _ (ofReal_ne_zero.mpr hb.ne'), cpow_one]
  rw [hpow]
  simp only [heineKernel, ← neg_add']
  have hr2 : (↑√(t ^ 2 - 1) : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := by
    exact_mod_cast sq_sqrt_sq_sub_one ht
  have hr0 : (↑√(t ^ 2 - 1) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sqrt_sq_sub_one_pos ht).ne'
  have ht0 : (t : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  generalize (↑t + ↑√(t ^ 2 - 1) * cosh ↑u : ℂ) ^ (-(ν + 1 + 1)) = P
  field_simp
  linear_combination (ν + 1) * P * (t : ℂ) * cosh u * hr2

/-- The argument derivative of Heine's Legendre function on `(1, ∞)` (DLMF 14.10.4). -/
theorem hasDerivAt_legendreQ_right {ν : ℂ} (hν : -1 < ν.re) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (legendreQ ν)
      ((ν + 1) / ((t : ℂ) ^ 2 - 1) * (legendreQ (ν + 1) t - t * legendreQ ν t)) t := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  have hν' : -1 < (ν + 1).re := by simp; linarith
  let D (x : ℝ) (u : ℝ) := (ν + 1) / ((x : ℂ) ^ 2 - 1) *
    (heineKernel (ν + 1) x u - x * heineKernel ν x u)
  let B (u : ℝ) := ‖ν + 1‖ / (a ^ 2 - 1) *
    (‖heineKernel (ν + 1) a u‖ + (t + 1) * ‖heineKernel ν a u‖)
  have hInt {μ : ℂ} (hμ : -1 < μ.re) {x : ℝ} (hx : 1 < x) :
      IntegrableOn (heineKernel μ x) (Ioi 0) := integrableOn_legendreQ_integrand hμ hx
  have hDom : ∀ u x, x ∈ Ioo a (t + 1) → ‖D x u‖ ≤ B u := by
    intro u x hx
    have hd : 0 < a ^ 2 - 1 := by nlinarith
    have hdx : a ^ 2 - 1 ≤ x ^ 2 - 1 := by nlinarith [hx.1]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    dsimp only [D, B]
    rw [norm_mul, norm_div, ← ofReal_pow, ← ofReal_one, ← ofReal_sub,
      norm_real, Real.norm_of_nonneg (hd.le.trans hdx)]
    apply mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) hd hdx) _ (norm_nonneg _)
      (by positivity)
    refine (norm_sub_le _ _).trans (add_le_add (norm_heineKernel_antitone hν'.le ha hx.1.le u) ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hx0]
    exact mul_le_mul hx.2.le (norm_heineKernel_antitone hν.le ha hx.1.le u)
      (norm_nonneg _) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := heineKernel ν) (F' := D)
    (μ := volume.restrict (Ioi 0)) (bound := B) (Ioo_mem_nhds hat (lt_add_one t))
    ((lt_mem_nhds ht).mono fun x hx ↦ (hInt hν hx).aestronglyMeasurable) (hInt hν ht)
    ((((hInt hν' ht).sub ((hInt hν ht).const_mul (t : ℂ))).const_mul _).aestronglyMeasurable)
    (ae_of_all _ hDom)
    (((hInt hν' ha).norm.add ((hInt hν ha).norm.const_mul _)).const_mul _)
    (ae_of_all _ fun u _ hx ↦ hasDerivAt_heineKernel ν (ha.trans hx.1) u)
  -- Identify the named kernel with Heine's integrand once, for both degrees.
  have hQ (μ : ℂ) : legendreQ μ = fun x ↦ ∫ u in Ioi (0 : ℝ), heineKernel μ x u :=
    funext (legendreQ_def μ)
  simpa only [hQ, D, integral_const_mul, integral_sub (hInt hν' ht) ((hInt hν ht).const_mul _)]
    using h.2

/-- **Legendre's differential equation** for the function of the second kind in divergence
form. The derivative is taken in the real argument, for every complex degree in the
half-plane of convergence of Heine's integral. -/
theorem hasDerivAt_one_sub_sq_mul_deriv_legendreQ {ν : ℂ} (hν : -1 < ν.re) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ ↦ (1 - (x : ℂ) ^ 2) * deriv (legendreQ ν) x)
      (-(ν * (ν + 1) * legendreQ ν t)) t := by
  have hQ' := ((contDiffAt_legendreQ 2 hν ht).derivWithin (m := 1) (by norm_num)
    ).differentiableAt_one.hasDerivAt
  have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  refine (((hid.fun_pow 2).const_sub 1).mul hQ').congr_deriv ?_
  have h := legendreQ_ode hν ht
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h
  simp
  linear_combination h

end Complex
