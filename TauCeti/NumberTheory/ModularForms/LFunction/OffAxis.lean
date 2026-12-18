/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Conjugate
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.LSeries.Shift

/-!
# Conjugation at a fixed height for modular L-functions

For a cusp form `f` of level `Γ₁(N)` and a fixed complex shift `s`, compare the L-value of
the conjugate form at `s + x` with the conjugate of the L-value of `f` at the same point.
As the real variable `x` tends to infinity, multiplying the difference by `2^x` isolates the
terms `conj(a₂) / 2^s` and `conj(a₂) / 2^(conj s)`. In particular, when `a₂ ≠ 0` and `2^s`
is nonreal, the two L-values differ for all sufficiently large `x`.
-/

public section

open Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open scoped ComplexConjugate

/-- The second Fourier coefficient measures the discrepancy between conjugating the cusp form
and conjugating its L-value along a horizontal ray. -/
theorem CuspForm.tendsto_two_cpow_mul_L_conj_sub {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (s : ℂ) :
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) *
      (ModularForm.L hk (CuspForm.conj (Gamma1_map_le_conjAct_inv_J N) f) (s + x) -
        conj (ModularForm.L hk f (s + x)))) atTop
      (𝓝 (conj ((qExpansion 1 f).coeff 2) / (2 : ℂ) ^ s -
        conj ((qExpansion 1 f).coeff 2) / (2 : ℂ) ^ conj s)) := by
  let a := fun n ↦ (qExpansion 1 f).coeff n
  let g := CuspForm.conj (Gamma1_map_le_conjAct_inv_J N) f
  have hg : (fun n ↦ (qExpansion 1 g).coeff n) = star a := by
    ext n
    rw [CuspForm.qExpansion_conj one_pos (one_mem_strictPeriods_Gamma1_map N),
      PowerSeries.coeff_map, Pi.star_apply, Complex.star_def]
  have ha : LSeries.abscissaOfAbsConv (star a) < ⊤ := by
    rw [TauCeti.LSeries.abscissaOfAbsConv_star]
    simpa [a] using (CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt
      (EReal.coe_lt_top _)
  have hlim := TauCeti.LSeries.tendsto_two_cpow_mul_sub ha s (conj s)
  simp only [Pi.star_apply, Complex.star_def, a] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop ((k : ℝ) / 2 + 1 - s.re)] with x hx
  have hx' : (k : ℝ) / 2 + 1 < (s + x).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact sub_lt_iff_lt_add'.mp hx
  have he (u : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
      LSeries (fun n ↦ (qExpansion 1 u).coeff n) (s + x) =
        ModularForm.L hk u (s + x) := by
    simpa using CuspForm.LSeries_qExpansion_coeff_eq hk u hx'
  rw [← Complex.conj_ofReal x, ← map_add, TauCeti.LSeries.LSeries_star]
  simp only [Complex.conj_ofReal, ← hg, he, Complex.star_def, a, g]
