/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.NumberTheory.ModularForms.DedekindEta.LogPeriod.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Discriminant

/-!
# The logarithmic period through the area and the discriminant

If the lattice `Λ` of a period pair is `c (ℤ τ + ℤ)`, the logarithmic period
`log (4 π Im τ |η(τ)|⁴)` of `ℤ τ + ℤ` is `log (A / π) + log |Δ(Λ)| / 6`, where `A` is the covolume
of `Λ` and `Δ(Λ) = g₂³ - 27 g₃²` the discriminant of its Weierstrass curve
(`UpperHalfPlane.logPeriod_eq_of_lattice_eq`).
-/

public section

open scoped Real UpperHalfPlane

namespace UpperHalfPlane

/-- **The logarithmic period through the area and the discriminant.** If the lattice of `L` is
`c (ℤ τ + ℤ)`, then `log (4 π Im τ |η(τ)|⁴) = log (A / π) + log |Δ| / 6`, where `A` is the covolume
of the lattice and `Δ = g₂³ - 27 g₃²` the discriminant of its Weierstrass curve. -/
theorem logPeriod_eq_of_lattice_eq {L : PeriodPair} {c : ℂˣ} {τ : ℍ}
    (h : L.lattice = (c • τ.periodPair).lattice) :
    logPeriod τ = Real.log (ZLattice.covolume L.lattice / π) +
      Real.log ‖L.weierstrassCurve.Δ‖ / 6 := by
  have hA := ZLattice.covolume_pos L.lattice
  have hφ := discriminantPeterssonMetric_pos τ
  -- `‖Δ‖ A⁶` is the homothety invariant `(2 π)¹² φ(τ)` of `ℤ τ + ℤ`.
  have hΔA : ‖L.weierstrassCurve.Δ‖ * ZLattice.covolume L.lattice ^ 6 =
      (2 * π) ^ 12 * τ.discriminantPeterssonMetric := by
    rw [PeriodPair.weierstrassCurve_eq_of_lattice_eq h, h,
      PeriodPair.norm_weierstrassCurve_Δ_smul_mul_covolume_pow,
      norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow]
  have hΔ : 0 < ‖L.weierstrassCurve.Δ‖ := by
    refine pos_of_mul_pos_left (b := ZLattice.covolume L.lattice ^ 6) ?_ (by positivity)
    rw [hΔA]
    positivity
  have hlog := congrArg Real.log hΔA
  rw [Real.log_mul hΔ.ne' (by positivity), Real.log_mul (by positivity) hφ.ne', Real.log_pow,
    Real.log_pow, Real.log_mul two_ne_zero Real.pi_pos.ne'] at hlog
  rw [logPeriod_eq_log_discriminantPeterssonMetric, Real.log_div hA.ne' Real.pi_pos.ne',
    Real.log_mul four_ne_zero Real.pi_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast at hlog ⊢
  linarith

end UpperHalfPlane
