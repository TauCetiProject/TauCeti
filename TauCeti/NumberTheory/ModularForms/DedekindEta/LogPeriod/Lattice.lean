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
  have hη : 0 < ‖ModularForm.eta (τ : ℂ)‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ.im_pos)
  have hA := ZLattice.covolume_pos L.lattice
  -- `‖Δ‖ A⁶` is the homothety invariant of `ℤ τ + ℤ`, with `Δ(τ) = η(τ)²⁴`.
  have hΔA : ‖L.weierstrassCurve.Δ‖ * ZLattice.covolume L.lattice ^ 6 =
      (2 * π) ^ 12 * (‖ModularForm.eta (τ : ℂ)‖ ^ 24 * τ.im ^ 6) := by
    rw [PeriodPair.weierstrassCurve_eq_of_lattice_eq h]
    simp only [h, PeriodPair.norm_weierstrassCurve_Δ_smul_mul_covolume_pow,
      norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow, discriminantPeterssonMetric_def,
      ModularForm.discriminant, norm_pow]
  have hΔ : ‖L.weierstrassCurve.Δ‖ =
      (4 * π * τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 4 / (ZLattice.covolume L.lattice / π)) ^ 6 := by
    field_simp
    linear_combination hΔA
  rw [logPeriod_def, hΔ, Real.log_pow,
    Real.log_div (mul_pos (mul_pos (by positivity) τ.im_pos) (pow_pos hη 4)).ne'
      (div_pos hA Real.pi_pos).ne']
  ring

end UpperHalfPlane
