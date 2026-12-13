/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.LSeries.Injectivity
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Depletion
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic

/-!
# The L-function of a depleted cusp form

Depletion deletes the Fourier coefficients with index divisible by `d`. The entire L-function
of the depleted form agrees with the original exactly when all the deleted coefficients vanish.
The two forms may have different levels, but both have strict width one at infinity.
-/

public section

open Filter UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace CuspForm

/-- Removing the indices divisible by `d` preserves the entire L-function exactly when all
coefficients at those indices already vanish. -/
theorem L_depletion_eq_iff {N L d : ℕ} [NeZero L] {k : ℤ}
    (hk : 0 < k) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hNL : N * d ∣ L) (hdL : d * d ∣ L) :
    haveI : NeZero N := NeZero.of_dvd ((dvd_mul_right N d).trans hNL)
    haveI : NeZero d := NeZero.of_dvd ((dvd_mul_left d N).trans hNL)
    ModularForm.L hk (depletion d hNL hdL f) = ModularForm.L hk f ↔
      ∀ n, d ∣ n → (qExpansion 1 f).coeff n = 0 := by
  have : NeZero N := NeZero.of_dvd ((dvd_mul_right N d).trans hNL)
  have : NeZero d := NeZero.of_dvd ((dvd_mul_left d N).trans hNL)
  let g := depletion d hNL hdL f
  constructor
  · intro hL n hd
    obtain rfl | hn := eq_or_ne n 0
    · exact CuspFormClass.qExpansion_coeff_zero f one_pos (by simp [strictPeriods_Gamma1])
    have hcoeff := LSeries.eq_of_LSeries_eventually_eq
      (hasEntireExtension_qExpansion_coeff g).abscissa_lt_top
      (hasEntireExtension_qExpansion_coeff f).abscissa_lt_top (by
        filter_upwards [eventually_gt_atTop ((k : ℝ) / 2 + 1)] with x hx
        rw [LSeries_qExpansion_coeff_eq hk g (by simpa using hx),
          LSeries_qExpansion_coeff_eq hk f (by simpa using hx)]
        simp [g, hL]) hn
    simpa [g, qExpansion_depletion_coeff, hd, eq_comm] using hcoeff
  · intro h
    have hq : qExpansion 1 g = qExpansion 1 f := by
      ext n
      rw [qExpansion_depletion_coeff]
      split_ifs with hd
      · exact (h n hd).symm
      · rfl
    have hL := eq_strictWidthInfty_cpow_mul_L f hk (differentiable_L hk g) fun {s} hs ↦ by
      simpa [hq] using (LSeries_qExpansion_coeff_eq hk g hs).symm
    simpa [g] using hL

end CuspForm
