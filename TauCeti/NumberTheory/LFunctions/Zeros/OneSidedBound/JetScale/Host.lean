/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscr

/-!
# The archimedean scale at the separated cutoffs

`Parameters.jetScale_hostField_mem_Icc` bounds the archimedean scale of the cyclotomic host.
`Parameters.log_M_div_jetScale_hostField_mem_Icc` bounds the resulting logarithmic coefficient
in the size of theta derivatives. They use the generic `Parameters.jetScale` estimates and the
root-discriminant bounds `Parameters.pow_le_rootDiscr` and
`Parameters.rootDiscr_le_pow_twelve`.

The bounds follow `New.Data.bigOmega_le_one` and `New.Data.log_M_div_bigOmega_mem_Icc` in
`New/Reduction/Data/Sizes.lean` of lsernau/grh-lean at `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField Real Set

namespace TauCeti.OneSidedBound.Parameters

/-- At the separated cutoffs, the root discriminant of the cyclotomic host lies between `x ^ 11`
and `x ^ 12`. The dyadic subfield gives the lower bound, and the containing rational cyclotomic
field the upper bound. -/
theorem rootDiscr_hostField_mem_Icc_of_cutoffs (P : Parameters) {vacuumBound : NNReal}
    {b x m s : ℕ} (hb : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ)))
    (hx : log (b : ℝ) ^ 100 ≤ (x : ℝ)) (hm : x ≤ m ^ 2) (hs : m ^ 22 ≤ 2 ^ s)
    (hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * (x : ℝ) ^ 11) :
    rootDiscr (P.hostField s) ∈ Icc ((x : ℝ) ^ 11) ((x : ℝ) ^ 12) :=
  ⟨P.pow_le_rootDiscr (P.isPrimitiveRoot_hostRoot s) hm hs,
    P.rootDiscr_le_pow_twelve P.baseField (P.hostField s) P.natAbs_discr_baseField
      (P.max_pow_four_le_of_cutoffs hb hx) hdyadic⟩

/-- The cutoffs supply the correction budget and the tower gives both host discriminant bounds. -/
private theorem jetScale_hostField_bounds (P : Parameters) {vacuumBound : NNReal}
    {b x m s : ℕ} (hb : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ)))
    (hx : log (b : ℝ) ^ 100 ≤ (x : ℝ)) (hm : x ≤ m ^ 2) (hs : m ^ 22 ≤ 2 ^ s)
    (hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * (x : ℝ) ^ 11) :
    |P.jetLogCorrection| + log (2 * π) ≤ log (x : ℝ) ∧
      rootDiscr (P.hostField s) ∈ Icc ((x : ℝ) ^ 10) ((x : ℝ) ^ 12) := by
  have hC := P.max_le_constantBound vacuumBound
  have h64 : (64 : ℝ) ≤ P.constantBound vacuumBound := (le_max_left _ _).trans hC
  have hC' : P.constantBound vacuumBound ≤ log (log (b : ℝ)) := by
    linarith only [hb, h64]
  have hπ : log (2 * π) ≤ log (log (b : ℝ)) :=
    ((log_le_self (by positivity)).trans (by linarith only [pi_lt_four, h64])).trans hC'
  have hcor : |P.jetLogCorrection| ≤ log (log (b : ℝ)) := by
    rw [P.jetLogCorrection_def]
    exact (P.abs_eulerMascheroniConstant_sub_re_logDeriv_le_constantBound vacuumBound).trans hC'
  have hlog := log_le_self (log_natCast_nonneg b)
  have hlog₁ : 1 ≤ log (b : ℝ) := by linarith only [h64, hC', hlog]
  have hx₁ : 1 ≤ (x : ℝ) := (one_le_pow₀ hlog₁).trans hx
  obtain ⟨hlow, hhigh⟩ := P.rootDiscr_hostField_mem_Icc_of_cutoffs hb hx hm hs hdyadic
  exact ⟨P.abs_jetLogCorrection_add_log_le_log_of_cutoffs hcor hπ hx,
    (pow_le_pow_right₀ hx₁ (by decide : (10 : ℕ) ≤ 11)).trans hlow, hhigh⟩

/-- At the separated cutoffs, the archimedean scale of the cyclotomic host lies between
`x⁻¹³` and `1`. The rank and tower inequalities bound the root discriminant. -/
theorem jetScale_hostField_mem_Icc (P : Parameters) {vacuumBound : NNReal}
    {b x m s : ℕ} (hb : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ)))
    (hx : log (b : ℝ) ^ 100 ≤ (x : ℝ)) (hm : x ≤ m ^ 2) (hs : m ^ 22 ≤ 2 ^ s)
    (hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * (x : ℝ) ^ 11) :
    P.jetScale (P.hostField s) ∈ Icc ((x : ℝ) ^ (-13 : ℤ)) 1 := by
  obtain ⟨hscale, hdisc⟩ := P.jetScale_hostField_bounds hb hx hm hs hdyadic
  exact P.jetScale_mem_Icc (P.hostField s) hscale hdisc

/-- At the separated cutoffs, if the principal level lies in `[b²⁰, b²²]` and
`x¹³ ≤ b`, its logarithmic ratio to the host scale lies in `[20 log b, 23 log b]`. -/
theorem log_M_div_jetScale_hostField_mem_Icc (P : Parameters) {vacuumBound : NNReal}
    {b x m s : ℕ} {M : ℝ} (hb : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ)))
    (hx : log (b : ℝ) ^ 100 ≤ (x : ℝ)) (hm : x ≤ m ^ 2) (hs : m ^ 22 ≤ 2 ^ s)
    (hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * (x : ℝ) ^ 11) (hxb : x ^ 13 ≤ b)
    (hM : M ∈ Icc ((b : ℝ) ^ 20) ((b : ℝ) ^ 22)) :
    log (M / P.jetScale (P.hostField s)) ∈ Icc (20 * log (b : ℝ)) (23 * log (b : ℝ)) := by
  obtain ⟨hscale, hdisc⟩ := P.jetScale_hostField_bounds hb hx hm hs hdyadic
  exact P.log_M_div_jetScale_mem_Icc (P.hostField s) hscale hdisc hxb hM

end TauCeti.OneSidedBound.Parameters
