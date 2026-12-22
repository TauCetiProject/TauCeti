/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Deformation
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Filling
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Systole
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# The systolic witnesses survive cusp filling

For `N = 3 r + 1` and `N = 3 r + 2` the integral words

* `CongruenceSubgroup.fillingWitnessOne r = -L(2r) U(3) L(-r-1) U(3)`,
* `CongruenceSubgroup.fillingWitnessTwo r = L(2r+1) U(-3) L(-r-1) U(1) L(1) U(1)`,

in `U(t) = T ^ t` and `L(t) = S T ^ (-t) S⁻¹` lie in `Γ(N)`, have trace `2 N² + 2`, and move `i`
by `4 log N + O(1)`. This file shows that they stay hyperbolic after the cusp of the modular
curve is filled in: their images in the triangle group `Δ(3, 2, N)` under
`TauCeti.ModularGroup.cuspFilling` are nontrivial for all large `r`, and the deformed
representation `TauCeti.TriangleDeformation.pslRep` sends them to elements of trace
`(27 / (4 π²)) N² + O(N)`.

The composite `pslRep N ∘ cuspFilling N` sends `S` to `S` and `T` to the deformed matrix
`U = U (π / N)`, so it sends `L(t)` to `L ^ t` with `L = L (π / N) = S U⁻¹ S⁻¹`. The images of the
witnesses are therefore the classes of the real matrices

* `TauCeti.TriangleDeformation.fillingWitnessOne r = -(L ^ (2 r) U ³ L ^ (-(r+1)) U ³)`,
* `TauCeti.TriangleDeformation.fillingWitnessTwo r = L ^ (2 r + 1) U ^ (-3) L ^ (-(r+1)) U L U`,

where `L ^ (-n)` is written `(adjugate L) ^ n`. Their traces are computed from the integer powers
`sin θ • L ^ n = (sin θ cos (n θ)) • 1 + sin (n θ) • (L - cos θ • 1)`, `θ = π / N`. The exponents
satisfy `2 r θ = 2π/3 - 2θ/3` and `(r + 1) θ = π/3 + 2θ/3` at the level `3 r + 1` (and
`(2 r + 1) θ = 2π/3 - θ/3`, `(r + 1) θ = π/3 + θ/3` at the level `3 r + 2`), so `sin² θ` times
the trace is a function of `θ` alone, differentiable at `θ = 0`. At `θ = 0` the large powers
become multiples `±(√3 / 2) E` of `E = !![0, 0; 1, 0]` and the fixed words become `U(±3)` or
`U(1) L(1) U(1)`, and both traces become `27 / 4`. Dividing by `sin² θ = π² / N² + O(N⁻⁴)` gives
`(27 / (4 π²)) N² + O(N)`. In particular the traces tend to infinity, so for large `r` they
exceed `2`, the image in `PSL(2, ℝ)` is not the identity, and neither is the image in the filled
triangle group.

The cusped witness `!![1 - N², N; -N, 1] = U(N) L(-N)` of
`CongruenceSubgroup.exists_mem_Gamma_dist_smul_I_le` does not have this property: it is a
product of two parabolic elements, both killed by the filling.

## Main definitions

* `TauCeti.TriangleDeformation.fillingWitnessOne`, `TauCeti.TriangleDeformation.fillingWitnessTwo`:
  the real matrices representing the images of the witnesses under the deformed representation.

## Main results

* `TauCeti.TriangleDeformation.pslRep_cuspFilling_fillingWitnessOne`,
  `TauCeti.TriangleDeformation.pslRep_cuspFilling_fillingWitnessTwo`: for `r ≥ 2`, the deformed
  representation sends the filled witnesses to the classes of these matrices.
* `TauCeti.TriangleDeformation.isBigO_trace_fillingWitnessOne_sub`,
  `TauCeti.TriangleDeformation.isBigO_trace_fillingWitnessTwo_sub`: the traces are
  `(27 / (4 π²)) N² + O(N)`.
* `TauCeti.ModularGroup.eventually_cuspFilling_fillingWitnessOne_ne_one`,
  `TauCeti.ModularGroup.eventually_cuspFilling_fillingWitnessTwo_ne_one`: for all large `r` the
  witnesses survive the filling of the cusp.

## References

* Benjamin Bakker and Jacob Tsimerman, *p-torsion monodromy representations of elliptic curves
  over geometric function fields*, Annals of Mathematics 184 (2016), 709–744, Lemma 5 and §3.2
  (the systole of `X(p)` and the matrices `U_p`, `L_p`).
-/

public section

noncomputable section

open Real Filter Topology Asymptotics
open scoped MatrixGroups

namespace TauCeti.TriangleDeformation

open _root_.ModularGroup

variable {θ : ℝ}

/-! ### The images of the witnesses -/

/-- The image of the witness `CongruenceSubgroup.fillingWitnessOne r = -L(2r) U(3) L(-r-1) U(3)`
under `T ↦ U (π / N)`, `S ↦ S`, at the level `N = 3 r + 1`: the real matrix
`-(L ^ (2 r) U ³ L ^ (-(r+1)) U ³)` with `U = U (π / N)` and `L = L (π / N)`. Its class in
`PSL(2, ℝ)` is the image of the witness in `Δ(3, 2, N)` under
`TauCeti.TriangleDeformation.pslRep`
(`TauCeti.TriangleDeformation.pslRep_cuspFilling_fillingWitnessOne`). -/
def fillingWitnessOne (r : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(L (π / (3 * r + 1 : ℕ)) ^ (2 * r) * U (π / (3 * r + 1 : ℕ)) ^ 3 *
    (L (π / (3 * r + 1 : ℕ))).adjugate ^ (r + 1) * U (π / (3 * r + 1 : ℕ)) ^ 3)

/-- The image of the witness
`CongruenceSubgroup.fillingWitnessTwo r = L(2r+1) U(-3) L(-r-1) U(1) L(1) U(1)` under
`T ↦ U (π / N)`, `S ↦ S`, at the level `N = 3 r + 2`: the real matrix
`L ^ (2 r + 1) U ^ (-3) L ^ (-(r+1)) U L U` with `U = U (π / N)` and `L = L (π / N)`. Its class in
`PSL(2, ℝ)` is the image of the witness in `Δ(3, 2, N)` under
`TauCeti.TriangleDeformation.pslRep`
(`TauCeti.TriangleDeformation.pslRep_cuspFilling_fillingWitnessTwo`). -/
def fillingWitnessTwo (r : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  L (π / (3 * r + 2 : ℕ)) ^ (2 * r + 1) * (U (π / (3 * r + 2 : ℕ))).adjugate ^ 3 *
    (L (π / (3 * r + 2 : ℕ))).adjugate ^ (r + 1) * U (π / (3 * r + 2 : ℕ)) *
      L (π / (3 * r + 2 : ℕ)) * U (π / (3 * r + 2 : ℕ))

theorem fillingWitnessOne_def (r : ℕ) :
    fillingWitnessOne r =
      -(L (π / (3 * r + 1 : ℕ)) ^ (2 * r) * U (π / (3 * r + 1 : ℕ)) ^ 3 *
        (L (π / (3 * r + 1 : ℕ))).adjugate ^ (r + 1) * U (π / (3 * r + 1 : ℕ)) ^ 3) :=
  (rfl)

theorem fillingWitnessTwo_def (r : ℕ) :
    fillingWitnessTwo r =
      L (π / (3 * r + 2 : ℕ)) ^ (2 * r + 1) * (U (π / (3 * r + 2 : ℕ))).adjugate ^ 3 *
        (L (π / (3 * r + 2 : ℕ))).adjugate ^ (r + 1) * U (π / (3 * r + 2 : ℕ)) *
          L (π / (3 * r + 2 : ℕ)) * U (π / (3 * r + 2 : ℕ)) :=
  (rfl)

/-- For `r ≥ 2` the deformed witness at the level `3 r + 1` has determinant `1`. -/
theorem det_fillingWitnessOne {r : ℕ} (hr : 2 ≤ r) : (fillingWitnessOne r).det = 1 := by
  have h := four_mul_sin_pi_div_sq_le_one (show 6 ≤ 3 * r + 1 by omega)
  push_cast at h
  simp [fillingWitnessOne, Matrix.det_neg, Matrix.det_adjugate, det_L h, det_U h]

/-- For `r ≥ 2` the deformed witness at the level `3 r + 2` has determinant `1`. -/
theorem det_fillingWitnessTwo {r : ℕ} (hr : 2 ≤ r) : (fillingWitnessTwo r).det = 1 := by
  have h := four_mul_sin_pi_div_sq_le_one (show 6 ≤ 3 * r + 2 by omega)
  push_cast at h
  simp [fillingWitnessTwo, Matrix.det_adjugate, det_L h, det_U h]

/-- `S U ^ (-n) S⁻¹ = L ^ n`. -/
private theorem conj_S_zpow_neg_eq_slL_pow (h : 4 * Real.sin θ ^ 2 ≤ 1) (n : ℕ) :
    ((S : SL(2, ℤ)) : SL(2, ℝ)) * slU h ^ (-(n : ℤ)) * ((S : SL(2, ℤ)) : SL(2, ℝ))⁻¹ =
      slL h ^ n := by
  rw [slL_eq, conj_pow, zpow_neg, zpow_natCast, inv_pow]

/-- `S U ^ n S⁻¹ = L⁻¹ ^ n`. -/
private theorem conj_S_zpow_eq_slL_inv_pow (h : 4 * Real.sin θ ^ 2 ≤ 1) (n : ℕ) :
    ((S : SL(2, ℤ)) : SL(2, ℝ)) * slU h ^ (n : ℤ) * ((S : SL(2, ℤ)) : SL(2, ℝ))⁻¹ =
      (slL h)⁻¹ ^ n := by
  rw [slL_eq, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc, conj_pow, zpow_natCast]

/-- **The deformed image of the witness at the level `3 r + 1`.** For `r ≥ 2`, filling the cusp
and applying the deformed representation sends `CongruenceSubgroup.fillingWitnessOne r` to the
class of any `g : SL(2, ℝ)` with matrix `TauCeti.TriangleDeformation.fillingWitnessOne r`. -/
theorem pslRep_cuspFilling_fillingWitnessOne {r : ℕ} (hr : 2 ≤ r) {g : SL(2, ℝ)}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = fillingWitnessOne r) :
    pslRep (3 * r + 1) (by omega)
        (ModularGroup.cuspFilling (3 * r + 1) (CongruenceSubgroup.fillingWitnessOne r)) = g := by
  have h := four_mul_sin_pi_div_sq_le_one (show 6 ≤ 3 * r + 1 by omega)
  -- `g` is the word of the witness with `T` replaced by `U`
  have key : g =
      -(((S : SL(2, ℤ)) : SL(2, ℝ)) * slU h ^ (-((2 * r : ℕ) : ℤ)) *
        ((S : SL(2, ℤ)) : SL(2, ℝ))⁻¹ * slU h ^ ((3 : ℕ) : ℤ) *
        (((S : SL(2, ℤ)) : SL(2, ℝ)) * slU h ^ ((r + 1 : ℕ) : ℤ) *
          ((S : SL(2, ℤ)) : SL(2, ℝ))⁻¹) * slU h ^ ((3 : ℕ) : ℤ)) := by
    rw [conj_S_zpow_neg_eq_slL_pow, conj_S_zpow_eq_slL_inv_pow, zpow_natCast]
    ext : 1
    simp [hg, fillingWitnessOne, coe_slL, coe_slU, Matrix.SpecialLinearGroup.coe_inv]
  rw [key, Matrix.ProjectiveSpecialLinearGroup.mk_neg, CongruenceSubgroup.fillingWitnessOne_def]
  simp [Matrix.ProjectiveSpecialLinearGroup.mk_neg, ← pslS_eq_mk]

/-- **The deformed image of the witness at the level `3 r + 2`.** For `r ≥ 2`, filling the cusp
and applying the deformed representation sends `CongruenceSubgroup.fillingWitnessTwo r` to the
class of any `g : SL(2, ℝ)` with matrix `TauCeti.TriangleDeformation.fillingWitnessTwo r`. -/
theorem pslRep_cuspFilling_fillingWitnessTwo {r : ℕ} (hr : 2 ≤ r) {g : SL(2, ℝ)}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = fillingWitnessTwo r) :
    pslRep (3 * r + 2) (by omega)
        (ModularGroup.cuspFilling (3 * r + 2) (CongruenceSubgroup.fillingWitnessTwo r)) = g := by
  have h := four_mul_sin_pi_div_sq_le_one (show 6 ≤ 3 * r + 2 by omega)
  -- `g` is the word of the witness with `T` replaced by `U`
  have key : g =
      ((S : SL(2, ℤ)) : SL(2, ℝ)) * slU h ^ (-((2 * r + 1 : ℕ) : ℤ)) *
        ((S : SL(2, ℤ)) : SL(2, ℝ))⁻¹ * slU h ^ (-((3 : ℕ) : ℤ)) *
        (((S : SL(2, ℤ)) : SL(2, ℝ)) * slU h ^ ((r + 1 : ℕ) : ℤ) *
          ((S : SL(2, ℤ)) : SL(2, ℝ))⁻¹) * slU h *
        (((S : SL(2, ℤ)) : SL(2, ℝ)) * slU h ^ (-((1 : ℕ) : ℤ)) *
          ((S : SL(2, ℤ)) : SL(2, ℝ))⁻¹) * slU h := by
    rw [conj_S_zpow_neg_eq_slL_pow, conj_S_zpow_eq_slL_inv_pow, conj_S_zpow_neg_eq_slL_pow,
      zpow_neg, zpow_natCast, pow_one]
    ext : 1
    simp [hg, fillingWitnessTwo, coe_slL, coe_slU, Matrix.SpecialLinearGroup.coe_inv]
  rw [key, CongruenceSubgroup.fillingWitnessTwo_def]
  simp [← pslS_eq_mk]

/-! ### The traces as functions of `θ = π / N` -/

/-- The matrix `sin t • L t ^ n` written through the angle `φ = n t`:
`(sin t cos φ) • 1 + sin φ • (L t - cos t • 1)` (`sinMulLPow_eq`). As a function of `t` and `φ`
it is smooth near `t = 0`, where the powers `L t ^ n` with `n t` fixed grow like `1 / t`. -/
private def sinMulLPow (t φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sin t * Real.cos φ, Real.sin φ * (b t - 1); Real.sin φ * b t, Real.sin t * Real.cos φ]

private theorem sinMulLPow_eq (t φ : ℝ) :
    sinMulLPow t φ = (Real.sin t * Real.cos φ) • 1 + Real.sin φ • (L t - Real.cos t • 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sinMulLPow, L_def]

private theorem sin_smul_L_pow (h : 4 * Real.sin θ ^ 2 ≤ 1) (hθ : Real.sin θ ≠ 0) (n : ℕ) :
    Real.sin θ • L θ ^ n = sinMulLPow θ (n * θ) := by
  rw [Matrix.pow_eq_cos_smul_one_add_fin_two (det_L h) (trace_L θ) hθ, sinMulLPow_eq, smul_add,
    smul_smul, smul_smul, mul_div_cancel₀ _ hθ]

private theorem sin_smul_adjugate_L_pow (h : 4 * Real.sin θ ^ 2 ≤ 1) (hθ : Real.sin θ ≠ 0)
    (n : ℕ) : Real.sin θ • (L θ).adjugate ^ n = sinMulLPow θ (-(n * θ)) := by
  have := Matrix.SpecialLinearGroup.coe_zpow_eq_cos_smul_one_add (A := slL h)
    (by rw [coe_slL, trace_L]) hθ (-(n : ℤ))
  rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_pow,
    coe_slL, Matrix.adjugate_pow] at this
  rw [this, sinMulLPow_eq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hθ]
  push_cast
  ring_nf

/-- `sin² θ` times the trace of `TauCeti.TriangleDeformation.fillingWitnessOne r`, as a function
of `θ = π / (3 r + 1)` (`sin_sq_mul_trace_fillingWitnessOne`). -/
private def traceProfileOne (t : ℝ) : ℝ :=
  -(sinMulLPow t (2 * π / 3 - 2 * t / 3) * U t ^ 3 * sinMulLPow t (-(π / 3) - 2 * t / 3) *
    U t ^ 3).trace

/-- `sin² θ` times the trace of `TauCeti.TriangleDeformation.fillingWitnessTwo r`, as a function
of `θ = π / (3 r + 2)` (`sin_sq_mul_trace_fillingWitnessTwo`). -/
private def traceProfileTwo (t : ℝ) : ℝ :=
  (sinMulLPow t (2 * π / 3 - t / 3) * (U t).adjugate ^ 3 * sinMulLPow t (-(π / 3) - t / 3) *
    U t * L t * U t).trace

private theorem differentiableAt_traceProfileOne : DifferentiableAt ℝ traceProfileOne 0 := by
  have hb : DifferentiableAt ℝ b 0 := differentiableAt_b (by simp)
  unfold traceProfileOne
  simp only [sinMulLPow, U_def, pow_three, Matrix.trace_fin_two, Matrix.mul_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  fun_prop

private theorem differentiableAt_traceProfileTwo : DifferentiableAt ℝ traceProfileTwo 0 := by
  have hb : DifferentiableAt ℝ b 0 := differentiableAt_b (by simp)
  unfold traceProfileTwo
  simp only [sinMulLPow, U_def, L_def, pow_three, Matrix.adjugate_fin_two_of,
    Matrix.trace_fin_two, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  fun_prop

/-- At `θ = 0` the large powers are `± (√3 / 2) !![0, 0; 1, 0]` and the trace profile is
`(3 / 4) · 9`. -/
private theorem traceProfileOne_zero : traceProfileOne 0 = 27 / 4 := by
  have h1 : Real.sin (2 * π / 3 - 2 * 0 / 3) = √3 / 2 := by
    rw [show 2 * π / 3 - 2 * 0 / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have h2 : Real.sin (-(π / 3) - 2 * 0 / 3) = -(√3 / 2) := by
    rw [show -(π / 3) - 2 * 0 / 3 = -(π / 3) by ring, sin_neg, sin_pi_div_three]
  simp only [traceProfileOne, sinMulLPow, U_def, b_zero, Real.sin_zero, Real.cos_zero, h1, h2,
    pow_three, Matrix.trace_fin_two, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring_nf
  norm_num [Real.sq_sqrt]

private theorem traceProfileTwo_zero : traceProfileTwo 0 = 27 / 4 := by
  have h1 : Real.sin (2 * π / 3 - 0 / 3) = √3 / 2 := by
    rw [show 2 * π / 3 - 0 / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have h2 : Real.sin (-(π / 3) - 0 / 3) = -(√3 / 2) := by
    rw [show -(π / 3) - 0 / 3 = -(π / 3) by ring, sin_neg, sin_pi_div_three]
  simp only [traceProfileTwo, sinMulLPow, U_def, L_def, b_zero, Real.sin_zero, Real.cos_zero, h1,
    h2, pow_three, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two, Matrix.mul_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring_nf
  norm_num [Real.sq_sqrt]

private theorem sin_sq_mul_trace_fillingWitnessOne {r : ℕ} (hr : 2 ≤ r) :
    Real.sin (π / (3 * r + 1 : ℕ)) ^ 2 * (fillingWitnessOne r).trace =
      traceProfileOne (π / (3 * r + 1 : ℕ)) := by
  have h := four_mul_sin_pi_div_sq_le_one (show 6 ≤ 3 * r + 1 by omega)
  have hs := (sin_pi_div_pos (x := (3 * r + 1 : ℕ))
      (by exact_mod_cast (show 1 < 3 * r + 1 by omega))).ne'
  have hN : ((3 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have e1 := sin_smul_L_pow h hs (2 * r)
  have e2 := sin_smul_adjugate_L_pow h hs (r + 1)
  rw [show ((2 * r : ℕ) : ℝ) * (π / (3 * r + 1 : ℕ)) =
      2 * π / 3 - 2 * (π / (3 * r + 1 : ℕ)) / 3 by field_simp; push_cast; ring] at e1
  rw [show -(((r + 1 : ℕ) : ℝ) * (π / (3 * r + 1 : ℕ))) =
      -(π / 3) - 2 * (π / (3 * r + 1 : ℕ)) / 3 by field_simp; push_cast; ring] at e2
  rw [traceProfileOne, ← e1, ← e2, fillingWitnessOne]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul]
  ring

private theorem sin_sq_mul_trace_fillingWitnessTwo {r : ℕ} (hr : 2 ≤ r) :
    Real.sin (π / (3 * r + 2 : ℕ)) ^ 2 * (fillingWitnessTwo r).trace =
      traceProfileTwo (π / (3 * r + 2 : ℕ)) := by
  have h := four_mul_sin_pi_div_sq_le_one (show 6 ≤ 3 * r + 2 by omega)
  have hs := (sin_pi_div_pos (x := (3 * r + 2 : ℕ))
      (by exact_mod_cast (show 1 < 3 * r + 2 by omega))).ne'
  have hN : ((3 * r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have e1 := sin_smul_L_pow h hs (2 * r + 1)
  have e2 := sin_smul_adjugate_L_pow h hs (r + 1)
  rw [show ((2 * r + 1 : ℕ) : ℝ) * (π / (3 * r + 2 : ℕ)) =
      2 * π / 3 - (π / (3 * r + 2 : ℕ)) / 3 by field_simp; push_cast; ring] at e1
  rw [show -(((r + 1 : ℕ) : ℝ) * (π / (3 * r + 2 : ℕ))) =
      -(π / 3) - (π / (3 * r + 2 : ℕ)) / 3 by field_simp; push_cast; ring] at e2
  rw [traceProfileTwo, ← e1, ← e2, fillingWitnessTwo]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### The asymptotics of the traces -/

/-- Dividing a function differentiable at `0` by `sin² t` instead of `t²` changes it by
`O(1 / t)` as `t → 0⁺`, after removing the value at `0`: the first-order term contributes
`O(t) / sin² t` and `1 / sin² t - 1 / t²` is bounded. -/
private theorem isBigO_div_sin_sq_sub {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G 0) :
    (fun t ↦ G t / Real.sin t ^ 2 - G 0 / t ^ 2) =O[𝓝[>] 0] fun t ↦ t⁻¹ := by
  obtain ⟨C, hC, hCb⟩ := hG.isBigO_sub.exists_pos
  refine IsBigO.of_bound (2 * C + |G 0|) ?_
  filter_upwards [nhdsWithin_le_nhds hCb.bound, Ioc_mem_nhdsGT one_pos] with t ht ht1
  obtain ⟨ht0, ht1⟩ := ht1
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos ht0] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ht0]
  have hs1 := sin_gt_sub_cube ht0
  have hs2 := sin_lt ht0
  have ht3 : t ^ 3 ≤ t := by nlinarith [pow_le_one₀ ht0.le ht1 (n := 2)]
  have hsin : 5 / 6 * t ≤ Real.sin t := by linarith
  have hsin0 : 0 < Real.sin t := by linarith
  -- the first-order term, divided by `sin² t ≥ (25 / 36) t²`
  have key1 : |(G t - G 0) / Real.sin t ^ 2| ≤ 2 * C * t⁻¹ := by
    rw [abs_div, abs_of_pos (pow_pos hsin0 2), div_le_iff₀ (pow_pos hsin0 2)]
    have : 2 * C * t⁻¹ * (5 / 6 * t) ^ 2 ≤ 2 * C * t⁻¹ * Real.sin t ^ 2 := by
      gcongr
    have h' : 2 * C * t⁻¹ * (5 / 6 * t) ^ 2 = 25 / 18 * C * t := by
      field_simp
      norm_num
    nlinarith
  -- `0 ≤ 1 / sin² t - 1 / t² ≤ (t⁴ / 3) / ((25 / 36) t⁴) ≤ 1 ≤ 1 / t`
  have key2 : |1 / Real.sin t ^ 2 - 1 / t ^ 2| ≤ t⁻¹ := by
    have hdiff : 1 / Real.sin t ^ 2 - 1 / t ^ 2 =
        (t - Real.sin t) * (t + Real.sin t) / (t ^ 2 * Real.sin t ^ 2) := by
      field_simp
      ring
    have hnum : 0 ≤ (t - Real.sin t) * (t + Real.sin t) := by nlinarith
    have hden : 0 < t ^ 2 * Real.sin t ^ 2 := by positivity
    rw [hdiff, abs_of_nonneg (div_nonneg hnum hden.le), div_le_iff₀ hden]
    have h1 : (t - Real.sin t) * (t + Real.sin t) ≤ t ^ 3 / 6 * (2 * t) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h2 : t⁻¹ * (t ^ 2 * (5 / 6 * t) ^ 2) ≤ t⁻¹ * (t ^ 2 * Real.sin t ^ 2) := by
      gcongr
    have h3 : t⁻¹ * (t ^ 2 * (5 / 6 * t) ^ 2) = 25 / 36 * t ^ 3 := by
      field_simp
      norm_num
    nlinarith
  calc |G t / Real.sin t ^ 2 - G 0 / t ^ 2|
      = |(G t - G 0) / Real.sin t ^ 2 + G 0 * (1 / Real.sin t ^ 2 - 1 / t ^ 2)| := by ring_nf
    _ ≤ |(G t - G 0) / Real.sin t ^ 2| + |G 0| * |1 / Real.sin t ^ 2 - 1 / t ^ 2| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 * C * t⁻¹ + |G 0| * t⁻¹ := by gcongr
    _ = (2 * C + |G 0|) * t⁻¹ := by ring

/-- The common last step of the two trace asymptotics: if `sin² (π / N) f r` is a trace profile
`G (π / N)` with `G` differentiable at `0` and `G 0 = 27 / 4`, where `N = 3 r + c`, then
`f r = (27 / (4 π²)) N² + O(N)`. -/
private theorem isBigO_sub_of_sin_sq_mul_eq {f : ℕ → ℝ} {G : ℝ → ℝ} {c : ℕ}
    (hG : DifferentiableAt ℝ G 0) (hG0 : G 0 = 27 / 4)
    (hf : ∀ r, 2 ≤ r → Real.sin (π / (3 * r + c : ℕ)) ^ 2 * f r = G (π / (3 * r + c : ℕ))) :
    (fun r : ℕ ↦ f r - 27 / (4 * π ^ 2) * (3 * r + c : ℝ) ^ 2) =O[atTop]
      fun r : ℕ ↦ (3 * r + c : ℝ) := by
  have hθ : Tendsto (fun r : ℕ ↦ π / (3 * r + c : ℕ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop ?_, ?_⟩
    · exact tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun r ↦ show r ≤ 3 * r + c by omega) tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      have : (0 : ℝ) < (3 * r + c : ℕ) := by
        exact_mod_cast (show 0 < 3 * r + c by omega)
      exact div_pos pi_pos this
  refine ((isBigO_div_sin_sq_sub hG).comp_tendsto hθ |>.congr' ?_ ?_).trans
    ((isBigO_refl _ _).const_mul_left π⁻¹)
  · filter_upwards [eventually_ge_atTop 2] with r hr
    have hs := (sin_pi_div_pos (x := (3 * r + c : ℕ))
      (by exact_mod_cast (show 1 < 3 * r + c by omega))).ne'
    rw [Function.comp_apply, ← hf r hr, hG0, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]
    push_cast
    field_simp
  · refine Eventually.of_forall fun r ↦ ?_
    simp only [Function.comp_apply, inv_div]
    push_cast
    ring

/-- **The trace of the deformed witness at the level `N = 3 r + 1`** is
`(27 / (4 π²)) N² + O(N)`. -/
theorem isBigO_trace_fillingWitnessOne_sub :
    (fun r : ℕ ↦ (fillingWitnessOne r).trace - 27 / (4 * π ^ 2) * (3 * r + 1 : ℝ) ^ 2) =O[atTop]
      fun r : ℕ ↦ (3 * r + 1 : ℝ) := by
  simpa using isBigO_sub_of_sin_sq_mul_eq (c := 1) differentiableAt_traceProfileOne
    traceProfileOne_zero fun _ ↦ sin_sq_mul_trace_fillingWitnessOne

/-- **The trace of the deformed witness at the level `N = 3 r + 2`** is
`(27 / (4 π²)) N² + O(N)`. -/
theorem isBigO_trace_fillingWitnessTwo_sub :
    (fun r : ℕ ↦ (fillingWitnessTwo r).trace - 27 / (4 * π ^ 2) * (3 * r + 2 : ℝ) ^ 2) =O[atTop]
      fun r : ℕ ↦ (3 * r + 2 : ℝ) := by
  simpa using isBigO_sub_of_sin_sq_mul_eq (c := 2) differentiableAt_traceProfileTwo
    traceProfileTwo_zero fun _ ↦ sin_sq_mul_trace_fillingWitnessTwo

/-- A sequence `(27 / (4 π²)) N² + O(N)`, `N = 3 r + c`, tends to infinity. -/
private theorem tendsto_atTop_of_isBigO_sub {f : ℕ → ℝ} {c : ℝ}
    (hf : (fun r : ℕ ↦ f r - 27 / (4 * π ^ 2) * (3 * r + c : ℝ) ^ 2) =O[atTop]
      fun r : ℕ ↦ (3 * r + c : ℝ)) :
    Tendsto f atTop atTop := by
  have hN : Tendsto (fun r : ℕ ↦ (3 * r + c : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hc : (0 : ℝ) < 27 / (4 * π ^ 2) := by positivity
  have ho : (fun r : ℕ ↦ (3 * r + c : ℝ)) =o[atTop]
      fun r : ℕ ↦ 27 / (4 * π ^ 2) * (3 * r + c : ℝ) ^ 2 := by
    have := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two).comp_tendsto hN
    simpa only [Function.comp_def, pow_one] using this.const_mul_right' hc.ne'.isUnit
  exact (hf.trans_isLittleO ho).isEquivalent.symm.tendsto_atTop
    (((tendsto_pow_atTop two_ne_zero).comp hN).const_mul_atTop hc)

/-- The trace of the deformed witness at the level `3 r + 1` tends to infinity with `r`. -/
theorem tendsto_trace_fillingWitnessOne_atTop :
    Tendsto (fun r ↦ (fillingWitnessOne r).trace) atTop atTop :=
  tendsto_atTop_of_isBigO_sub isBigO_trace_fillingWitnessOne_sub

/-- The trace of the deformed witness at the level `3 r + 2` tends to infinity with `r`. -/
theorem tendsto_trace_fillingWitnessTwo_atTop :
    Tendsto (fun r ↦ (fillingWitnessTwo r).trace) atTop atTop :=
  tendsto_atTop_of_isBigO_sub isBigO_trace_fillingWitnessTwo_sub

end TauCeti.TriangleDeformation

namespace TauCeti.ModularGroup

open TriangleDeformation

/-- An element whose image under the deformed representation lifts to a matrix of trace `> 2`
survives the filling of the cusp. -/
private theorem cuspFilling_ne_one_of_two_lt_trace {N : ℕ} (hN : 6 ≤ N) {a : PSL(2, ℤ)}
    {g : SL(2, ℝ)} (ha : pslRep N hN (cuspFilling N a) = g)
    (hg : 2 < (g : Matrix (Fin 2) (Fin 2) ℝ).trace) : cuspFilling N a ≠ 1 := by
  intro h1
  rw [h1, map_one, ← QuotientGroup.mk_one,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at ha
  rcases ha with rfl | rfl <;> norm_num [Matrix.trace_fin_two] at hg

/-- **The witness at the level `3 r + 1` survives cusp filling**: for all large `r`, the image of
`CongruenceSubgroup.fillingWitnessOne r` in the triangle group `Δ(3, 2, 3 r + 1)` is not the
identity: its image under the deformed representation has trace
`(27 / (4 π²)) (3 r + 1)² + O(r)`
(`TauCeti.TriangleDeformation.isBigO_trace_fillingWitnessOne_sub`), so it is hyperbolic. -/
theorem eventually_cuspFilling_fillingWitnessOne_ne_one :
    ∀ᶠ r in atTop,
      cuspFilling (3 * r + 1) (CongruenceSubgroup.fillingWitnessOne r : PSL(2, ℤ)) ≠ 1 := by
  filter_upwards [tendsto_trace_fillingWitnessOne_atTop.eventually_gt_atTop 2,
    eventually_ge_atTop 2] with r htr hr
  exact cuspFilling_ne_one_of_two_lt_trace (by omega)
    (pslRep_cuspFilling_fillingWitnessOne hr
      (g := ⟨fillingWitnessOne r, det_fillingWitnessOne hr⟩) rfl) htr

/-- **The witness at the level `3 r + 2` survives cusp filling**: for all large `r`, the image of
`CongruenceSubgroup.fillingWitnessTwo r` in the triangle group `Δ(3, 2, 3 r + 2)` is not the
identity: its image under the deformed representation has trace
`(27 / (4 π²)) (3 r + 2)² + O(r)`
(`TauCeti.TriangleDeformation.isBigO_trace_fillingWitnessTwo_sub`), so it is hyperbolic. -/
theorem eventually_cuspFilling_fillingWitnessTwo_ne_one :
    ∀ᶠ r in atTop,
      cuspFilling (3 * r + 2) (CongruenceSubgroup.fillingWitnessTwo r : PSL(2, ℤ)) ≠ 1 := by
  filter_upwards [tendsto_trace_fillingWitnessTwo_atTop.eventually_gt_atTop 2,
    eventually_ge_atTop 2] with r htr hr
  exact cuspFilling_ne_one_of_two_lt_trace (by omega)
    (pslRep_cuspFilling_fillingWitnessTwo hr
      (g := ⟨fillingWitnessTwo r, det_fillingWitnessTwo hr⟩) rfl) htr

end TauCeti.ModularGroup
