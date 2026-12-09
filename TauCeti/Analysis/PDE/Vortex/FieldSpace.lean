/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Analysis.PDE.Vortex.Reconstruction
public import TauCeti.Analysis.PDE.Vortex.Reference
public import TauCeti.Analysis.PDE.Vortex.ScalarEquation
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional

/-!
# The affine Sobolev space of framed plane vortex fields

Framed degree-`m` plane vortex fields form the affine space

  `A_m^s = (a_m, α_m) + (L² ∩ H^s)(ℂ; iT*ℂ ⊕ ℂ)`,

centered at a smooth reference pair equal to `(-i m dθ, exp (i m θ))` outside a disc. Every
coordinate of a field in the direction is an `L²` function, so for `s ≥ 0` the direction is the
full Sobolev space `H^s`, while for `s < 0` it is only the subspace `L² ∩ H^s`. This file builds
the space in the real coordinates `x = (b₁, b₂, p, q)` of `TauCeti.Vortex.equation`, which
represent `a = i (b₁ ds + b₂ dt)` and `α = 2 (p + i q)`.

* `referenceField f m` is the reference pair `(referenceConnection f m, referenceSection f m)` in
  these coordinates.
* `sobolevFields s` is the real space of pointwise representatives of `L² ∩ H^s` fields (all of
  `H^s` when `s ≥ 0`): each coordinate is a real `L²` function whose complexified tempered
  distribution lies in Mathlib's Bessel-potential space `H^s`
  (`TemperedDistribution.realSobolevFunctions`). This is the componentwise complexification on
  which the tempered vacuum operator `TauCeti.Vortex.temperedVacuumOperator` acts. For `s ≥ 0` a
  field lies in it exactly when its coordinates are almost everywhere the `L²` functions of
  elements of `H^s(ℂ)` (`mem_sobolevFields_iff_exists_inclusionLp_ae_eq`). Such a field is then
  square integrable (`memLp_of_forall_inclusionLp_ae_eq`), with `L²` norm at most `4` times the
  norm of these coordinates (`eLpNorm_le_of_forall_inclusionLp_ae_eq`).
* `framedFieldSpace f m s` is `A_m^s`, the affine subspace through `referenceField f m` with
  direction `sobolevFields s`.

Changing the radial cutoff changes the reference by a smooth compactly supported field, so the
affine space does not depend on the cutoff (`framedFieldSpace_eq`). The vacuum lies in `A_0^s`.

Off the disc where the cutoff is active, the reference field is the field reconstructed from the
holomorphic factor `z ^ m` and the harmonic amplitude `-m log |z|`
(`referenceField_eventuallyEq_amplitudeField`). It therefore solves the vortex equation there, so
its vortex defect is a smooth compactly supported field
(`hasCompactSupport_equation_referenceField`). Every coordinate has bounded derivatives of each
order on the whole plane (`exists_norm_iteratedFDeriv_referenceField_apply_le`), since the reference
section and connection do, and so does the whole field
(`exists_norm_iteratedFDeriv_referenceField_le`); as complex functions the coordinates therefore
have temperate growth
(`hasTemperateGrowth_ofReal_referenceField_apply`). These are the properties of the reference
that make multiplication by its coefficients, and its own defect, compatible with the Sobolev
scale.

For `s > 1`, a continuous field in `A_m^s` tends to the reference field at infinity, by Sobolev
embedding into `C₀`, and it is bounded. In particular its section satisfies the end framing
`α(z) (z / |z|)^(-m) → 1`, and its modulus tends to one; with the maximum principle this gives
`|α| ≤ 1` for every `C²` vortex in `A_m^s`. For `s > n + 1`, Sobolev embedding also gives every
field of `sobolevFields s` a `Cⁿ` representative, makes every continuous field of `A_m^s` `Cⁿ`
(`contDiff_of_mem_framedFieldSpace`), and bounds the `n`-th derivatives of its coordinates on
the whole plane (`exists_norm_iteratedFDeriv_le_of_mem_framedFieldSpace`), since those of
the reference field are bounded. No equation map, gauge group, Fredholm property or smooth
structure on the quotient is constructed here.

A continuous field lying in `A_m^k` for every `k` is smooth
(`contDiff_of_forall_mem_framedFieldSpace`), with bounded derivatives of every order
(`exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace`). Conversely, a smooth field
all of whose derivatives of `x - x_ref` are `O(exp (-c |z|))` at infinity, for some `c > 0`, lies
in `A_m^s` for every `s` (`mem_framedFieldSpace_of_isBigO_iteratedFDeriv_sub_referenceField`), by
the classical description of `H^k`
(`TemperedDistribution.mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv`). By the same
description, a `Cᵏ` field whose classical derivatives through order `k` are square integrable lies
in `sobolevFields k` (`mem_sobolevFields_of_contDiff`), so a field differing from a field of
`A_m^k` by such a field lies in `A_m^k` (`mem_framedFieldSpace_of_memLp_iteratedFDeriv_sub`).

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter MeasureTheory Module TemperedDistribution
open scoped ContDiff Topology SchwartzMap

/-! ### The reference field -/

/-- The reference pair `(referenceConnection f m, referenceSection f m)` in the real field
coordinates of `Vortex.equation`, where `a = i (b₁ ds + b₂ dt)` and `α = 2 (p + i q)`. -/
def referenceField (f : ContDiffBump (0 : ℝ)) (m : ℕ) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(referenceConnection f m z 1).im, (referenceConnection f m z I).im,
    (referenceSection f m z).re / 2, (referenceSection f m z).im / 2]

/-- The coordinates of the reference field. -/
theorem referenceField_apply (f : ContDiffBump (0 : ℝ)) (m : ℕ) (z : ℂ) :
    referenceField f m z =
      !₂[(referenceConnection f m z 1).im, (referenceConnection f m z I).im,
        (referenceSection f m z).re / 2, (referenceSection f m z).im / 2] := (rfl)

/-- The section of the reference field is the reference section. -/
@[simp]
theorem sectionValue_referenceField (f : ContDiffBump (0 : ℝ)) (m : ℕ) (z : ℂ) :
    sectionValue (referenceField f m) z = referenceSection f m z := by
  conv_rhs => rw [← re_add_im (referenceSection f m z)]
  rw [sectionValue_apply, referenceField_apply]
  simp only [Fin.isValue, Matrix.cons_val, ofReal_div, ofReal_ofNat]
  ring

/-- The connection coordinates of the reference field represent the reference one-form:
`referenceConnection f m z = i (b₁ ds + b₂ dt)`. -/
theorem referenceConnection_apply_eq_I_mul (f : ContDiffBump (0 : ℝ)) (m : ℕ) (z v : ℂ) :
    referenceConnection f m z v =
      I * ((referenceField f m z 0 * v.re + referenceField f m z 1 * v.im : ℝ) : ℂ) := by
  have hv : (v / z).im = v.re * (1 / z).im + v.im * (I / z).im := by
    simp only [div_im, one_re, one_im, I_re, I_im]
    ring
  simp only [referenceField_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    referenceConnection_apply, hv, mul_re, mul_im, neg_re, neg_im, natCast_re, natCast_im, I_re,
    I_im, ofReal_re, ofReal_im, ofReal_add, ofReal_mul, ofReal_neg, ofReal_natCast, ofReal_zero,
    ofReal_one]
  ring

/-- The reference field is smooth. -/
theorem contDiff_referenceField (f : ContDiffBump (0 : ℝ)) (m : ℕ) :
    ContDiff ℝ ∞ (referenceField f m) := by
  have hc (v : ℂ) : ContDiff ℝ ∞ (fun z ↦ referenceConnection f m z v) :=
    (contDiff_referenceConnection f m).clm_apply contDiff_const
  have hs := contDiff_referenceSection f m
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · exact imCLM.contDiff.comp (hc 1)
  · exact imCLM.contDiff.comp (hc I)
  · exact (reCLM.contDiff.comp hs).div_const 2
  · exact (imCLM.contDiff.comp hs).div_const 2

/-- Changing the radial cutoff changes the reference field by a compactly supported field. -/
theorem hasCompactSupport_referenceField_sub (f g : ContDiffBump (0 : ℝ)) (m : ℕ) :
    HasCompactSupport (referenceField f m - referenceField g m) := by
  have hc := hasCompactSupport_referenceConnection_sub f g m
  have hs := hasCompactSupport_referenceSection_sub f g m
  refine HasCompactSupport.intro' (hc.isCompact.union hs.isCompact)
    ((isClosed_tsupport _).union (isClosed_tsupport _)) fun z hz ↦ ?_
  simp only [Set.mem_union, not_or] at hz
  have hcz := sub_eq_zero.1
    (image_eq_zero_of_notMem_tsupport (f := referenceConnection f m - referenceConnection g m) hz.1)
  have hsz := sub_eq_zero.1
    (image_eq_zero_of_notMem_tsupport (f := referenceSection f m - referenceSection g m) hz.2)
  simp only [Pi.sub_apply, referenceField_apply, hcz, hsz, sub_self]

/-- Off a large disc, points are nonzero and lie where the cutoff of the reference pair is
inactive. -/
private theorem eventually_ne_zero_and_rOut_le (f : ContDiffBump (0 : ℝ)) :
    ∀ᶠ z in cocompact ℂ, z ≠ 0 ∧ f.rOut ≤ ‖z‖ ^ 2 := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (f.rOut + 1)] with z hz
  have hr := f.rOut_pos
  exact ⟨norm_pos_iff.1 (by linarith), by nlinarith⟩

/-- The degree-zero reference field differs from the vacuum by a compactly supported field. -/
theorem hasCompactSupport_referenceField_zero_sub_vacuumField (f : ContDiffBump (0 : ℝ)) :
    HasCompactSupport (referenceField f 0 - vacuumField) := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
  filter_upwards [eventually_ne_zero_and_rOut_le f] with z hz
  have hf0 : f (‖z‖ ^ 2) = 0 :=
    f.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg] using hz.2)
  ext i
  fin_cases i <;> simp [referenceField_apply, vacuumField_apply, hf0]

/-! ### The reference field off a disc -/

/-- A point outside the closed disc of radius `√f.rOut` lies off the cutoff disc of squared radius
`f.rOut`. -/
theorem rOut_lt_norm_sq_of_sqrt_lt (f : ContDiffBump (0 : ℝ)) {z : ℂ}
    (hz : √f.rOut < ‖z‖) : f.rOut < ‖z‖ ^ 2 :=
  (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hz)).1 hz

private theorem norm_pos_of_rOut_lt (f : ContDiffBump (0 : ℝ)) {z : ℂ}
    (hz : f.rOut < ‖z‖ ^ 2) : 0 < ‖z‖ := by
  nlinarith [f.rOut_pos, norm_nonneg z]

private theorem eventually_rOut_lt_norm_sq (f : ContDiffBump (0 : ℝ)) {z : ℂ}
    (hz : f.rOut < ‖z‖ ^ 2) : ∀ᶠ w in 𝓝 z, f.rOut < ‖w‖ ^ 2 :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2)).mem_nhds hz

/-- Off the disc of squared radius `f.rOut`, the reference field is `(-i m dθ, (z / |z|) ^ m)`: its
connection coefficients are `b₁ = m Im z / |z|²` and `b₂ = -m Re z / |z|²`. -/
theorem referenceField_eq_of_rOut_le (f : ContDiffBump (0 : ℝ)) (m : ℕ) {z : ℂ}
    (hz : f.rOut ≤ ‖z‖ ^ 2) :
    referenceField f m z = !₂[m * z.im / ‖z‖ ^ 2, -(m * z.re / ‖z‖ ^ 2),
      ((z / (‖z‖ : ℂ)) ^ m).re / 2, ((z / (‖z‖ : ℂ)) ^ m).im / 2] := by
  rw [referenceField_apply, referenceConnection_eq_angular f m hz,
    referenceConnection_eq_angular f m hz, referenceSection_eq_phase f m hz]
  simp [div_im, ← normSq_eq_norm_sq, mul_div_assoc, neg_div]

/-- Off the disc of squared radius `f.rOut`, the reference field is the field
`amplitudeField u (· ^ m)` reconstructed from the holomorphic factor `z ^ m` and the amplitude
`u = -m log |z|`. Its section is `z ^ m / |z| ^ m`, and its connection
`i (-∂₂u ds + ∂₁u dt)` is `-i m dθ`. -/
theorem referenceField_eventuallyEq_amplitudeField (f : ContDiffBump (0 : ℝ)) (m : ℕ) {z : ℂ}
    (hz : f.rOut < ‖z‖ ^ 2) :
    referenceField f m =ᶠ[𝓝 z] amplitudeField (fun w ↦ -(m * Real.log ‖w‖)) (· ^ m) := by
  filter_upwards [eventually_rOut_lt_norm_sq f hz] with w hw
  have hn := norm_pos_of_rOut_lt f hw
  -- The derivative of `m log |w|` is `v ↦ m ⟪w, v⟫ / |w|²`.
  have hd (v : ℂ) : fderiv ℝ (fun w : ℂ ↦ m * Real.log ‖w‖) w v =
      m * (w.re * v.re + w.im * v.im) / ‖w‖ ^ 2 := by
    rw [((hasFDerivAt_log_norm_of_ne (norm_pos_iff.1 hn)).const_mul (m : ℝ)).fderiv]
    simp only [smul_apply, coe_innerSL_apply, Complex.inner, mul_re, conj_re, conj_im,
      smul_eq_mul]
    ring
  have hs : (w / (‖w‖ : ℂ)) ^ m = (Real.exp (-(m * Real.log ‖w‖)) : ℂ) * w ^ m := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn, div_pow, div_eq_inv_mul]
    push_cast
    ring
  rw [referenceField_eq_of_rOut_le f m hw.le, hs, re_ofReal_mul, im_ofReal_mul]
  ext i
  fin_cases i <;> simp [hd, amplitudeField_apply_two, amplitudeField_apply_three]

/-- **The reference field is a vortex off a disc.** Off the disc of squared radius `f.rOut`, where
the reference field is `(-i m dθ, (z / |z|) ^ m)`, it solves the plane vortex equation: the
amplitude `-m log |z|` is harmonic there and the section has unit modulus. -/
theorem equation_referenceField_eq_zero (f : ContDiffBump (0 : ℝ)) (m : ℕ) {z : ℂ}
    (hz : f.rOut < ‖z‖ ^ 2) : equation (referenceField f m) z = 0 := by
  have hn := norm_pos_of_rOut_lt f hz
  have hu : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ -(m * Real.log ‖w‖)) z :=
    (((analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm
      (norm_pos_iff.1 hn)).const_smul (c := (m : ℝ))).neg
  rw [equation_congr_nhds (referenceField_eventuallyEq_amplitudeField f m hz),
    equation_amplitudeField_eq_zero_iff hu.1 (differentiableAt_pow m), hu.2.eq_of_nhds,
    two_mul, Real.exp_add, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn, norm_pow]
  field_simp
  norm_num

/-- **The vortex defect of the reference field is compactly supported.** It vanishes off the disc
of squared radius `f.rOut`. With `contDiff_equation` and `contDiff_referenceField`, it is a smooth
compactly supported field. -/
theorem hasCompactSupport_equation_referenceField (f : ContDiffBump (0 : ℝ)) (m : ℕ) :
    HasCompactSupport (equation (referenceField f m)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (√f.rOut)) fun z hz ↦ ?_
  exact equation_referenceField_eq_zero f m (rOut_lt_norm_sq_of_sqrt_lt f (by simpa using hz))

/-- Each coordinate of the vortex defect of the reference field, viewed as a complex function, is
compactly supported (`hasCompactSupport_equation_referenceField`). -/
theorem hasCompactSupport_ofReal_equation_referenceField_apply
    (f : ContDiffBump (0 : ℝ)) (m : ℕ) (i : Fin 3) :
    HasCompactSupport fun z ↦ (equation (referenceField f m) z i : ℂ) :=
  (hasCompactSupport_equation_referenceField f m).comp_left
    (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ (v i : ℂ)) (by simp)

/-- Each coordinate of the vortex defect of the reference field, viewed as a complex function, is
smooth. -/
theorem contDiff_ofReal_equation_referenceField_apply (f : ContDiffBump (0 : ℝ))
    (m : ℕ) (i : Fin 3) : ContDiff ℝ ∞ fun z ↦ (equation (referenceField f m) z i : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1
    (contDiff_equation (contDiff_referenceField f m) ENat.coe_top_add_one.le) i)

/-- **The reference field has bounded derivatives.** Each iterated derivative of each coordinate
of the reference field is bounded on the whole plane. The coordinates are real parts and imaginary
parts of the reference section and of coefficients of the reference connection, whose derivatives
are bounded. -/
theorem exists_norm_iteratedFDeriv_referenceField_apply_le (f : ContDiffBump (0 : ℝ)) (m : ℕ)
    (i : Fin 4) (n : ℕ) :
    ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ referenceField f m z i) z‖ ≤ C := by
  -- A real-linear functional of a smooth map with bounded derivatives has bounded derivatives.
  have hcomp {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (ℓ : ℂ →L[ℝ] ℝ)
      (hb : ∃ C, ∀ z, ‖iteratedFDeriv ℝ n g z‖ ≤ C) :
      ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ ℓ (g z)) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨‖ℓ‖ * C, fun z ↦ (ℓ.norm_iteratedFDeriv_comp_left hg.contDiffAt
      (by exact_mod_cast le_top)).trans ?_⟩
    gcongr
    exact hC z
  have hconn (v : ℂ) : ContDiff ℝ ∞ (fun z ↦ referenceConnection f m z v) :=
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (contDiff_referenceConnection f m)
  fin_cases i
  · simpa [referenceField_apply] using
      hcomp (hconn 1) imCLM (exists_norm_iteratedFDeriv_referenceConnection_apply_le f m n 1)
  · simpa [referenceField_apply] using
      hcomp (hconn I) imCLM (exists_norm_iteratedFDeriv_referenceConnection_apply_le f m n I)
  · simpa [referenceField_apply, div_eq_inv_mul] using hcomp (contDiff_referenceSection f m)
      ((1 / 2 : ℝ) • reCLM) (exists_norm_iteratedFDeriv_referenceSection_le f m n)
  · simpa [referenceField_apply, div_eq_inv_mul] using hcomp (contDiff_referenceSection f m)
      ((1 / 2 : ℝ) • imCLM) (exists_norm_iteratedFDeriv_referenceSection_le f m n)

/-- **The reference field has bounded derivatives, as a field.** Each iterated derivative of the
reference field is bounded on the whole plane, by the sum of the bounds for its coordinates
(`exists_norm_iteratedFDeriv_referenceField_apply_le`). -/
theorem exists_norm_iteratedFDeriv_referenceField_le (f : ContDiffBump (0 : ℝ)) (m n : ℕ) :
    ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (referenceField f m) z‖ ≤ C := by
  choose Cr hCr using fun i : Fin 4 ↦ exists_norm_iteratedFDeriv_referenceField_apply_le f m i n
  refine ⟨∑ i, Cr i, fun z ↦ ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.norm_iteratedFDeriv_le_sum
    ((contDiff_referenceField f m).contDiffAt.of_le (by exact_mod_cast le_top))).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  simpa using hCr i z

/-- Each coordinate of the reference field, viewed as a complex function, is smooth. -/
theorem contDiff_ofReal_referenceField_apply (f : ContDiffBump (0 : ℝ)) (m : ℕ) (i : Fin 4) :
    ContDiff ℝ ∞ fun z ↦ (referenceField f m z i : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 (contDiff_referenceField f m) i)

/-- Each coordinate of the reference field, viewed as a complex function, has bounded derivatives
of each order on the whole plane (`exists_norm_iteratedFDeriv_referenceField_apply_le`). -/
theorem exists_norm_iteratedFDeriv_ofReal_referenceField_apply_le (f : ContDiffBump (0 : ℝ))
    (m : ℕ) (i : Fin 4) (n : ℕ) :
    ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ (referenceField f m z i : ℂ)) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_referenceField_apply_le f m i n
  refine ⟨C, fun z ↦ ?_⟩
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((contDiff_euclidean.1 (contDiff_referenceField f m) i).contDiffAt (x := z))
    (i := n) (by exact_mod_cast le_top)
  exact (le_of_eq h).trans (hC z)

/-- Each coordinate of the reference field, viewed as a complex function, has temperate growth,
since it is smooth with bounded derivatives. -/
theorem hasTemperateGrowth_ofReal_referenceField_apply (f : ContDiffBump (0 : ℝ)) (m : ℕ)
    (i : Fin 4) : (fun z ↦ (referenceField f m z i : ℂ)).HasTemperateGrowth :=
  .of_norm_iteratedFDeriv_le (contDiff_ofReal_referenceField_apply f m i)
    (exists_norm_iteratedFDeriv_ofReal_referenceField_apply_le f m i)

/-! ### Sobolev fields -/

/-- The real space of pointwise representatives of `(L² ∩ H^s)(ℂ; ℝ⁴)` fields, which is the
Sobolev space `H^s(ℂ; ℝ⁴)` when `s ≥ 0`: each coordinate lies in `realSobolevFunctions ℂ s 2`, that
is, it agrees almost everywhere with a real `L²` function whose complexified tempered distribution
lies in the Bessel-potential space `H^s`. -/
def sobolevFields (s : ℝ) : Submodule ℝ (ℂ → EuclideanSpace ℝ (Fin 4)) where
  carrier := {y | ∀ i, (fun z ↦ y z i) ∈ realSobolevFunctions ℂ s 2}
  add_mem' {y₁ y₂} h₁ h₂ i := by
    convert add_mem (h₁ i) (h₂ i) using 1
    ext z
    simp
  zero_mem' i := by
    convert zero_mem (realSobolevFunctions ℂ s 2) using 1
    ext _
    simp
  smul_mem' c y h i := by
    convert Submodule.smul_mem _ c (h i) using 1
    ext z
    simp

/-- Membership in `sobolevFields s` (`L² ∩ H^s`), coordinate by coordinate. -/
theorem mem_sobolevFields {s : ℝ} {y : ℂ → EuclideanSpace ℝ (Fin 4)} :
    y ∈ sobolevFields s ↔ ∀ i, (fun z ↦ y z i) ∈ realSobolevFunctions ℂ s 2 :=
  Iff.rfl

open scoped BesselPotentialSpace in
/-- A real field lies in `sobolevFields s`, `s ≥ 0`, exactly when its coordinates are almost
everywhere the `L²` functions of elements of `H^s(ℂ)`. -/
theorem mem_sobolevFields_iff_exists_inclusionLp_ae_eq {s : ℝ} (hs : 0 ≤ s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} :
    y ∈ sobolevFields s ↔ ∃ u : Fin 4 → H^{s}(ℂ),
      ∀ a, ⇑(BesselPotentialSpace.inclusionLp hs (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ) := by
  simp only [mem_sobolevFields, mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq hs]
  exact ⟨fun h ↦ ⟨fun a ↦ (h a).choose, fun a ↦ (h a).choose_spec⟩,
    fun ⟨u, hu⟩ a ↦ ⟨u a, hu a⟩⟩

/-- Every field of `sobolevFields s` is square integrable, whatever the order `s`. -/
theorem memLp_of_mem_sobolevFields {s : ℝ} {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ sobolevFields s) : MemLp y 2 volume :=
  memLp_piLp_iff.2 fun i ↦ memLp_of_mem_realSobolevFunctions (mem_sobolevFields.1 hy i)

open BesselPotentialSpace in
/-- A real field whose four coordinates are represented by `v : Fin 4 → H^s(ℂ)`, `s ≥ 0`, is
square integrable. -/
theorem memLp_of_forall_inclusionLp_ae_eq {s : ℝ} (hs : 0 ≤ s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {v : Fin 4 → H^{s}(ℂ)}
    (hv : ∀ a, ⇑(inclusionLp hs (v a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) : MemLp y 2 volume :=
  memLp_of_mem_sobolevFields ((mem_sobolevFields_iff_exists_inclusionLp_ae_eq hs).2 ⟨v, hv⟩)

open BesselPotentialSpace in
/-- A real field whose four coordinates are represented by `v : Fin 4 → H^s(ℂ)`, `s ≥ 0`, has
`L²` norm at most `4 ‖v‖`. -/
theorem eLpNorm_le_of_forall_inclusionLp_ae_eq {s : ℝ} (hs : 0 ≤ s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {v : Fin 4 → H^{s}(ℂ)}
    (hv : ∀ a, ⇑(inclusionLp hs (v a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) :
    eLpNorm y 2 volume ≤ ENNReal.ofReal (4 * ‖v‖) := by
  have hy : MemLp y 2 volume := memLp_of_forall_inclusionLp_ae_eq hs hv
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  calc eLpNorm y 2 volume
      ≤ ∑ a, ‖b a‖ₑ * eLpNorm (fun z ↦ b.coord a (y z)) 2 volume :=
        b.eLpNorm_le_sum_enorm_mul_eLpNorm_coord hy.aestronglyMeasurable
    _ ≤ ∑ _a : Fin 4, ENNReal.ofReal ‖v‖ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hn : eLpNorm (fun z ↦ b.coord a (y z)) 2 volume =
            eLpNorm (inclusionLp hs (v a)) 2 volume :=
          eLpNorm_congr_norm_ae
            ((b.coord a).continuous_of_finiteDimensional.comp_aestronglyMeasurable
              hy.aestronglyMeasurable) (Lp.aestronglyMeasurable _)
            ((hv a).mono fun z hz ↦ by simp [b, hz])
        have hb : ‖b a‖ = 1 := by simp [b]
        rw [← ofReal_norm, hb, ENNReal.ofReal_one, one_mul, hn,
          ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal
          ((norm_inclusionLp_apply_le hs _).trans (norm_le_pi_norm v a))
    _ = ENNReal.ofReal (4 * ‖v‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- A field lies in `sobolevFields 0` exactly when it is square integrable. -/
@[simp]
theorem mem_sobolevFields_zero_iff {y : ℂ → EuclideanSpace ℝ (Fin 4)} :
    y ∈ sobolevFields 0 ↔ MemLp y 2 volume := by
  simp [mem_sobolevFields, memLp_piLp_iff]

/-- The section `2 (y₂ + i y₃)` of a field of `sobolevFields s` is square integrable. -/
theorem memLp_sectionValue_of_mem_sobolevFields {s : ℝ} {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ sobolevFields s) : MemLp (sectionValue y) 2 volume := by
  have h₂ := memLp_of_mem_realSobolevFunctions (mem_sobolevFields.1 hy 2)
  have h₃ := memLp_of_mem_realSobolevFunctions (mem_sobolevFields.1 hy 3)
  refine (((h₂.ofReal (K := ℂ)).add ((h₃.ofReal (K := ℂ)).mul_const I)).const_mul 2).ae_eq
    (.of_forall fun z ↦ ?_)
  simp [sectionValue_apply]

/-- The Sobolev field spaces decrease as the order increases. -/
theorem sobolevFields_mono {s s' : ℝ} (h : s' ≤ s) : sobolevFields s ≤ sobolevFields s' :=
  fun _ hy ↦ mem_sobolevFields.2 fun i ↦
    realSobolevFunctions_mono (by norm_num) (by norm_num) h (mem_sobolevFields.1 hy i)

/-- Membership in `sobolevFields s` is invariant under almost-everywhere equality. -/
theorem mem_sobolevFields_of_ae_eq {s : ℝ} {y y' : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ sobolevFields s) (h : y =ᵐ[volume] y') : y' ∈ sobolevFields s :=
  mem_sobolevFields.2 fun i ↦ mem_realSobolevFunctions_of_ae_eq (mem_sobolevFields.1 hy i)
    (h.mono fun z hz ↦ by simp only [hz])

/-- **Fields in every Sobolev space are smooth almost everywhere.** A field lying in
`sobolevFields k` for every `k` agrees almost everywhere with a smooth field, by the Sobolev
embedding applied to each coordinate. -/
theorem exists_contDiff_ae_eq_of_forall_mem_sobolevFields {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ∀ k : ℕ, y ∈ sobolevFields k) :
    ∃ y' : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ y' ∧ y =ᵐ[volume] y' := by
  choose g hg hyg using fun i ↦
    exists_contDiff_ae_eq_of_forall_mem_realSobolevFunctions fun k ↦ mem_sobolevFields.1 (hy k) i
  refine ⟨fun z ↦ WithLp.toLp 2 fun i ↦ g i z, contDiff_euclidean.2 fun i ↦ by simpa using hg i,
    ?_⟩
  filter_upwards [ae_all_iff.2 hyg] with z hz
  ext i
  simp [hz i]

/-- For `n + 1 < s`, a continuous variation in `H^s` is `C^n`, by the Sobolev embedding of each
coordinate. -/
theorem contDiff_of_mem_sobolevFields {s : ℝ} {n : ℕ} (hs : n + 1 < s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields s) (hyc : Continuous y) :
    ContDiff ℝ n y :=
  contDiff_euclidean.2 fun i ↦ contDiff_of_mem_realSobolevFunctions
    (finrank_real_complex_add_two_mul_lt_two_mul hs) (mem_sobolevFields.1 hy i)
    ((PiLp.continuous_apply 2 _ i).comp hyc)

/-- A smooth compactly supported field lies in every Sobolev space. -/
theorem mem_sobolevFields_of_hasCompactSupport {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContDiff ℝ ∞ y) (hc : HasCompactSupport y) (s : ℝ) : y ∈ sobolevFields s :=
  mem_sobolevFields.2 fun i ↦ mem_realSobolevFunctions_of_hasCompactSupport
    (contDiff_euclidean.1 hy i) (hc.comp_left (g := fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) rfl) s

/-- **`Cᵏ` fields with square-integrable derivatives are Sobolev fields.** A field of class `Cᵏ`
whose classical derivatives through order `k` are square integrable lies in `H^k(ℂ; ℝ⁴)`,
coordinate by coordinate. -/
theorem mem_sobolevFields_of_contDiff {k : ℕ} {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContDiff ℝ k y) (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i y) 2 volume) :
    y ∈ sobolevFields k :=
  mem_sobolevFields.2 fun j ↦ by
    set L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv ENNReal.one_lt_two
      ENNReal.ofNat_ne_top (L.contDiff.comp hy) fun i hi ↦
        L.memLp_iteratedFDeriv_comp_left hy (by exact_mod_cast hi) (hmem i hi)

/-- **Decay of continuous Sobolev fields.** For `s > 1`, a continuous field in `sobolevFields s`
tends to zero at infinity: by Sobolev embedding each coordinate agrees almost everywhere with a
continuous function vanishing at infinity, hence everywhere. -/
theorem tendsto_cocompact_of_mem_sobolevFields {s : ℝ} (hs : 1 < s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields s) (hcont : Continuous y) :
    Tendsto y (cocompact ℂ) (𝓝 0) := by
  have hs' := finrank_real_complex_lt_two_mul hs
  have h : Tendsto (fun z ↦ WithLp.ofLp (y z)) (cocompact ℂ) (𝓝 0) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_cocompact_of_mem_realSobolevFunctions hs'
      (mem_sobolevFields.1 hy i) ((PiLp.continuous_apply 2 _ i).comp hcont)
  simpa [Function.comp_def] using ((PiLp.continuous_toLp 2 _).tendsto 0).comp h

/-- **`Cⁿ` representatives of Sobolev fields.** For `s > n + 1`, a field in `sobolevFields s`
agrees almost everywhere with a `Cⁿ` field, which lies in `sobolevFields s` as well
(`mem_sobolevFields_of_ae_eq`). -/
theorem exists_contDiff_ae_eq_of_mem_sobolevFields {s : ℝ} {n : ℕ} (hs : n + 1 < s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields s) :
    ∃ y' : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ n y' ∧ y =ᵐ[volume] y' := by
  choose g hg hyg using fun i ↦
    exists_contDiff_ae_eq_of_mem_realSobolevFunctions
      (finrank_real_complex_add_two_mul_lt_two_mul hs) (mem_sobolevFields.1 hy i)
  refine ⟨fun z ↦ WithLp.toLp 2 fun i ↦ g i z, contDiff_euclidean.2 fun i ↦ by simpa using hg i, ?_⟩
  filter_upwards [ae_all_iff.2 hyg] with z hz
  ext i
  simpa using hz i

/-- **Bounded derivatives of continuous Sobolev fields.** For `s > n + 1`, every coordinate of a
continuous field in `sobolevFields s` has bounded `n`-th derivative on the whole plane. -/
theorem exists_norm_iteratedFDeriv_apply_le_of_mem_sobolevFields {s : ℝ} {n : ℕ} (hs : n + 1 < s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields s) (hcont : Continuous y)
    (i : Fin 4) : ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ y z i) z‖ ≤ C :=
  exists_norm_iteratedFDeriv_le_of_mem_realSobolevFunctions
    (finrank_real_complex_add_two_mul_lt_two_mul hs) (mem_sobolevFields.1 hy i)
    ((PiLp.continuous_apply 2 _ i).comp hcont) le_rfl

/-! ### The affine field space -/

/-- The affine space `A_m^s = referenceField f m + sobolevFields s` of framed degree-`m` plane
vortex fields, whose direction is `L² ∩ H^s` (all of `H^s` when `s ≥ 0`). It does not depend on
the cutoff `f` (`framedFieldSpace_eq`). -/
def framedFieldSpace (f : ContDiffBump (0 : ℝ)) (m : ℕ) (s : ℝ) :
    AffineSubspace ℝ (ℂ → EuclideanSpace ℝ (Fin 4)) :=
  AffineSubspace.mk' (referenceField f m) (sobolevFields s)

/-- A field lies in `A_m^s` exactly when its difference from the reference field lies in
`sobolevFields s`. -/
theorem mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s : ℝ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} :
    x ∈ framedFieldSpace f m s ↔ x - referenceField f m ∈ sobolevFields s :=
  AffineSubspace.mem_mk'

/-- The space `A_m^s` is modeled on `sobolevFields s`. -/
@[simp]
theorem direction_framedFieldSpace (f : ContDiffBump (0 : ℝ)) (m : ℕ) (s : ℝ) :
    (framedFieldSpace f m s).direction = sobolevFields s :=
  AffineSubspace.direction_mk' _ _

/-- The reference field is a framed field of degree `m`. -/
theorem referenceField_mem_framedFieldSpace (f : ContDiffBump (0 : ℝ)) (m : ℕ) (s : ℝ) :
    referenceField f m ∈ framedFieldSpace f m s :=
  AffineSubspace.self_mem_mk' _ _

/-- The affine field space does not depend on the radial cutoff of the reference field. -/
theorem framedFieldSpace_eq (f g : ContDiffBump (0 : ℝ)) (m : ℕ) (s : ℝ) :
    framedFieldSpace f m s = framedFieldSpace g m s :=
  AffineSubspace.mk'_eq_mk'_iff.2 <| mem_sobolevFields_of_hasCompactSupport
    ((contDiff_referenceField f m).sub (contDiff_referenceField g m))
    (hasCompactSupport_referenceField_sub f g m) s

/-- The affine field spaces decrease as the Sobolev order increases. -/
theorem framedFieldSpace_mono (f : ContDiffBump (0 : ℝ)) (m : ℕ) {s s' : ℝ} (h : s' ≤ s) :
    framedFieldSpace f m s ≤ framedFieldSpace f m s' :=
  (AffineSubspace.mk'_le_mk'_iff _).2 (sobolevFields_mono h)

/-- The vacuum is a framed field of degree zero. -/
theorem vacuumField_mem_framedFieldSpace (f : ContDiffBump (0 : ℝ)) (s : ℝ) :
    vacuumField ∈ framedFieldSpace f 0 s := by
  rw [mem_framedFieldSpace, ← neg_sub]
  refine Submodule.neg_mem _ (mem_sobolevFields_of_hasCompactSupport ?_
    (hasCompactSupport_referenceField_zero_sub_vacuumField f) s)
  rw [funext vacuumField_apply]
  exact (contDiff_referenceField f 0).sub contDiff_const

/-! ### Behaviour at infinity -/

/-- For `s > 1`, a continuous field in `A_m^s` tends to the reference field at infinity. -/
theorem tendsto_sub_referenceField {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s : ℝ} (hs : 1 < s)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m s)
    (hcont : Continuous x) :
    Tendsto (x - referenceField f m) (cocompact ℂ) (𝓝 0) :=
  tendsto_cocompact_of_mem_sobolevFields hs (mem_framedFieldSpace.1 hx)
    (hcont.sub (contDiff_referenceField f m).continuous)

/-- **End framing.** For `s > 1`, the section of a continuous field in `A_m^s` times the inverse
winding phase `(z / |z|)^(-m)` tends to one at infinity. -/
theorem tendsto_sectionValue_mul_inv_pow {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s : ℝ}
    (hs : 1 < s) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m s)
    (hcont : Continuous x) :
    Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) := by
  -- The section defect `α - α_m` is the section of the field defect `x - x_m`.
  have hd : Tendsto (fun z ↦ sectionValue x z - referenceSection f m z) (cocompact ℂ) (𝓝 0) :=
    (tendsto_sectionValue_zero (tendsto_sub_referenceField hs hx hcont)).congr fun z ↦ by
      rw [sectionValue_sub, sectionValue_referenceField]
  -- Off a large disc the reference section is the unit winding phase.
  have hsmall : Tendsto (fun z ↦ (sectionValue x z - referenceSection f m z) *
      ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hd)
    filter_upwards [eventually_ne_zero_and_rOut_le f] with z hz
    simp [norm_ne_zero_iff.2 hz.1]
  have := (tendsto_const_nhds (x := (1 : ℂ))).add hsmall
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ne_zero_and_rOut_le f] with z hz
  obtain ⟨hz0, hz2⟩ := hz
  have hphase : (z / (‖z‖ : ℂ)) ^ m ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hz0 (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)))
  rw [referenceSection_eq_phase f m hz2, sub_mul, mul_inv_cancel₀ hphase]
  ring

/-- For `s > 1`, the squared modulus `|α|² = 4 (p² + q²)` of a continuous field in `A_m^s`
tends to one at infinity. -/
theorem tendsto_normSq_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s : ℝ}
    (hs : 1 < s) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m s)
    (hcont : Continuous x) :
    Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) :=
  tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow (tendsto_sectionValue_mul_inv_pow hs hx hcont)

/-- **Fields in `A_m^s` are `Cⁿ` above the threshold** `s > n + 1`. A continuous field lying in
`A_m^s` is of class `Cⁿ`, by the Sobolev embedding of `H^s(ℂ)` into `Cⁿ`. -/
theorem contDiff_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m n : ℕ} {s : ℝ}
    (hs : n + 1 < s) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x)
    (hmem : x ∈ framedFieldSpace f m s) : ContDiff ℝ n x := by
  simpa using (contDiff_of_mem_sobolevFields hs (mem_framedFieldSpace.1 hmem)
    (hx.sub (contDiff_referenceField f m).continuous)).add
    ((contDiff_referenceField f m).of_le (by exact_mod_cast le_top))

/-- **Bounded derivatives in the affine field space.** For `s > n + 1`, each coordinate of a
continuous field in `A_m^s` has bounded `n`-th derivative on the whole plane: the reference field
has bounded derivatives, and so has the defect, by the Sobolev embedding. -/
theorem exists_norm_iteratedFDeriv_le_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)}
    {m n : ℕ} {s : ℝ} (hs : n + 1 < s) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x)
    (hmem : x ∈ framedFieldSpace f m s) (i : Fin 4) :
    ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C := by
  have hyc := hx.sub (contDiff_referenceField f m).continuous
  have hyd := contDiff_euclidean.1
    (contDiff_of_mem_sobolevFields hs (mem_framedFieldSpace.1 hmem) hyc) i
  obtain ⟨C₁, hC₁⟩ := exists_norm_iteratedFDeriv_apply_le_of_mem_sobolevFields hs
    (mem_framedFieldSpace.1 hmem) hyc i
  obtain ⟨C₂, hC₂⟩ := exists_norm_iteratedFDeriv_referenceField_apply_le f m i n
  have href : ContDiff ℝ n fun z ↦ referenceField f m z i :=
    (contDiff_euclidean.1 (contDiff_referenceField f m) i).of_le (by exact_mod_cast le_top)
  have hsplit : (fun z ↦ x z i) =
      (fun z ↦ (x - referenceField f m) z i) + fun z ↦ referenceField f m z i := by
    ext1 z
    simp
  refine ⟨C₁ + C₂, fun z ↦ ?_⟩
  rw [hsplit, iteratedFDeriv_add_apply hyd.contDiffAt href.contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hC₁ z) (hC₂ z))

/-- For `s > 1`, the section of a continuous field in `A_m^s` is nonzero somewhere, since its
squared modulus tends to one at infinity. -/
theorem exists_sectionValue_ne_zero_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ}
    {s : ℝ} (hs : 1 < s) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m s)
    (hcont : Continuous x) : ∃ z, sectionValue x z ≠ 0 := by
  obtain ⟨z, hz⟩ :=
    ((tendsto_normSq_of_mem_framedFieldSpace hs hx hcont).eventually_ne one_ne_zero).exists
  exact ⟨z, fun h ↦ hz (by rw [(sectionValue_eq_zero_iff x z).1 h]; norm_num)⟩

/-- **The modulus bound in the affine field space.** For `s > 1`, every vortex in `A_m^s` with
continuous connection and `C²` section satisfies `|α| ≤ 1` everywhere. -/
theorem normSq_le_one_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s : ℝ}
    (hs : 1 < s) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m s)
    (hb₁ : Continuous (fun w ↦ x w 0)) (hb₂ : Continuous (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) (z : ℂ) :
    4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ 1 := by
  have hcont : Continuous x := by
    refine contDiff_zero.1 (contDiff_euclidean.2 fun i ↦ contDiff_zero.2 ?_)
    fin_cases i
    exacts [hb₁, hb₂, hp.continuous, hq.continuous]
  exact normSq_le_one_of_tendsto hp hq hsol
    (tendsto_normSq_of_mem_framedFieldSpace hs hx hcont) z

/-- A continuous field of the affine space `A_m^s`, `s > 1`, is bounded: it tends to the
reference field at infinity, and the reference field is bounded. -/
theorem exists_norm_le_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s : ℝ}
    (hs : 1 < s) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m s)
    (hcont : Continuous x) : ∃ C, ∀ z, ‖x z‖ ≤ C := by
  -- The coordinates of the reference field are bounded.
  choose B hB using fun i ↦ exists_norm_iteratedFDeriv_referenceField_apply_le f m i 0
  have href (z : ℂ) : ‖referenceField f m z‖ ≤ √(∑ i, B i ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    gcongr with i
    simpa [norm_iteratedFDeriv_zero] using hB i z
  -- The difference `x - x_m` is continuous and tends to zero at infinity.
  let d : ZeroAtInftyContinuousMap ℂ (EuclideanSpace ℝ (Fin 4)) :=
    ⟨⟨x - referenceField f m, hcont.sub (contDiff_referenceField f m).continuous⟩,
      tendsto_sub_referenceField hs hx hcont⟩
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.1 d.isBounded_range
  refine ⟨D + √(∑ i, B i ^ 2), fun z ↦ ?_⟩
  calc ‖x z‖ = ‖(x z - referenceField f m z) + referenceField f m z‖ := by rw [sub_add_cancel]
    _ ≤ D + √(∑ i, B i ^ 2) := (norm_add_le _ _).trans (add_le_add (hD _ ⟨z, rfl⟩) (href z))

/-! ### Fields in every `A_m^k` -/

/-- **Fields in every `A_m^k` are smooth.** A continuous field lying in `A_m^k` for every `k` is
smooth, by the Sobolev embedding of `H^(k+2)(ℂ)` into `C^k`. -/
theorem contDiff_of_forall_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k) : ContDiff ℝ ∞ x :=
  contDiff_infty.2 fun n ↦
    contDiff_of_mem_framedFieldSpace (by push_cast; linarith) hx (hmem (n + 2))

/-- A continuous field lying in `A_m^k` for every `k` has `|α|² = 4 (p² + q²) → 1` at infinity
(`tendsto_normSq_of_mem_framedFieldSpace` in `A_m^2`). -/
theorem tendsto_normSq_of_forall_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k) :
    Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) :=
  tendsto_normSq_of_mem_framedFieldSpace one_lt_two (by exact_mod_cast hmem 2) hx

/-- A continuous field lying in `A_m^k` for every `k` has bounded derivatives of every order:
each coordinate has bounded `n`-th derivative on the whole plane
(`exists_norm_iteratedFDeriv_le_of_mem_framedFieldSpace` in `A_m^(n+2)`). -/
theorem exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)}
    {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k) (i : Fin 4) (n : ℕ) :
    ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C :=
  exists_norm_iteratedFDeriv_le_of_mem_framedFieldSpace (by push_cast; linarith) hx (hmem (n + 2))
    i

/-- **Exponentially decaying fields lie in every `A_m^s`.** A smooth field `x` such that every
derivative of `x - x_ref` is `O(exp (-c |z|))` at infinity, for some `c > 0`, lies in the affine
Sobolev space `A_m^s` for every real `s`. -/
theorem mem_framedFieldSpace_of_isBigO_iteratedFDeriv_sub_referenceField
    {f : ContDiffBump (0 : ℝ)} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x)
    {c : ℝ} (hc : 0 < c)
    (hdec : ∀ n : ℕ, iteratedFDeriv ℝ n (x - referenceField f m) =O[cocompact ℂ]
      fun z ↦ Real.exp (-(c * ‖z‖))) (s : ℝ) :
    x ∈ framedFieldSpace f m s := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  refine framedFieldSpace_mono f m hk (mem_framedFieldSpace.2 (mem_sobolevFields.2 fun i ↦ ?_))
  have hy : ContDiff ℝ ∞ (x - referenceField f m) := hx.sub (contDiff_referenceField f m)
  have hyi : ContDiff ℝ ∞ fun z ↦ (x - referenceField f m) z i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp hy
  refine TemperedDistribution.mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv
    (by norm_num) (by norm_num) (hyi.of_le (by exact_mod_cast le_top)) fun n _ ↦ ?_
  exact (hyi.continuous_iteratedFDeriv (by exact_mod_cast le_top)).memLp_of_isBigO_exp_neg_mul_norm
    hc ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).isBigO_iteratedFDeriv_comp_left
      hy (by exact_mod_cast le_top) (hdec n)) 2

/-- **Classical fields of `A_m^k`.** If `x` lies in `A_m^k` and `w - x` is of class `Cᵏ` with
square-integrable derivatives through order `k`, then `w` lies in `A_m^k`. -/
theorem mem_framedFieldSpace_of_memLp_iteratedFDeriv_sub {f : ContDiffBump (0 : ℝ)} {m k : ℕ}
    {x w : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ framedFieldSpace f m k) (hw : ContDiff ℝ k (w - x))
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (w - x)) 2) : w ∈ framedFieldSpace f m k := by
  rw [mem_framedFieldSpace] at hx ⊢
  simpa using add_mem (mem_sobolevFields_of_contDiff hw hmem) hx

end TauCeti.Vortex
