/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.VacuumOperator.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The smooth plane vortex equation and its deformation complex

Write a field as `x = (b₁, b₂, p, q)`, representing the imaginary connection
`a = i (b₁ ds + b₂ dt)` and section `α = 2 (p + i q)`. The coefficient metric
`|b|² + |δα|² / 4` is then the Euclidean metric on variations of `x`.
Fields take values in `EuclideanSpace ℝ (Fin 4)` and equation defects in
`EuclideanSpace ℝ (Fin 3)`, with these Euclidean coefficient norms.
`sectionValue x` is the section `α` of a field `x`, and `sectionVariation F` is the variation
of the section alone by `F`, with no connection part.
`equation x` has three real components: the defect in
`*iF_a = (1 - |α|²) / 8` and the real and imaginary parts of `∂bar_a α`.
The convention is `∂bar_a α = (∇₁α + i ∇₂α) / 2`, with `∇ = d + a`.
`phaseGauge` realizes the action of `exp (i f)`; its composition law holds for
differentiable phases, and its first variation requires no phase regularity.
Covariance of the equation requires `C²` phases. Where the section does not vanish,
`∂bar_a α = 0` determines the connection from the section (`eq_of_forall_section_eq`).
Where `∂bar_a α = 0`, the covariant derivative is complex linear,
`d_a α (v) = v · d_a α (1)` (`covariantDerivative_eq_mul_of_equation_eq_zero`), so
`|d_a α (v)| = |v| |d_a α (1)|` (`norm_covariantDerivative_eq_mul_of_equation_eq_zero`), and it
controls the gradient of `|α|²` through `(∂_s |α|²)² + (∂_t |α|²)² = 4 |α|² |d_a α (1)|²`
(`fderiv_normSq_apply_one_sq_add_apply_I_sq`), so `4 |α|² |d_a α (1)|² ≤ 2 |∇ |α|²|²`
(`mul_sq_norm_covariantDerivative_one_le`) and `|d_a α (1)| ≤ |∇ |α|²|` where `|α|² ≥ 1 / 2`
(`norm_covariantDerivative_one_le_norm_fderiv_normSq`).
With the curvature equation, this linearity gives the energy density of a solution as
`(65 / 64) (1 - |α|²)² + 2 |d_a α (1)|²` (`energyDensity_eq_of_equation_eq_zero`), so bounds on
the modulus defect and on `|d_a α (1)|` bound it (`energyDensity_le_of_equation_eq_zero`); in
particular it is continuous on a solution with continuous `b₁` and `C¹` section
(`continuous_energyDensity_of_equation_eq_zero`).

`equation_add_smul` gives the exact quadratic expansion, whose quadratic remainder
`quadraticTerm` is the diagonal of the bilinear map `quadraticTermBilinear` and is homogeneous of
degree two under real weights (`quadraticTerm_fun_smul`), and `hasDerivAt_equation` identifies
`linearizedEquation` as its first variation. For the
charge-one infinitesimal gauge action `gaugeDirection x f`, the off-shell composition is
`(0, -f * (equation x)₂, f * (equation x)₁)`. Consequently it vanishes at every
solution, giving the differential-complex identity without a gauge-fixing assumption.
For a family of fields `F_q` depending on a parameter, the section of the velocity
`w ↦ ∂_v F_p (w)` is the velocity of the sections (`sectionValue_fderiv`), and if the family is
jointly `C²` and solves the equation near `p`, its velocity solves the linearized equation
(`linearizedEquation_fderiv_eq_zero`), by swapping the parameter and spatial derivatives
(`TauCeti.fderiv_fderiv_slice_piLp_apply_comm`).
The vacuum is `(0, 0, 1/2, 0)`; its linearization agrees with the last three rows of
`vacuumOperator`. This is a smooth differential expression; no completed field space,
Fredholm property or quotient construction is asserted.

The normalization follows `TauCeti.Vortex.vacuumOperator` and A. Jaffe and C. H. Taubes,
*Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter
open scoped Topology

/-- The three real defects of the plane vortex equation in the coordinates
`a = i (x₀ ds + x₁ dt)`, `α = 2 (x₂ + i x₃)`. -/
def equation (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[fderiv ℝ (fun w ↦ x w 0) z I - fderiv ℝ (fun w ↦ x w 1) z 1 +
      (4 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 8,
    fderiv ℝ (fun w ↦ x w 2) z 1 - fderiv ℝ (fun w ↦ x w 3) z I -
      x z 0 * x z 3 - x z 1 * x z 2,
    fderiv ℝ (fun w ↦ x w 3) z 1 + fderiv ℝ (fun w ↦ x w 2) z I +
      x z 0 * x z 2 - x z 1 * x z 3]

/-- The actual section `α = 2(p + i q)` represented by a real vortex field. -/
def sectionValue (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℂ :=
  2 * ((x z 2 : ℂ) + (x z 3 : ℂ) * I)

/-- The section in the real field coordinates. -/
theorem sectionValue_apply (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue x z = 2 * ((x z 2 : ℂ) + (x z 3 : ℂ) * I) := (rfl)

/-- The real part of the section `α = 2 (p + i q)` is `2 p`. -/
@[simp]
theorem sectionValue_re (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    (sectionValue x z).re = 2 * x z 2 := by
  simp [sectionValue_apply]

/-- The imaginary part of the section `α = 2 (p + i q)` is `2 q`. -/
@[simp]
theorem sectionValue_im (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    (sectionValue x z).im = 2 * x z 3 := by
  simp [sectionValue_apply]

/-- The real part of `conj α_x α_y` in the field coordinates: `4 (p_x p_y + q_x q_y)`. -/
theorem conj_sectionValue_mul_sectionValue_re (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    (starRingEnd ℂ (sectionValue x z) * sectionValue y z).re =
      4 * (x z 2 * y z 2 + x z 3 * y z 3) := by
  simp only [mul_re, conj_re, conj_im, sectionValue_re, sectionValue_im]
  ring

/-- The imaginary part of `conj α_x α_y` in the field coordinates: `4 (p_x q_y - q_x p_y)`. -/
theorem conj_sectionValue_mul_sectionValue_im (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    (starRingEnd ℂ (sectionValue x z) * sectionValue y z).im =
      4 * (x z 2 * y z 3 - x z 3 * y z 2) := by
  simp only [mul_im, conj_re, conj_im, sectionValue_re, sectionValue_im]
  ring

/-- The section of a sum of fields is the sum of their sections. -/
@[simp]
theorem sectionValue_add (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue (x + y) z = sectionValue x z + sectionValue y z := by
  simp only [sectionValue_apply, Pi.add_apply, PiLp.add_apply, ofReal_add]
  ring

/-- The section of a real multiple of a field is the multiple of its section. -/
@[simp]
theorem sectionValue_smul (t : ℝ) (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue (t • x) z = t * sectionValue x z := by
  simp only [sectionValue_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ofReal_mul]
  ring

/-- The section of a difference of fields is the difference of their sections. -/
@[simp]
theorem sectionValue_sub (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue (x - y) z = sectionValue x z - sectionValue y z := by
  simp only [sectionValue_apply, Pi.sub_apply, PiLp.sub_apply, ofReal_sub]
  ring

/-- The section is `c` exactly when the real section coordinates are `c.re / 2` and
`c.im / 2`. -/
theorem sectionValue_eq_iff {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z c : ℂ} :
    sectionValue x z = c ↔ x z 2 = c.re / 2 ∧ x z 3 = c.im / 2 := by
  simp only [Complex.ext_iff, sectionValue_apply, mul_re, mul_im, add_re, add_im, ofReal_re,
    ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The section of the zero field vanishes. -/
@[simp]
theorem sectionValue_zero (z : ℂ) : sectionValue 0 z = 0 := by
  simp [sectionValue_apply]

/-- The section of a finite sum of fields is the sum of their sections. -/
@[simp]
theorem sectionValue_sum {ι : Type*} (s : Finset ι) (x : ι → ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : sectionValue (∑ i ∈ s, x i) z = ∑ i ∈ s, sectionValue (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, sectionValue_add, ih, Finset.sum_insert hi]

/-- Two fields agree at a point when their connection coordinates and their sections agree
there. -/
theorem apply_eq_of_sectionValue_eq {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (h₀ : x z 0 = y z 0) (h₁ : x z 1 = y z 1) (hs : sectionValue x z = sectionValue y z) :
    x z = y z := by
  have h₂ := congrArg re hs
  have h₃ := congrArg im hs
  simp only [sectionValue_apply, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re,
    I_im, re_ofNat, im_ofNat] at h₂ h₃
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · simp only [Fin.reduceFinMk, Fin.isValue]
    linarith
  · simp only [Fin.reduceFinMk, Fin.isValue]
    linarith

/-- The **variation of the section alone** by `F`: zero connection variation and section
variation `δα = F`, in the real coordinates of `TauCeti.Vortex.equation`. -/
def sectionVariation (F : ℂ → ℂ) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, (F z).re / 2, (F z).im / 2]

/-- The first connection component of the variation of the section alone vanishes. -/
@[simp]
theorem sectionVariation_apply_zero (F : ℂ → ℂ) (z : ℂ) : sectionVariation F z 0 = 0 :=
  (rfl)

/-- The second connection component of the variation of the section alone vanishes. -/
@[simp]
theorem sectionVariation_apply_one (F : ℂ → ℂ) (z : ℂ) : sectionVariation F z 1 = 0 :=
  (rfl)

/-- The real section component of the variation of the section alone by `F`. -/
@[simp]
theorem sectionVariation_apply_two (F : ℂ → ℂ) (z : ℂ) :
    sectionVariation F z 2 = (F z).re / 2 :=
  (rfl)

/-- The imaginary section component of the variation of the section alone by `F`. -/
@[simp]
theorem sectionVariation_apply_three (F : ℂ → ℂ) (z : ℂ) :
    sectionVariation F z 3 = (F z).im / 2 :=
  (rfl)

/-- The section variation of `sectionVariation F` is `F`. -/
@[simp]
theorem sectionValue_sectionVariation (F : ℂ → ℂ) (z : ℂ) :
    sectionValue (sectionVariation F) z = F z := by
  apply Complex.ext <;> simp [sectionValue_apply] <;> ring

/-- Two variations of the section alone agree at a point exactly when their sections do. -/
@[simp]
theorem sectionVariation_left_inj {F G : ℂ → ℂ} {z : ℂ} :
    sectionVariation F z = sectionVariation G z ↔ F z = G z := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [sectionVariation, h]⟩
  have hs : sectionValue (sectionVariation F) z = sectionValue (sectionVariation G) z := by
    simp only [sectionValue_apply, h]
  simpa using hs

/-- The variation of the section alone by zero is zero. -/
@[simp]
theorem sectionVariation_zero : sectionVariation 0 = 0 := by
  ext z i
  fin_cases i <;> simp [sectionVariation]

/-- The variation of the section alone is additive in the section variation. -/
theorem sectionVariation_add (F G : ℂ → ℂ) :
    sectionVariation (F + G) = sectionVariation F + sectionVariation G := by
  ext z i
  fin_cases i <;> simp [sectionVariation, add_div]

/-- The variation of the section alone commutes with real scalar multiplication. -/
theorem sectionVariation_smul (r : ℝ) (F : ℂ → ℂ) :
    sectionVariation (r • F) = r • sectionVariation F := by
  ext z i
  fin_cases i <;> simp [sectionVariation, mul_div_assoc]

/-- A field is the variation of the section alone by `F` at a point exactly when its connection
coordinates vanish there and its section is `F`. -/
theorem eq_sectionVariation_iff {y : ℂ → EuclideanSpace ℝ (Fin 4)} {F : ℂ → ℂ} {z : ℂ} :
    y z = sectionVariation F z ↔ y z 0 = 0 ∧ y z 1 = 0 ∧ sectionValue y z = F z := by
  refine ⟨fun h ↦ ?_, fun ⟨h₀, h₁, hs⟩ ↦ apply_eq_of_sectionValue_eq h₀ h₁ (by simp [hs])⟩
  have hs : sectionValue y z = sectionValue (sectionVariation F) z := by
    simp only [sectionValue_apply, h]
  simp [h, hs]

/-- The variation of the section alone by a `Cⁿ` function is `Cⁿ`. -/
theorem contDiff_sectionVariation {F : ℂ → ℂ} {n : WithTop ℕ∞} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (sectionVariation F) := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simpa [sectionVariation] using contDiff_const
  · simpa [sectionVariation] using contDiff_const
  · simpa [sectionVariation] using (reCLM.contDiff.comp hF).div_const 2
  · simpa [sectionVariation] using (imCLM.contDiff.comp hF).div_const 2

/-- The squared modulus `|α|² = 4 (p² + q²)` of the section in the real field coordinates. -/
theorem sq_norm_sectionValue (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ‖sectionValue x z‖ ^ 2 = 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
  rw [sectionValue_apply, ← normSq_eq_norm_sq, normSq_apply]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

/-- The squared modulus `|α|² = 4 (p² + q²)` of the section, as `Complex.normSq`. -/
theorem normSq_sectionValue (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    normSq (sectionValue x z) = 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
  rw [normSq_eq_norm_sq, sq_norm_sectionValue]

/-- A lower bound `c² < 4 (p² + q²)` on the squared modulus of the section in the real field
coordinates bounds its modulus: `c < |α|`. -/
theorem lt_norm_sectionValue_of_sq_lt {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} {c : ℝ}
    (h : c ^ 2 < 4 * (x z 2 ^ 2 + x z 3 ^ 2)) : c < ‖sectionValue x z‖ :=
  lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rwa [sq_norm_sectionValue])

/-- The potential `P = |α|² / 4` in terms of the section `α`. -/
theorem ofReal_sq_add_sq_eq_conj_sectionValue_mul_sectionValue_div_four
    (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ((x z 2 ^ 2 + x z 3 ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ (sectionValue x z) * sectionValue x z / 4 := by
  apply Complex.ext <;> simp [sectionValue_apply, sq] <;> ring

/-- The section of a field is bounded by the field: `|α| ≤ 2 |x|`. -/
theorem norm_sectionValue_le (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ‖sectionValue x z‖ ≤ 2 * ‖x z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), sq_norm_sectionValue, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  nlinarith [sq_nonneg (x z 0), sq_nonneg (x z 1)]

/-- The section of a field is bounded by its section coordinates: `|α| ≤ 2 (|p| + |q|)`. -/
theorem norm_sectionValue_le_two_mul_abs_add_abs (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ‖sectionValue x z‖ ≤ 2 * (|x z 2| + |x z 3|) := by
  rw [sectionValue_apply, norm_mul, Complex.norm_two]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The section of a field vanishes exactly where `p ^ 2 + q ^ 2` does, for `p, q` its real
coordinates. -/
theorem sectionValue_eq_zero_iff (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue x z = 0 ↔ x z 2 ^ 2 + x z 3 ^ 2 = 0 := by
  rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, sq_norm_sectionValue]
  simp

/-- If a field tends to zero along a filter, then so does its section. -/
theorem tendsto_sectionValue_zero {l : Filter ℂ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Filter.Tendsto x l (nhds 0)) : Filter.Tendsto (sectionValue x) l (nhds 0) := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 4) ↦ 2 * ((v 2 : ℂ) + (v 3 : ℂ) * I) := by
    fun_prop
  have := (h.tendsto 0).comp hx
  simp only [PiLp.zero_apply, ofReal_zero, zero_mul, add_zero, mul_zero] at this
  exact this.congr fun z ↦ (sectionValue_apply x z).symm

/-- The end framing `α(z) · phase(z) → 1`, with `|phase| → 1` at infinity, gives the section
modulus `|α|` tending to one at infinity. -/
theorem tendsto_norm_sectionValue_of_tendsto_sectionValue_mul {phase : ℂ → ℂ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hphase : Filter.Tendsto (fun z ↦ ‖phase z‖) (Filter.cocompact ℂ) (nhds 1))
    (hfr : Filter.Tendsto (fun z ↦ sectionValue x z * phase z) (Filter.cocompact ℂ) (nhds 1)) :
    Filter.Tendsto (fun z ↦ ‖sectionValue x z‖) (Filter.cocompact ℂ) (nhds 1) := by
  have hdiv := hfr.norm.div hphase one_ne_zero
  rw [norm_one, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hphase.eventually_ne one_ne_zero] with z hz
  rw [Pi.div_apply, norm_mul, mul_div_cancel_right₀ _ hz]

/-- The end framing `α(z) · phase(z) → 1`, with `|phase| → 1` at infinity, gives the squared modulus
`|α|² = 4 (p² + q²)` tending to one at infinity. -/
theorem tendsto_normSq_of_tendsto_sectionValue_mul {phase : ℂ → ℂ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hphase : Filter.Tendsto (fun z ↦ ‖phase z‖) (Filter.cocompact ℂ) (nhds 1))
    (hfr : Filter.Tendsto (fun z ↦ sectionValue x z * phase z) (Filter.cocompact ℂ) (nhds 1)) :
    Filter.Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (Filter.cocompact ℂ) (nhds 1) := by
  simpa only [sq_norm_sectionValue, one_pow] using
    (tendsto_norm_sectionValue_of_tendsto_sectionValue_mul hphase hfr).pow 2

/-- The inverse degree-`m` phase `((z / |z|) ^ m)⁻¹` has unit modulus away from the origin, so in
particular eventually at infinity. -/
theorem eventually_norm_inv_phase_eq_one (m : ℕ) :
    ∀ᶠ z : ℂ in cocompact ℂ, ‖((z / (‖z‖ : ℂ)) ^ m)⁻¹‖ = 1 := by
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  simp [norm_inv, norm_pow, norm_ne_zero_iff.mpr hz]

/-- The modulus of the inverse degree-`m` winding phase tends to one at infinity. -/
theorem tendsto_norm_inv_phase (m : ℕ) :
    Tendsto (fun z : ℂ ↦ ‖((z / (‖z‖ : ℂ)) ^ m)⁻¹‖) (cocompact ℂ) (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_norm_inv_phase_eq_one m).mono fun _ h ↦ h.symm)

/-- A field whose section has the degree-`m` end framing `α(z) (z / |z|)^(-m) → 1` has section
modulus `|α|` tending to one at infinity. -/
theorem tendsto_norm_sectionValue_of_tendsto_sectionValue_mul_inv_pow {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hframe : Filter.Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (Filter.cocompact ℂ) (nhds 1)) :
    Filter.Tendsto (fun z ↦ ‖sectionValue x z‖) (Filter.cocompact ℂ) (nhds 1) :=
  tendsto_norm_sectionValue_of_tendsto_sectionValue_mul (tendsto_norm_inv_phase m) hframe

/-- A field whose section has the degree-`m` end framing `α(z) (z / |z|)^(-m) → 1` has squared
modulus `|α|² = 4 (p² + q²)` tending to one at infinity. -/
theorem tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hframe : Filter.Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (Filter.cocompact ℂ) (nhds 1)) :
    Filter.Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (Filter.cocompact ℂ) (nhds 1) :=
  tendsto_normSq_of_tendsto_sectionValue_mul (tendsto_norm_inv_phase m) hframe

/-- The section with its real coordinates composed with `ofRealCLM`, the form used to compute its
regularity and derivative. -/
private theorem sectionValue_eq_ofRealCLM (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    sectionValue x = fun w ↦ 2 * ((ofRealCLM ∘ fun w ↦ x w 2) w +
      (ofRealCLM ∘ fun w ↦ x w 3) w * I) := by
  funext w
  simp only [sectionValue_apply, Function.comp_apply, ofRealCLM_apply]

/-- The squared modulus `|α|² = 4 (p² + q²)` is as regular as the real coordinates of the
section. -/
theorem contDiff_normSq {x : ℂ → EuclideanSpace ℝ (Fin 4)} {n : WithTop ℕ∞}
    (hp : ContDiff ℝ n (fun w ↦ x w 2)) (hq : ContDiff ℝ n (fun w ↦ x w 3)) :
    ContDiff ℝ n (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) :=
  contDiff_const.mul ((hp.pow 2).add (hq.pow 2))

/-- The derivative of the squared modulus `|α|² = 4 (p² + q²)` in terms of those of the real
coordinates of the section: `d |α|² (v) = 8 (p ∂_v p + q ∂_v q)`. -/
theorem fderiv_normSq_apply {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (v : ℂ) :
    fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z v =
      8 * (x z 2 * fderiv ℝ (fun w ↦ x w 2) z v + x z 3 * fderiv ℝ (fun w ↦ x w 3) z v) := by
  have hd := ((hp.hasFDerivAt.pow 2).fun_add (hq.hasFDerivAt.pow 2)).const_mul (4 : ℝ)
  rw [hd.fderiv]
  simp only [smul_add, add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The section `α = 2 (p + i q)` is as regular as its real coordinates. -/
theorem contDiff_sectionValue {x : ℂ → EuclideanSpace ℝ (Fin 4)} {n : WithTop ℕ∞}
    (hp : ContDiff ℝ n (fun w ↦ x w 2)) (hq : ContDiff ℝ n (fun w ↦ x w 3)) :
    ContDiff ℝ n (sectionValue x) := by
  rw [sectionValue_eq_ofRealCLM]
  exact contDiff_const.mul ((ofRealCLM.contDiff.comp hp).add
    ((ofRealCLM.contDiff.comp hq).mul contDiff_const))

/-- The section of a continuous field is continuous. -/
theorem continuous_sectionValue {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) :
    Continuous (sectionValue x) :=
  (contDiff_sectionValue (n := 0) (contDiff_zero.2 ((EuclideanSpace.proj 2).continuous.comp hx))
    (contDiff_zero.2 ((EuclideanSpace.proj 3).continuous.comp hx))).continuous

/-- The section `α = 2 (p + i q)` is differentiable wherever its real coordinates are. -/
theorem differentiableAt_sectionValue {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) :
    DifferentiableAt ℝ (sectionValue x) z := by
  rw [sectionValue_eq_ofRealCLM]
  exact (differentiableAt_const _).mul ((ofRealCLM.differentiableAt.comp z hp).add
    ((ofRealCLM.differentiableAt.comp z hq).mul_const I))

/-- The section of a field differentiable at a point is differentiable there. -/
theorem differentiableAt_sectionValue_of_differentiableAt
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    DifferentiableAt ℝ (sectionValue x) z :=
  differentiableAt_sectionValue
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).differentiableAt.comp z hx :)
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).differentiableAt.comp z hx :)

/-- The section of a field `C^n` at a point is `C^n` there. -/
theorem contDiffAt_sectionValue_of_contDiffAt {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    {n : WithTop ℕ∞} (hx : ContDiffAt ℝ n x z) : ContDiffAt ℝ n (sectionValue x) z := by
  have hi (i : Fin 4) : ContDiffAt ℝ n (fun w ↦ ((x w i : ℝ) : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hx :)
  have h : sectionValue x = fun w ↦ 2 * (((x w 2 : ℝ) : ℂ) + ((x w 3 : ℝ) : ℂ) * I) :=
    funext (sectionValue_apply x)
  rw [h]
  exact contDiffAt_const.mul ((hi 2).add ((hi 3).mul contDiffAt_const))

/-- The section of a `C^n` field is `C^n`. -/
theorem contDiff_sectionValue_of_contDiff {x : ℂ → EuclideanSpace ℝ (Fin 4)} {n : WithTop ℕ∞}
    (hx : ContDiff ℝ n x) : ContDiff ℝ n (sectionValue x) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_sectionValue_of_contDiffAt hx.contDiffAt

/-- The derivative of the section `α = 2 (p + i q)` in terms of those of its real coordinates. -/
theorem fderiv_sectionValue_apply {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (v : ℂ) :
    fderiv ℝ (sectionValue x) z v =
      2 * ((fderiv ℝ (fun w ↦ x w 2) z v : ℂ) + (fderiv ℝ (fun w ↦ x w 3) z v : ℂ) * I) := by
  have hcp := ofRealCLM.hasFDerivAt.comp z hp.hasFDerivAt
  have hcq := ofRealCLM.hasFDerivAt.comp z hq.hasFDerivAt
  have h := (hcp.fun_add (hcq.mul_const I)).const_mul (2 : ℂ)
  rw [sectionValue_eq_ofRealCLM, h.fderiv]
  simp only [Fin.isValue, smul_add, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, smul_eq_mul]
  ring

/-- **The section of the velocity of a family of fields is the velocity of its sections.** If the
fields `F_q` are differentiable in the parameter at `p` at the point `z`, then the section of the
velocity `w ↦ ∂_v F_p (w)` at `z` is the derivative of `q ↦ α_q (z)` at `p` in the direction `v`. -/
theorem sectionValue_fderiv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℂ → EuclideanSpace ℝ (Fin 4)} {p : P} {z : ℂ}
    (hF : DifferentiableAt ℝ (fun q ↦ F q z) p) (v : P) :
    sectionValue (fun w ↦ fderiv ℝ (fun q ↦ F q w) p v) z =
      fderiv ℝ (fun q ↦ sectionValue (F q) z) p v := by
  -- The section, as a real-linear map of the field value.
  let S : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (2 : ℝ) • ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight I)
  have hS (y : EuclideanSpace ℝ (Fin 4)) : S y = 2 * ((y 2 : ℂ) + (y 3 : ℂ) * I) := by
    simp [S, Complex.real_smul]
    ring
  rw [show (fun q ↦ sectionValue (F q) z) = ⇑S ∘ fun q ↦ F q z from
      funext fun q ↦ by simp [hS, sectionValue_apply],
    (S.hasFDerivAt.comp p hF.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hS,
    sectionValue_apply]

/-- Where the section is nonzero, its modulus `|α| = √|α|²` is differentiable, with derivative
`d |α|² / (2 |α|)`. -/
theorem hasFDerivAt_norm_sectionValue {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hα : sectionValue x z ≠ 0) :
    HasFDerivAt (fun w ↦ ‖sectionValue x w‖)
      ((1 / (2 * ‖sectionValue x z‖)) • fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z) z := by
  have hs : DifferentiableAt ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z := by fun_prop
  have hsqrt (w : ℂ) : Real.sqrt (4 * (x w 2 ^ 2 + x w 3 ^ 2)) = ‖sectionValue x w‖ := by
    rw [← sq_norm_sectionValue, Real.sqrt_sq (norm_nonneg _)]
  have h := hs.hasFDerivAt.sqrt
    (by rw [← sq_norm_sectionValue]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))
  simpa only [hsqrt] using h

/-- Where `|α|² ≥ 1 / 4`, the derivative of the modulus `|α|` of the section is at most that of
`|α|²`. -/
theorem norm_fderiv_norm_sectionValue_le {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hquarter : 1 / 4 ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) :
    ‖fderiv ℝ (fun w ↦ ‖sectionValue x w‖) z‖ ≤
      ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ := by
  have hN : 1 / 2 ≤ ‖sectionValue x z‖ := by
    nlinarith [sq_norm_sectionValue x z, norm_nonneg (sectionValue x z)]
  rw [(hasFDerivAt_norm_sectionValue hp hq (norm_pos_iff.mp (by linarith))).fderiv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [div_le_one (by positivity)]
  linarith

/-- The derivative of a field is controlled by those of its connection coefficients and of its
section: `‖D x‖ ≤ ‖D b₁‖ + ‖D b₂‖ + ‖D α‖ / 2`. -/
theorem norm_fderiv_le_add_norm_fderiv_sectionValue (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ‖fderiv ℝ x z‖ ≤ ‖fderiv ℝ (fun w ↦ x w 0) z‖ + ‖fderiv ℝ (fun w ↦ x w 1) z‖ +
      ‖fderiv ℝ (sectionValue x) z‖ / 2 := by
  by_cases hx : DifferentiableAt ℝ x z
  swap
  · rw [fderiv_zero_of_not_differentiableAt hx, norm_zero]
    positivity
  have hi := differentiableAt_euclidean.mp hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h0 := (fderiv ℝ (fun w ↦ x w 0) z).le_opNorm v
  have h1 := (fderiv ℝ (fun w ↦ x w 1) z).le_opNorm v
  have hσ := (fderiv ℝ (sectionValue x) z).le_opNorm v
  rw [fderiv_sectionValue_apply (hi 2) (hi 3)] at hσ
  simp only [hx.fderiv_piLp_apply, Real.norm_eq_abs] at h0 h1 hσ
  have hσsq : ‖(2 : ℂ) * ((fderiv ℝ x z v 2 : ℂ) + (fderiv ℝ x z v 3 : ℂ) * I)‖ ^ 2 =
      4 * (fderiv ℝ x z v 2 ^ 2 + fderiv ℝ x z v 3 ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  set A := ‖fderiv ℝ (fun w ↦ x w 0) z‖ * ‖v‖
  set B := ‖fderiv ℝ (fun w ↦ x w 1) z‖ * ‖v‖
  set S := ‖fderiv ℝ (sectionValue x) z‖ * ‖v‖
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hS : 0 ≤ S := by positivity
  have hS' : 4 * (fderiv ℝ x z v 2 ^ 2 + fderiv ℝ x z v 3 ^ 2) ≤ S ^ 2 := by
    rw [← hσsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hσ 2
  have hsq : ‖fderiv ℝ x z v‖ ^ 2 ≤ (A + B + S / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    nlinarith [sq_abs (fderiv ℝ x z v 0), sq_abs (fderiv ℝ x z v 1),
      abs_nonneg (fderiv ℝ x z v 0), abs_nonneg (fderiv ℝ x z v 1), mul_nonneg hA hB,
      mul_nonneg hA hS, mul_nonneg hB hS]
  calc ‖fderiv ℝ x z v‖ ≤ A + B + S / 2 :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    _ = _ := by ring

/-- The covariant derivative `d_a α`, with the charge-one connection `a = i(b₁ ds + b₂ dt)`.
The argument `v` is an actual real tangent vector to the plane. -/
def covariantDerivative (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z v : ℂ) : ℂ :=
  fderiv ℝ (sectionValue x) z v +
    I * ((x z 0 * v.re + x z 1 * v.im : ℝ) : ℂ) * sectionValue x z

/-- Coordinate evaluation of the covariant derivative of the actual section. -/
theorem covariantDerivative_apply (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z v : ℂ) :
    covariantDerivative x z v = fderiv ℝ (sectionValue x) z v +
      I * ((x z 0 * v.re + x z 1 * v.im : ℝ) : ℂ) * sectionValue x z := (rfl)

/-- The covariant derivative is real-linear in the tangent vector, so it is determined by its
values on the coordinate frame `(1, i)`. -/
theorem covariantDerivative_eq_re_mul_add_im_mul (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z v : ℂ) :
    covariantDerivative x z v =
      v.re * covariantDerivative x z 1 + v.im * covariantDerivative x z I := by
  have h := LinearMap.apply_eq_re_smul_one_add_im_smul_I
    (fderiv ℝ (sectionValue x) z : ℂ →ₗ[ℝ] ℂ) v
  simp only [ContinuousLinearMap.coe_coe, Complex.real_smul] at h
  simp only [covariantDerivative_apply, h, one_re, one_im, I_re, I_im]
  push_cast
  ring

/-- The covariant derivative `∇₁ α` in the real field coordinates: for a field differentiable at
`z`, `∇₁ α = 2 ((∂₁ p - b₁ q) + i (∂₁ q + b₁ p))`. -/
theorem covariantDerivative_one_eq {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) :
    covariantDerivative x z 1 =
      2 * (((fderiv ℝ (fun w ↦ x w 2) z 1 - x z 0 * x z 3 : ℝ) : ℂ) +
        ((fderiv ℝ (fun w ↦ x w 3) z 1 + x z 0 * x z 2 : ℝ) : ℂ) * I) := by
  have hc (i : Fin 4) : HasFDerivAt (fun w ↦ (x w i : ℂ))
      (ofRealCLM.comp (fderiv ℝ (fun w ↦ x w i) z)) z :=
    ofRealCLM.hasFDerivAt.comp z
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hx :).hasFDerivAt
  have hs : HasFDerivAt (fun w ↦ 2 * ((x w 2 : ℂ) + (x w 3 : ℂ) * I)) _ z :=
    ((hc 2).add ((hc 3).mul_const I)).const_mul 2
  have he : sectionValue x = fun w ↦ 2 * ((x w 2 : ℂ) + (x w 3 : ℂ) * I) := rfl
  rw [covariantDerivative_apply, he, hs.fderiv]
  simp
  linear_combination (2 * (x z 0 : ℂ) * (x z 3 : ℂ)) * I_sq

/-- The real part of the covariant derivative in the real field coordinates:
`Re ∇_v α = 2 (∂_v p - b(v) q)`. -/
theorem covariantDerivative_re {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (v : ℂ) :
    (covariantDerivative x z v).re =
      2 * (fderiv ℝ (fun w ↦ x w 2) z v - (x z 0 * v.re + x z 1 * v.im) * x z 3) := by
  simp [covariantDerivative_apply, fderiv_sectionValue_apply hp hq, sectionValue_apply]
  ring

/-- The imaginary part of the covariant derivative in the real field coordinates:
`Im ∇_v α = 2 (∂_v q + b(v) p)`. -/
theorem covariantDerivative_im {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (v : ℂ) :
    (covariantDerivative x z v).im =
      2 * (fderiv ℝ (fun w ↦ x w 3) z v + (x z 0 * v.re + x z 1 * v.im) * x z 2) := by
  simp [covariantDerivative_apply, fderiv_sectionValue_apply hp hq, sectionValue_apply]
  ring

/-- The covariant derivative of the section of a `C¹` field in a fixed direction is
continuous. -/
theorem continuous_covariantDerivative {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ 1 x)
    (v : ℂ) : Continuous fun z ↦ covariantDerivative x z v := by
  have hxi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have := hx.continuous
  simp only [covariantDerivative_apply, sectionValue_apply,
    fderiv_sectionValue_apply ((hxi 2).differentiable one_ne_zero _)
      ((hxi 3).differentiable one_ne_zero _)]
  fun_prop

/-- The covariant derivative of the section along `1` is continuous when `b₁` is continuous and
the section is `C¹`; it does not involve `b₂`. -/
theorem continuous_covariantDerivative_one {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hb : Continuous (fun w ↦ x w 0))
    (hp : ContDiff ℝ 1 (fun w ↦ x w 2)) (hq : ContDiff ℝ 1 (fun w ↦ x w 3)) :
    Continuous fun z ↦ covariantDerivative x z 1 := by
  have hα : ContDiff ℝ 1 (sectionValue x) := contDiff_sectionValue hp hq
  have h : Continuous fun z ↦ fderiv ℝ (sectionValue x) z 1 :=
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [covariantDerivative_apply, one_re, one_im, mul_one, mul_zero, add_zero]
  exact h.add ((continuous_const.mul (continuous_ofReal.comp hb)).mul hα.continuous)

/-- The real curvature coefficient: `F_a = i curvature ds ∧ dt`. -/
def curvature (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w ↦ x w 1) z 1 - fderiv ℝ (fun w ↦ x w 0) z I

/-- The curvature coefficient in the oriented coordinate frame `(1, i)`. -/
theorem curvature_apply (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    curvature x z = fderiv ℝ (fun w ↦ x w 1) z 1 -
      fderiv ℝ (fun w ↦ x w 0) z I := (rfl)

/-- The energy density `|F_a|² + |d_a α|² + (1 - |α|²)²` in the Euclidean plane, with weight one on
each term. For the normalization `*iF_a = (1 - |α|²) / 8` of this file, the density whose integral
has the topological lower bound of Jaffe and Taubes is `4 |F_a|² + |d_a α|² + (1 - |α|²)² / 16`; it
is not a multiple of the present one. No finite-energy condition is built into a field's type. -/
def energyDensity (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℝ :=
  curvature x z ^ 2 + ‖covariantDerivative x z 1‖ ^ 2 +
    ‖covariantDerivative x z I‖ ^ 2 + (1 - ‖sectionValue x z‖ ^ 2) ^ 2

/-- The energy density as a sum of curvature, kinetic and potential terms. -/
theorem energyDensity_apply (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    energyDensity x z = curvature x z ^ 2 + ‖covariantDerivative x z 1‖ ^ 2 +
      ‖covariantDerivative x z I‖ ^ 2 + (1 - ‖sectionValue x z‖ ^ 2) ^ 2 := (rfl)

/-- The first-order linearization of `equation` at the field `x`, applied to a variation `y`.
The coordinates of `y` represent `δa = i (y₀ ds + y₁ dt)` and `δα = 2 (y₂ + i y₃)`. -/
def linearizedEquation (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[fderiv ℝ (fun w ↦ y w 0) z I - fderiv ℝ (fun w ↦ y w 1) z 1 +
      x z 2 * y z 2 + x z 3 * y z 3,
    fderiv ℝ (fun w ↦ y w 2) z 1 - fderiv ℝ (fun w ↦ y w 3) z I -
      x z 0 * y z 3 - y z 0 * x z 3 - x z 1 * y z 2 - y z 1 * x z 2,
    fderiv ℝ (fun w ↦ y w 3) z 1 + fderiv ℝ (fun w ↦ y w 2) z I +
      x z 0 * y z 2 + y z 0 * x z 2 - x z 1 * y z 3 - y z 1 * x z 3]

/-- The quadratic remainder of the vortex equation, independent of the base field. -/
def quadraticTerm (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(y z 2 ^ 2 + y z 3 ^ 2) / 2,
    -y z 0 * y z 3 - y z 1 * y z 2,
    y z 0 * y z 2 - y z 1 * y z 3]

/-- The infinitesimal charge-one gauge action of `i f`: `δa = -i df`, `δα = i f α`. -/
def gaugeDirection (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-fderiv ℝ f z 1, -fderiv ℝ f z I, -f z * x z 3, f z * x z 2]

/-- The gauge transformation with phase `exp (i f)`, in real field coordinates.
Its connection part is `a - i df` and its section part is `exp (i f) α`. -/
def phaseGauge (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[x z 0 - fderiv ℝ f z 1, x z 1 - fderiv ℝ f z I,
    Real.cos (f z) * x z 2 - Real.sin (f z) * x z 3,
    Real.sin (f z) * x z 2 + Real.cos (f z) * x z 3]

/-- The normalized vacuum field, with zero connection and section `α = 1`. -/
def vacuumField (_ : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 1 / 2, 0]

/-- The curvature defect of the vortex equation. -/
@[simp]
theorem equation_apply_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    equation x z 0 = fderiv ℝ (fun w ↦ x w 0) z I - fderiv ℝ (fun w ↦ x w 1) z 1 +
      (4 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 8 := by
  rfl

/-- The real complex-equation defect. -/
@[simp]
theorem equation_apply_one (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    equation x z 1 = fderiv ℝ (fun w ↦ x w 2) z 1 - fderiv ℝ (fun w ↦ x w 3) z I -
      x z 0 * x z 3 - x z 1 * x z 2 := by
  rfl

/-- The imaginary complex-equation defect. -/
@[simp]
theorem equation_apply_two (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    equation x z 2 = fderiv ℝ (fun w ↦ x w 3) z 1 + fderiv ℝ (fun w ↦ x w 2) z I +
      x z 0 * x z 2 - x z 1 * x z 3 := by
  rfl

/-- In the real field coordinates, `2 ∂bar_a α = ∇₁ α + i ∇₂ α` is twice the complex-equation
defect: `∇₁ α + i ∇₂ α = 2 (E₁ + i E₂)`, where `E₁` and `E₂` are the second and third components
of `TauCeti.Vortex.equation`. -/
theorem covariantDerivative_one_add_I_mul_covariantDerivative_I {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {z : ℂ} (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) :
    covariantDerivative x z 1 + I * covariantDerivative x z I =
      2 * ((equation x z 1 : ℂ) + (equation x z 2 : ℂ) * I) := by
  apply Complex.ext <;>
    simp [covariantDerivative_re hp hq, covariantDerivative_im hp hq] <;> ring

/-- The vortex defects at a point depend only on the germ of the field there. -/
theorem equation_congr_nhds {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (h : x =ᶠ[𝓝 z] y) :
    equation x z = equation y z := by
  have hi (i : Fin 4) : (fun w ↦ x w i) =ᶠ[𝓝 z] fun w ↦ y w i := h.mono fun w hw ↦ by simp only [hw]
  simp only [equation, h.eq_of_nhds, (hi _).fderiv_eq]

/-- The vortex defects of a `Cⁿ⁺¹` field form a `Cⁿ` field. -/
theorem contDiff_equation {x : ℂ → EuclideanSpace ℝ (Fin 4)} {n m : WithTop ℕ∞}
    (hx : ContDiff ℝ n x) (hmn : m + 1 ≤ n) : ContDiff ℝ m (equation x) := by
  have hc (i : Fin 4) : ContDiff ℝ n (fun w ↦ x w i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp hx
  have hv (i : Fin 4) : ContDiff ℝ m (fun w ↦ x w i) :=
    (hc i).of_le (le_self_add.trans hmn)
  have hd (i : Fin 4) (v : ℂ) : ContDiff ℝ m (fun w ↦ fderiv ℝ (fun w ↦ x w i) w v) :=
    ((hc i).fderiv_right hmn).clm_apply contDiff_const
  refine contDiff_piLp 2 |>.2 fun j ↦ ?_
  fin_cases j
  · simp only [Fin.zero_eta, equation_apply_zero]
    exact ((hd 0 I).sub (hd 1 1)).add
      (((contDiff_const.mul (((hv 2).pow 2).add ((hv 3).pow 2))).sub contDiff_const).div_const _)
  · simp only [Fin.mk_one, equation_apply_one]
    exact (((hd 2 1).sub (hd 3 I)).sub ((hv 0).mul (hv 3))).sub ((hv 1).mul (hv 2))
  · simp only [Fin.reduceFinMk, equation_apply_two]
    exact (((hd 3 1).add (hd 2 I)).add ((hv 0).mul (hv 2))).sub ((hv 1).mul (hv 3))

/-- At a solution of the vortex equation the curvature coefficient `∂₁ b₂ - ∂₂ b₁` of
`F_a = i (∂₁ b₂ - ∂₂ b₁) ds ∧ dt` is `-(1 - |α|²) / 8`. -/
theorem curvature_eq_of_equation_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hsol : equation x z = 0) :
    fderiv ℝ (fun w ↦ x w 1) z 1 - fderiv ℝ (fun w ↦ x w 0) z I =
      -((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) := by
  have h := congrArg (· 0) hsol
  simp only [equation_apply_zero, PiLp.zero_apply] at h
  linarith

/-- Where the holomorphicity rows `∂bar_a α = 0` hold, the covariant derivative is complex linear
in the tangent vector: `d_a α (v) = v · d_a α (1)`. -/
theorem covariantDerivative_eq_mul_of_equation_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (h₁ : equation x z 1 = 0) (h₂ : equation x z 2 = 0) (v : ℂ) :
    covariantDerivative x z v = v * covariantDerivative x z 1 := by
  rw [equation_apply_one] at h₁
  rw [equation_apply_two] at h₂
  have hI : covariantDerivative x z I = I * covariantDerivative x z 1 := by
    apply Complex.ext <;>
      simp [covariantDerivative_apply, fderiv_sectionValue_apply hp hq, sectionValue_apply] <;>
      linarith
  rw [covariantDerivative_eq_re_mul_add_im_mul, hI]
  calc (v.re : ℂ) * covariantDerivative x z 1 + v.im * (I * covariantDerivative x z 1) =
      (v.re + v.im * I) * covariantDerivative x z 1 := by ring
    _ = v * covariantDerivative x z 1 := by rw [re_add_im]

/-- Where the holomorphicity rows `∂bar_a α = 0` hold, `|d_a α (v)| = |v| |d_a α (1)|`. -/
theorem norm_covariantDerivative_eq_mul_of_equation_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {z : ℂ} (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (h₁ : equation x z 1 = 0)
    (h₂ : equation x z 2 = 0) (v : ℂ) :
    ‖covariantDerivative x z v‖ = ‖v‖ * ‖covariantDerivative x z 1‖ := by
  rw [covariantDerivative_eq_mul_of_equation_eq_zero hp hq h₁ h₂ v, norm_mul]

/-- At a solution of the vortex equation the energy density is determined by the modulus defect
and one covariant derivative: `|F_a|² + |d_a α|² + (1 - |α|²)² = (65 / 64) (1 - |α|²)² +
2 |d_a α (1)|²`, since `curvature = -(1 - |α|²) / 8` and `|d_a α (i)| = |d_a α (1)|`. -/
theorem energyDensity_eq_of_equation_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hsol : equation x z = 0) :
    energyDensity x z = 65 / 64 * (1 - ‖sectionValue x z‖ ^ 2) ^ 2 +
      2 * ‖covariantDerivative x z 1‖ ^ 2 := by
  rw [energyDensity_apply, curvature_apply, curvature_eq_of_equation_eq_zero hsol,
    ← sq_norm_sectionValue, covariantDerivative_eq_mul_of_equation_eq_zero hp hq
      (by simp [hsol]) (by simp [hsol]) I, norm_mul, norm_I, one_mul]
  ring

/-- At a solution of the vortex equation, bounds `0 ≤ 1 - |α|² ≤ A` on the modulus defect and
`|d_a α (1)| ≤ B` on one covariant derivative bound the energy density by
`(65 / 64) A² + 2 B²` (`energyDensity_eq_of_equation_eq_zero`). -/
theorem energyDensity_le_of_equation_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    {A B : ℝ} (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (hsol : equation x z = 0)
    (hdef₀ : 0 ≤ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (hdef : 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ A)
    (hcov : ‖covariantDerivative x z 1‖ ≤ B) :
    energyDensity x z ≤ 65 / 64 * A ^ 2 + 2 * B ^ 2 := by
  rw [energyDensity_eq_of_equation_eq_zero hp hq hsol, sq_norm_sectionValue]
  have := pow_le_pow_left₀ hdef₀ hdef 2
  have := pow_le_pow_left₀ (norm_nonneg _) hcov 2
  linarith

/-- On a vortex whose `b₁` is continuous and whose section is `C¹`, the energy density is
continuous: the equation gives `|d_a α (i)| = |d_a α (1)|` and `curvature = -(1 - |α|²) / 8`,
neither of which involves `b₂`. -/
theorem continuous_energyDensity_of_equation_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hb : Continuous (fun w ↦ x w 0))
    (hp : ContDiff ℝ 1 (fun w ↦ x w 2)) (hq : ContDiff ℝ 1 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) :
    Continuous (energyDensity x) := by
  have heq : energyDensity x = fun z ↦ 65 / 64 * (1 - ‖sectionValue x z‖ ^ 2) ^ 2 +
      2 * ‖covariantDerivative x z 1‖ ^ 2 :=
    funext fun z ↦ energyDensity_eq_of_equation_eq_zero (hp.differentiable one_ne_zero z)
      (hq.differentiable one_ne_zero z) (hsol z)
  rw [heq]
  have := (contDiff_sectionValue hp hq).continuous
  have := continuous_covariantDerivative_one hb hp hq
  fun_prop

/-- The squared modulus of `d_a α (1) = 2 ((∂_s p - b₁ q) + i (∂_s q + b₁ p))`. -/
theorem sq_norm_covariantDerivative_one {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) :
    ‖covariantDerivative x z 1‖ ^ 2 =
      4 * ((fderiv ℝ (fun w ↦ x w 2) z 1 - x z 0 * x z 3) ^ 2 +
        (fderiv ℝ (fun w ↦ x w 3) z 1 + x z 0 * x z 2) ^ 2) := by
  rw [covariantDerivative_apply, fderiv_sectionValue_apply hp hq, sectionValue_apply,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [one_re, one_im, mul_one, mul_zero, add_zero, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

/-- Where the holomorphicity rows `∂bar_a α = 0` hold, the gradient of `|α|²` and the covariant
derivative of `α` satisfy `(∂_s |α|²)² + (∂_t |α|²)² = 4 |α|² |d_a α (1)|²`. -/
theorem fderiv_normSq_apply_one_sq_add_apply_I_sq {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (h₁ : equation x z 1 = 0) (h₂ : equation x z 2 = 0) :
    fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z 1 ^ 2 +
        fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z I ^ 2 =
      4 * (4 * (x z 2 ^ 2 + x z 3 ^ 2)) * ‖covariantDerivative x z 1‖ ^ 2 := by
  rw [equation_apply_one] at h₁
  rw [equation_apply_two] at h₂
  rw [fderiv_normSq_apply hp hq, fderiv_normSq_apply hp hq, sq_norm_covariantDerivative_one hp hq]
  -- With `A + i B = d_a α (1) / 2`, the rows give `p ∂_t p + q ∂_t q = q A - p B`, while
  -- `p ∂_s p + q ∂_s q = p A + q B`.
  linear_combination (64 * (x z 2 * fderiv ℝ (fun w ↦ x w 2) z I +
      x z 3 * fderiv ℝ (fun w ↦ x w 3) z I) +
    64 * (x z 3 * (fderiv ℝ (fun w ↦ x w 2) z 1 - x z 0 * x z 3) -
      x z 2 * (fderiv ℝ (fun w ↦ x w 3) z 1 + x z 0 * x z 2))) *
    (x z 2 * h₂ - x z 3 * h₁)

/-- Where the holomorphicity rows `∂bar_a α = 0` hold, the covariant derivative is controlled by
the gradient of `|α|²`: `4 |α|² |d_a α (1)|² ≤ 2 |∇ |α|²|²`. -/
theorem mul_sq_norm_covariantDerivative_one_le {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (h₁ : equation x z 1 = 0) (h₂ : equation x z 2 = 0) :
    4 * (4 * (x z 2 ^ 2 + x z 3 ^ 2)) * ‖covariantDerivative x z 1‖ ^ 2 ≤
      2 * ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ ^ 2 := by
  set f := fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z
  rw [← fderiv_normSq_apply_one_sq_add_apply_I_sq hp hq h₁ h₂]
  -- Both coordinate derivatives are bounded by the operator norm.
  have hf₁ : f 1 ^ 2 ≤ ‖f‖ ^ 2 := by
    have h := f.le_opNorm 1
    rw [norm_one, mul_one, Real.norm_eq_abs] at h
    exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  have hfI : f I ^ 2 ≤ ‖f‖ ^ 2 := by
    have h := f.le_opNorm I
    rw [norm_I, mul_one, Real.norm_eq_abs] at h
    exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  linarith

/-- Where the holomorphicity rows `∂bar_a α = 0` hold and `|α|² ≥ 1 / 2`, the covariant derivative
is bounded by the gradient of `|α|²`: `|d_a α (1)| ≤ |∇ |α|²|`. -/
theorem norm_covariantDerivative_one_le_norm_fderiv_normSq {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {z : ℂ} (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (h₁ : equation x z 1 = 0)
    (h₂ : equation x z 2 = 0) (hhalf : 1 / 2 ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) :
    ‖covariantDerivative x z 1‖ ≤ ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ := by
  have h := mul_sq_norm_covariantDerivative_one_le hp hq h₁ h₂
  -- So `2 |d_a α (1)|² ≤ 4 |α|² |d_a α (1)|² ≤ 2 |∇ |α|²|²`.
  have hsq : ‖covariantDerivative x z 1‖ ^ 2 ≤
      ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖covariantDerivative x z 1‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- The curvature component of the linearized equation. -/
@[simp]
theorem linearizedEquation_apply_zero (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    linearizedEquation x y z 0 =
      fderiv ℝ (fun w ↦ y w 0) z I - fderiv ℝ (fun w ↦ y w 1) z 1 +
        x z 2 * y z 2 + x z 3 * y z 3 := by
  rfl

/-- The real complex component of the linearized equation. -/
@[simp]
theorem linearizedEquation_apply_one (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    linearizedEquation x y z 1 =
      fderiv ℝ (fun w ↦ y w 2) z 1 - fderiv ℝ (fun w ↦ y w 3) z I -
        x z 0 * y z 3 - y z 0 * x z 3 - x z 1 * y z 2 - y z 1 * x z 2 := by
  rfl

/-- The imaginary complex component of the linearized equation. -/
@[simp]
theorem linearizedEquation_apply_two (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    linearizedEquation x y z 2 =
      fderiv ℝ (fun w ↦ y w 3) z 1 + fderiv ℝ (fun w ↦ y w 2) z I +
        x z 0 * y z 2 + y z 0 * x z 2 - x z 1 * y z 3 - y z 1 * x z 3 := by
  rfl

/-- The curvature component of the quadratic remainder. -/
@[simp]
theorem quadraticTerm_apply_zero (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    quadraticTerm y z 0 = (y z 2 ^ 2 + y z 3 ^ 2) / 2 := by
  rfl

/-- The real complex component of the quadratic remainder. -/
@[simp]
theorem quadraticTerm_apply_one (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    quadraticTerm y z 1 = -y z 0 * y z 3 - y z 1 * y z 2 := by
  rfl

/-- The imaginary complex component of the quadratic remainder. -/
@[simp]
theorem quadraticTerm_apply_two (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    quadraticTerm y z 2 = y z 0 * y z 2 - y z 1 * y z 3 := by
  rfl

/-- A continuous bilinear map of two field values whose diagonal is the quadratic remainder:
`quadraticTerm y z = quadraticTermBilinear (y z) (y z)` (`quadraticTerm_eq_quadraticTermBilinear`).
-/
def quadraticTermBilinear :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap :
        (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3))).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun u v : EuclideanSpace ℝ (Fin 4) ↦
        !₂[(u 2 * v 2 + u 3 * v 3) / 2, -u 0 * v 3 - u 1 * v 2, u 0 * v 2 - u 1 * v 3])
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- The defining formula of `quadraticTermBilinear`. -/
@[simp]
theorem quadraticTermBilinear_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    quadraticTermBilinear u v =
      !₂[(u 2 * v 2 + u 3 * v 3) / 2, -u 0 * v 3 - u 1 * v 2, u 0 * v 2 - u 1 * v 3] :=
  (rfl)

/-- The quadratic remainder is the diagonal of the bilinear map `quadraticTermBilinear`. -/
theorem quadraticTerm_eq_quadraticTermBilinear (y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    quadraticTerm y = fun z ↦ quadraticTermBilinear (y z) (y z) := by
  ext z i
  fin_cases i <;> simp
  ring

/-- The quadratic term is homogeneous of degree two under multiplication by a real function. -/
theorem quadraticTerm_fun_smul (y : ℂ → EuclideanSpace ℝ (Fin 4)) (w : ℂ → ℝ) (z : ℂ) :
    quadraticTerm (fun t ↦ w t • y t) z = w z ^ 2 • quadraticTerm y z := by
  ext i
  fin_cases i <;>
    simp [quadraticTerm_apply_zero, quadraticTerm_apply_one, quadraticTerm_apply_two] <;> ring

/-- The first connection component of the infinitesimal gauge action. -/
@[simp]
theorem gaugeDirection_apply_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    gaugeDirection x f z 0 = -fderiv ℝ f z 1 := by
  rfl

/-- The second connection component of the infinitesimal gauge action. -/
@[simp]
theorem gaugeDirection_apply_one (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    gaugeDirection x f z 1 = -fderiv ℝ f z I := by
  rfl

/-- The real section component of the infinitesimal gauge action. -/
@[simp]
theorem gaugeDirection_apply_two (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    gaugeDirection x f z 2 = -f z * x z 3 := by
  rfl

/-- The imaginary section component of the infinitesimal gauge action. -/
@[simp]
theorem gaugeDirection_apply_three (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    gaugeDirection x f z 3 = f z * x z 2 := by
  rfl

/-- The first connection component of a phase gauge transformation. -/
@[simp]
theorem phaseGauge_apply_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    phaseGauge x f z 0 = x z 0 - fderiv ℝ f z 1 := by
  rfl

/-- The second connection component of a phase gauge transformation. -/
@[simp]
theorem phaseGauge_apply_one (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    phaseGauge x f z 1 = x z 1 - fderiv ℝ f z I := by
  rfl

/-- The real section component of a phase gauge transformation. -/
@[simp]
theorem phaseGauge_apply_two (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    phaseGauge x f z 2 = Real.cos (f z) * x z 2 - Real.sin (f z) * x z 3 := by
  rfl

/-- The imaginary section component of a phase gauge transformation. -/
@[simp]
theorem phaseGauge_apply_three (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ) :
    phaseGauge x f z 3 = Real.sin (f z) * x z 2 + Real.cos (f z) * x z 3 := by
  rfl

/-- The linearized equation preserves addition of variations differentiable at the point. -/
theorem linearizedEquation_add (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {y v : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hy : ∀ i, DifferentiableAt ℝ (fun w ↦ y w i) z)
    (hv : ∀ i, DifferentiableAt ℝ (fun w ↦ v w i) z) :
    linearizedEquation x (y + v) z = linearizedEquation x y z + linearizedEquation x v z := by
  ext i
  fin_cases i <;>
    simp [fderiv_fun_add, hy, hv] <;> ring

/-- The linearized equation commutes with real scalar multiplication of variations. -/
theorem linearizedEquation_smul (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) (z : ℂ) :
    linearizedEquation x (t • y) z = t • linearizedEquation x y z := by
  have hd (i : Fin 4) : fderiv ℝ (fun w ↦ t * y w i) z =
      t • fderiv ℝ (fun w ↦ y w i) z :=
    congrFun (fderiv_const_smul_field t) z
  ext i
  fin_cases i <;> simp [hd] <;> ring

/-- The zero variation has zero linearized equation. -/
@[simp]
theorem linearizedEquation_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    linearizedEquation x 0 = 0 := by
  ext z i
  fin_cases i <;> simp

/-- The infinitesimal gauge action preserves addition of phases differentiable at the point. -/
theorem gaugeDirection_add (x : ℂ → EuclideanSpace ℝ (Fin 4)) {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gaugeDirection x (f + g) z = gaugeDirection x f z + gaugeDirection x g z := by
  ext i
  fin_cases i <;> simp [fderiv_add hf hg] <;> ring

/-- The infinitesimal gauge action commutes with real scalar multiplication of phases. -/
theorem gaugeDirection_smul (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (t : ℝ) (z : ℂ) :
    gaugeDirection x (t • f) z = t • gaugeDirection x f z := by
  ext i
  fin_cases i <;> simp [fderiv_const_smul_field] <;> ring

/-- The infinitesimal gauge action preserves subtraction of phases differentiable at the point. -/
theorem gaugeDirection_sub (x : ℂ → EuclideanSpace ℝ (Fin 4)) {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gaugeDirection x (f - g) z = gaugeDirection x f z - gaugeDirection x g z := by
  ext i
  fin_cases i <;> simp [fderiv_sub hf hg] <;> ring

/-- The infinitesimal gauge actions of phases depending on a parameter, `C^(n+1)` jointly in the
parameter and the point, at fields `Cⁿ` jointly in the parameter and the point, are `Cⁿ` jointly
in the parameter and the point. -/
theorem contDiff_parametric_gaugeDirection {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {x : P → ℂ → EuclideanSpace ℝ (Fin 4)} {f : P → ℂ → ℝ}
    (hx : ContDiff ℝ n fun p : P × ℂ ↦ x p.1 p.2)
    (hf : ContDiff ℝ (n + 1) fun p : P × ℂ ↦ f p.1 p.2) :
    ContDiff ℝ n fun p : P × ℂ ↦ gaugeDirection (x p.1) (f p.1) p.2 := by
  have hdf (v : ℂ) : ContDiff ℝ n fun p : P × ℂ ↦ fderiv ℝ (f p.1) p.2 v :=
    ((ContDiff.fderiv (f := fun (p : P × ℂ) (z : ℂ) ↦ f p.1 z)
      (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl)).clm_apply
      contDiff_const
  have hf' : ContDiff ℝ n fun p : P × ℂ ↦ f p.1 p.2 := hf.of_le le_self_add
  have hx' (i : Fin 4) : ContDiff ℝ n fun p : P × ℂ ↦ x p.1 p.2 i := contDiff_euclidean.1 hx i
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simpa using (hdf 1).neg
  · simpa using (hdf I).neg
  · simpa using (hf'.mul (hx' 3)).neg
  · simpa using hf'.mul (hx' 2)

/-- The infinitesimal gauge action of a `C^(n+1)` phase at a `Cⁿ` field is `Cⁿ`. -/
theorem contDiff_gaugeDirection {x : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (gaugeDirection x f) :=
  (contDiff_parametric_gaugeDirection (P := Unit) (x := fun _ ↦ x) (f := fun _ ↦ f)
    (hx.comp contDiff_snd) (hf.comp contDiff_snd)).comp
    ((contDiff_const (c := ())).prodMk contDiff_id)

/-- The zero phase has zero infinitesimal gauge action. -/
@[simp]
theorem gaugeDirection_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) : gaugeDirection x 0 = 0 := by
  ext z i
  fin_cases i <;> simp [fderiv_zero]

/-- The coordinates of the vacuum field. -/
@[simp]
theorem vacuumField_apply (z : ℂ) : vacuumField z = !₂[0, 0, 1 / 2, 0] := by
  rfl

/-- The section of the vacuum field is the constant `1`. -/
@[simp]
theorem sectionValue_vacuumField (z : ℂ) : sectionValue vacuumField z = 1 := by
  simp [sectionValue_apply]

/-- The vacuum field is constant. -/
theorem vacuumField_eq_const : vacuumField = fun _ ↦ vacuumField 0 :=
  funext fun z ↦ by rw [vacuumField_apply, vacuumField_apply]

/-- The vacuum field is smooth. -/
theorem contDiff_vacuumField {n : WithTop ℕ∞} : ContDiff ℝ n vacuumField := by
  rw [vacuumField_eq_const]
  exact contDiff_const

/-- The coordinates of the vacuum, a constant field, have bounded derivatives of every order. -/
theorem exists_norm_iteratedFDeriv_vacuumField_apply_le (i : Fin 4) (n : ℕ) :
    ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ vacuumField z i) z‖ ≤ C := by
  rw [vacuumField_eq_const]
  exact ⟨_, norm_iteratedFDeriv_const_le n (vacuumField 0 i)⟩

/-- The section `α = 2 (p + i q)` of the vacuum has modulus one at infinity: `4 (p² + q²) = 1` at
`(p, q) = (1/2, 0)`. -/
theorem tendsto_normSq_vacuumField :
    Tendsto (fun z ↦ 4 * (vacuumField z 2 ^ 2 + vacuumField z 3 ^ 2)) (cocompact ℂ) (𝓝 1) := by
  have h (z : ℂ) : 4 * (vacuumField z 2 ^ 2 + vacuumField z 3 ^ 2) = 1 := by
    simp [vacuumField_apply]
    norm_num
  simp_rw [h]
  exact tendsto_const_nhds

/-- The covariant derivative of the section of the vacuum vanishes. -/
@[simp]
theorem covariantDerivative_vacuumField (z v : ℂ) : covariantDerivative vacuumField z v = 0 := by
  have hs : sectionValue vacuumField = fun _ ↦ 1 := funext sectionValue_vacuumField
  simp [covariantDerivative_apply, hs, vacuumField_apply]

/-- The covariant derivative of the section of the vacuum vanishes at infinity. -/
theorem tendsto_covariantDerivative_vacuumField :
    Tendsto (fun z ↦ covariantDerivative vacuumField z 1) (cocompact ℂ) (𝓝 0) := by
  simp_rw [covariantDerivative_vacuumField]
  exact tendsto_const_nhds

/-- The zero phase acts as the identity. -/
@[simp]
theorem phaseGauge_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) : phaseGauge x 0 = x := by
  ext z i
  fin_cases i <;> simp [fderiv_zero]

/-- Composition of phase gauges corresponds to addition of their real phases. -/
theorem phaseGauge_phaseGauge (x : ℂ → EuclideanSpace ℝ (Fin 4)) {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    phaseGauge (phaseGauge x f) g z = phaseGauge x (f + g) z := by
  ext i
  fin_cases i <;>
    simp [fderiv_add hf hg, Real.cos_add, Real.sin_add] <;> ring

/-- The infinitesimal charge-one action is the derivative of the actual phase gauge action. -/
theorem hasDerivAt_phaseGauge (x : ℂ → EuclideanSpace ℝ (Fin 4)) (f : ℂ → ℝ) (z : ℂ)
    (i : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ phaseGauge x (t • f) z i) (gaugeDirection x f z i) 0 := by
  have hd : ∀ t : ℝ, fderiv ℝ (t • f) z = t • fderiv ℝ f z :=
    fun t ↦ congrFun (fderiv_const_smul_field t) z
  have ht := (hasDerivAt_id (0 : ℝ)).mul_const (f z)
  fin_cases i
  · simpa [hd, Pi.sub_def] using (hasDerivAt_const (0 : ℝ) (x z 0)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ f z 1))
  · simpa [hd, Pi.sub_def] using (hasDerivAt_const (0 : ℝ) (x z 1)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ f z I))
  · simpa [Pi.sub_def] using (ht.cos.mul_const (x z 2)).sub (ht.sin.mul_const (x z 3))
  · simpa [Pi.add_def] using (ht.sin.mul_const (x z 2)).add (ht.cos.mul_const (x z 3))

/-- The curvature defect is gauge invariant, and the complex defect transforms by the
same unit phase as the section. This statement includes non-solution fields. -/
theorem equation_phaseGauge {x : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z) (hf : ContDiffAt ℝ 2 f z) :
    equation (phaseGauge x f) z =
      !₂[equation x z 0,
        Real.cos (f z) * equation x z 1 - Real.sin (f z) * equation x z 2,
        Real.sin (f z) * equation x z 1 + Real.cos (f z) * equation x z 2] := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm := (hf.isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  have hf' := hf.differentiableAt (by norm_num)
  have hpartial (v : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) z :=
    hdf.clm_apply (differentiableAt_const _)
  have htrig := Real.sin_sq_add_cos_sq (f z)
  ext i
  fin_cases i <;>
    simp [fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul,
      hx, hpartial, hf'.cos, hf'.sin, fderiv_cos hf', fderiv_sin hf',
      fderiv_clm_apply hdf (differentiableAt_const _)]
  · linear_combination (x z 2 ^ 2 + x z 3 ^ 2) / 2 * htrig + hcomm
  · ring
  · ring

/-- A phase gauge transformation preserves the solution condition in both directions. -/
@[simp]
theorem equation_phaseGauge_eq_zero_iff {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {f : ℂ → ℝ} {z : ℂ}
    (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z) (hf : ContDiffAt ℝ 2 f z) :
    equation (phaseGauge x f) z = 0 ↔ equation x z = 0 := by
  rw [equation_phaseGauge hx hf]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
  have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply] at h₀ h₁ h₂
  have htrig := Real.sin_sq_add_cos_sq (f z)
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  all_goals simp only [PiLp.zero_apply]
  · exact h₀
  · linear_combination Real.cos (f z) * h₁ + Real.sin (f z) * h₂ - equation x z 1 * htrig
  · linear_combination -Real.sin (f z) * h₁ + Real.cos (f z) * h₂ - equation x z 2 * htrig

/-- **The section of a vortex determines its connection where it does not vanish.** If two fields
satisfy the holomorphicity equation `∂bar_a α = 0`, have continuous connection components and the
same section, and the zero set of that section has empty interior, then the fields are equal. -/
theorem eq_of_forall_section_eq {x y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx₀ : Continuous fun z ↦ x z 0) (hx₁ : Continuous fun z ↦ x z 1)
    (hy₀ : Continuous fun z ↦ y z 0) (hy₁ : Continuous fun z ↦ y z 1)
    (hxsol : ∀ z, equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hysol : ∀ z, equation y z 1 = 0 ∧ equation y z 2 = 0)
    (h₂ : ∀ z, x z 2 = y z 2) (h₃ : ∀ z, x z 3 = y z 3)
    (hdense : Dense {z | y z 2 ^ 2 + y z 3 ^ 2 ≠ 0}) : x = y := by
  -- Off the zeros of the section, the two holomorphicity equations are a nondegenerate linear
  -- system for the difference of the connections.
  have hb (z : ℂ) (hz : y z 2 ^ 2 + y z 3 ^ 2 ≠ 0) : x z 0 = y z 0 ∧ x z 1 = y z 1 := by
    obtain ⟨hx₁, hx₂⟩ := hxsol z
    obtain ⟨hy₁, hy₂⟩ := hysol z
    simp only [equation_apply_one, equation_apply_two, h₂, h₃] at hx₁ hx₂ hy₁ hy₂
    have e₀ : (x z 0 - y z 0) * (y z 2 ^ 2 + y z 3 ^ 2) = 0 := by
      linear_combination -y z 3 * (hx₁ - hy₁) + y z 2 * (hx₂ - hy₂)
    have e₁ : (x z 1 - y z 1) * (y z 2 ^ 2 + y z 3 ^ 2) = 0 := by
      linear_combination -y z 2 * (hx₁ - hy₁) - y z 3 * (hx₂ - hy₂)
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 e₀).resolve_right hz),
      sub_eq_zero.1 ((mul_eq_zero.1 e₁).resolve_right hz)⟩
  have h₀ := hx₀.ext_on hdense hy₀ fun z hz ↦ (hb z hz).1
  have h₁ := hx₁.ext_on hdense hy₁ fun z hz ↦ (hb z hz).2
  ext z i
  fin_cases i
  exacts [congrFun h₀ z, congrFun h₁ z, h₂ z, h₃ z]

/-- Exact quadratic expansion of the vortex equation, with no higher remainder. -/
theorem equation_add_smul {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z)
    (hy : ∀ i, DifferentiableAt ℝ (fun w ↦ y w i) z) (t : ℝ) :
    equation (x + t • y) z =
      equation x z + t • linearizedEquation x y z + t ^ 2 • quadraticTerm y z := by
  ext i
  fin_cases i <;>
    simp [fderiv_fun_add, fderiv_const_mul, hx, hy] <;> ring

/-- The differential expression `linearizedEquation` is the first variation along every
differentiable field direction, evaluated at any fixed point of the plane. -/
theorem hasDerivAt_equation {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z)
    (hy : ∀ i, DifferentiableAt ℝ (fun w ↦ y w i) z) :
    HasDerivAt (fun t : ℝ ↦ equation (x + t • y) z) (linearizedEquation x y z) 0 := by
  simp_rw [equation_add_smul hx hy]
  convert ((hasDerivAt_const (0 : ℝ) (equation x z)).add
    ((hasDerivAt_id (0 : ℝ)).smul_const (linearizedEquation x y z))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (quadraticTerm y z)) using 1 <;> simp [Pi.add_def]

/-- At every field (off-shell), the composition of the linearized equation with the
infinitesimal gauge action is the infinitesimal rotation of the complex equation defect. -/
theorem linearizedEquation_gaugeDirection {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {f : ℂ → ℝ} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (hf : ContDiffAt ℝ 2 f z) :
    linearizedEquation x (gaugeDirection x f) z =
      !₂[0, -f z * equation x z 2, f z * equation x z 1] := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm := (hf.isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  have hf' := hf.differentiableAt (by norm_num)
  ext i
  fin_cases i <;>
    simp [fderiv_fun_neg, fderiv_fun_mul, hf', hp, hq,
      fderiv_clm_apply hdf (differentiableAt_const _)]
  · linear_combination hcomm
  · ring
  · ring

/-- At a solution, the infinitesimal gauge action followed by the linearized equation is zero.
This is the differential-complex identity `d₁ d₀ = 0`. -/
theorem linearizedEquation_gaugeDirection_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {f : ℂ → ℝ} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (hf : ContDiffAt ℝ 2 f z)
    (hsol : equation x z = 0) : linearizedEquation x (gaugeDirection x f) z = 0 := by
  rw [linearizedEquation_gaugeDirection hp hq hf, hsol]
  ext i
  fin_cases i <;> simp

/-! ### The velocity of a family of vortices solves the linearized equation -/

section Linearization

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : P → ℂ → EuclideanSpace ℝ (Fin 4)} {p : P} {z : ℂ}

/-- **The velocity of a family of vortices solves the linearized equation.** Let `F` be a family of
plane fields, jointly `C²` in the parameter and the point near `(p, z)`, solving the vortex
equation at `z` for all parameters near `p`. Then for every direction `v` the velocity
`w ↦ ∂_v F_p (w)` satisfies the linearized vortex equation `d₁ ∂_v F_p = 0` of `F_p` at `z`. -/
theorem linearizedEquation_fderiv_eq_zero (hF : ContDiffAt ℝ 2 (Function.uncurry F) (p, z))
    (hsol : ∀ᶠ q in 𝓝 p, equation (F q) z = 0) (v : P) :
    linearizedEquation (F p) (fun w ↦ fderiv ℝ (fun q ↦ F q w) p v) z = 0 := by
  -- Each component of `q ↦ equation (F q) z` vanishes near `p`, so its derivative vanishes.
  have hzero (k : Fin 3) {g : P → ℝ} {L : P →L[ℝ] ℝ} (hL : HasFDerivAt g L p)
      (hg : ∀ q, g q = equation (F q) z k) : L v = 0 := by
    have h : g =ᶠ[𝓝 p] fun _ ↦ 0 := hsol.mono fun q hq ↦ by simp [hg, hq]
    rw [← hL.fderiv, h.fderiv_eq, fderiv_const_apply, zero_apply]
  -- The coordinates of `F` are jointly `C²`, so differentiable in each variable.
  have hG (i : Fin 4) :
      ContDiffAt ℝ (minSmoothness ℝ 2) (fun pq : P × ℂ ↦ F pq.1 pq.2 i) (p, z) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt.comp _ hF
  have hslice : DifferentiableAt ℝ (fun q ↦ F q z) p :=
    (hF.differentiableAt two_ne_zero).hasFDerivAt_slice_fst.differentiableAt
  have hc (i : Fin 4) : HasFDerivAt (fun q ↦ F q z i) (fderiv ℝ (fun q ↦ F q z i) p) p :=
    ((hG i).differentiableAt (by simp)).hasFDerivAt_slice_fst.differentiableAt.hasFDerivAt
  have hd (i : Fin 4) (e : ℂ) :=
    ((TauCeti.hasFDerivAt_spatialFDeriv (hG i)).clm_apply (hasFDerivAt_const e p)).differentiableAt
      |>.hasFDerivAt
  have hdd (i : Fin 4) (e : ℂ) : fderiv ℝ (fun q ↦ fderiv ℝ (fun w ↦ F q w i) z e) p v =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun q ↦ F q w) p v i) z e :=
    TauCeti.fderiv_fderiv_slice_piLp_apply_comm (F := Function.uncurry F)
      (by rwa [minSmoothness_of_isRCLikeNormedField]) i v e
  have hcc (i : Fin 4) := hslice.fderiv_piLp_apply i v
  ext k
  fin_cases k
  · have h := hzero 0 (((hd 0 I).sub (hd 1 1)).add
      ((((hc 2).pow 2).add ((hc 3).pow 2)).const_mul (1 / 2) |>.sub_const (1 / 8)))
      fun q ↦ by rw [equation_apply_zero]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, hdd, hcc] at h
    norm_num at h
    simp
    linear_combination h
  · have h := hzero 1 ((((hd 2 1).sub (hd 3 I)).sub ((hc 0).mul (hc 3))).sub ((hc 1).mul (hc 2)))
      fun q ↦ by rw [equation_apply_one]; simp only [Pi.sub_apply, Pi.mul_apply]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hdd, hcc] at h
    simp
    linear_combination h
  · have h := hzero 2 ((((hd 3 1).add (hd 2 I)).add ((hc 0).mul (hc 2))).sub ((hc 1).mul (hc 3)))
      fun q ↦ by rw [equation_apply_two]; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hdd, hcc] at h
    simp
    linear_combination h

end Linearization

/-- The vacuum solves the nonlinear vortex equation. -/
@[simp]
theorem equation_vacuumField (z : ℂ) : equation vacuumField z = 0 := by
  ext i
  fin_cases i <;> norm_num [vacuumField, fderiv_const_apply]

open scoped SchwartzMap LineDeriv

/-- The smooth linearization at the vacuum is exactly the curvature and two complex rows
of the existing gauge-fixed Schwartz operator. -/
theorem linearizedEquation_vacuumField (y : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) (z : ℂ) :
    linearizedEquation vacuumField y z =
      !₂[vacuumOperator y z 1, vacuumOperator y z 2, vacuumOperator y z 3] := by
  -- The simp lemma `SchwartzMap.fderiv_apply_eq_lineDerivOp_apply` turns the coordinate
  -- derivatives of `y` into coordinates of its line derivatives.
  ext i
  fin_cases i <;> simp [vacuumField] <;> ring

end TauCeti.Vortex
