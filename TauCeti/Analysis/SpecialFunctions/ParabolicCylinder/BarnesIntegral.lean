/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import Mathlib.Analysis.Meromorphic.Complex
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.BarnesKernel
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Barnes integrals of the parabolic cylinder functions

Weber's functions `U(a, z)` and `V(a, z)` are Mellin–Barnes integrals (DLMF 12.5.8 and 12.5.9).
With `t = c + iy` on the line `Re t = c` and

  `B(A, z, t) = Γ(t) Γ(A − 2t) 2^t z^{2t}`,

for `z ≠ 0` and `0 < 2c < ½ ± Re a`,

* `U(a, z) = e^{−z²/4} z^{−a−½} / (2π Γ(½ + a)) ∫_ℝ B(½ + a, z, t) dy` for `|arg z| < 3π/4`;
* `V(a, z) = √(2/π) e^{z²/4} z^{a−½} / (2π Γ(½ − a)) ∫_ℝ B(½ − a, z, t) cos(πt) dy` for
  `|arg z| < π/4`.

All powers are principal, and the integrals converge absolutely
(`Complex.integrable_barnes_kernel`, `Complex.integrable_barnes_kernel_mul_cos`).

DLMF states both formulas for a contour that separates the poles of `Γ(t)` from those of
`Γ(A − 2t)`, which exists whenever `A` is not a nonpositive integer. When `Re A ≤ 0` the contour
cannot be a vertical line. It can be deformed into any line `Re t = c`, `c > 0`, which misses the
poles `t = (A + n)/2` of `Γ(A − 2t)`, at the cost of the residues

  `(−1)^{n+1} Γ((A + n)/2) 2^{(A+n)/2} z^{A+n} / (2 n!)`

at the finitely many poles with `Re A + n < 2c`. Both formulas are proved in this form for every
such `a` and every such line.

## Main results

* `TauCeti.parabolicCylinderU_eq_barnes_integral`: DLMF 12.5.8 on a separating line.
* `TauCeti.parabolicCylinderU_eq_barnes_integral_sub_residues`: DLMF 12.5.8 for every `a` with
  `½ + a` not a nonpositive integer, with the residue correction.
* `TauCeti.parabolicCylinderV_eq_barnes_integral`: DLMF 12.5.9 on a separating line.
* `TauCeti.parabolicCylinderV_eq_barnes_integral_sub_residues`: DLMF 12.5.9 for every `a` with
  `½ − a` not a nonpositive integer, with the residue correction.

## Proof outline

For `Re z > 0` the formula for `U` on a separating line follows from the Laplace form 12.5.1, on
writing `e^{−u²/2}` as an inverse Mellin transform and exchanging the integrals. Both sides are
holomorphic in the sector `|arg z| < 3π/4`. Shifting the line to the right gives the residue
corrections for `Re a > −½`. The kernels satisfy
`A B(A, z, t) = B(A + 1, z, t) + z^{−2} B(A + 2, z, t + 1)`, and the residues do likewise; this is
the recurrence 12.8.1 of `U`, which carries the formula down to every regular `a`. The connection
formula 12.2.20 for the two rotations `± i z` gives the formulas for `V`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(iii)](https://dlmf.nist.gov/12.5.iii),
  equations 12.5.8 and 12.5.9.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.4, pp. 328–329.
-/

public section

open Complex Filter MeasureTheory Set

open scoped Nat Real Topology

namespace TauCeti

/-! ### The formula for `U` on a separating line -/

/-- For `u ≥ 0`, `(u²/2)^(-s) = 2^s u^(-2s)` with principal powers. -/
private theorem ofReal_sq_div_two_cpow_neg {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    ((u ^ 2 / 2 : ℝ) : ℂ) ^ (-s) = 2 ^ s * (u : ℂ) ^ (-(2 * s)) := by
  rw [ofReal_div, div_ofReal_cpow zero_le_two, ofReal_pow, ofReal_pow_cpow hu, ofReal_ofNat,
    cpow_neg 2 s, div_inv_eq_mul, mul_comm, Nat.cast_ofNat, mul_neg]

/-- The double integrand of the Barnes integral of `U`: on the line `t = c + iy`, the integral over
`u > 0` is a Gamma integral and the integral over `y` an exponential Mellin inversion. -/
private noncomputable def barnesPair (A z : ℂ) (c u y : ℝ) : ℂ :=
  Gamma (c + y * I) * 2 ^ ((c : ℂ) + y * I) *
    ((u : ℂ) ^ (A - 2 * (c + y * I) - 1) * exp (-(z * u)))

private theorem integral_barnesPair_right (A z : ℂ) {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ∫ y : ℝ, barnesPair A z c u y =
      2 * π * ((u : ℂ) ^ (A - 1) * exp (-(u : ℂ) ^ 2 / 2 - z * u)) := by
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hM := (Asymptotics.integral_Gamma_mul_cpow_neg hc
    (w := ((u ^ 2 / 2 : ℝ) : ℂ)) (by rw [ofReal_re]; positivity)).2
  have hF (y : ℝ) : barnesPair A z c u y = (u : ℂ) ^ (A - 1) * exp (-(z * u)) *
      (Gamma (c + y * I) * ((u ^ 2 / 2 : ℝ) : ℂ) ^ (-((c : ℂ) + y * I))) := by
    rw [barnesPair, ofReal_sq_div_two_cpow_neg hu.le,
      show A - 2 * (c + y * I) - 1 = A - 1 + -(2 * ((c : ℂ) + y * I)) by ring, cpow_add _ _ hu0]
    ring
  simp only [hF]
  rw [integral_const_mul, hM, show -(u : ℂ) ^ 2 / 2 - z * u =
    -(z * u) + -((u ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, exp_add]
  ring

private theorem integral_barnesPair_left {A z : ℂ} {c : ℝ} (hcA : 2 * c < A.re) (hz : 0 < z.re)
    (y : ℝ) : ∫ u in Ioi (0 : ℝ), barnesPair A z c u y =
      z ^ (-A) * (Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) *
        2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I))) := by
  simp only [barnesPair]
  rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (by simpa using hcA) hz,
    show -(A - 2 * ((c : ℂ) + y * I)) = -A + 2 * ((c : ℂ) + y * I) by ring,
    cpow_add _ _ (ne_zero_of_re_pos hz)]
  ring

private theorem integrable_barnesPair {A z : ℂ} {c : ℝ} (hc : 0 < c) (hcA : 2 * c < A.re)
    (hz : 0 < z.re) :
    Integrable (Function.uncurry (barnesPair A z c)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hc' : ∀ n : ℕ, c ≠ -n := fun n ↦ ((neg_nonpos.mpr n.cast_nonneg).trans_lt hc).ne'
  have h₁ : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (A - 2 * c - 1) * exp (-(z * u))) (Ioi 0) :=
    integrableOn_cpow_mul_exp_neg_mul_Ioi (by simpa using hcA) hz
  have hΓ : Measurable fun y : ℝ ↦ Gamma (c + y * I) :=
    (continuous_Gamma_add_mul_I (by simpa using hc')).measurable
  refine (h₁.norm.mul_prod ((verticalIntegrable_Gamma hc').norm.const_mul (2 ^ c))).mono' ?_ ?_
  · have : Measurable (Function.uncurry (barnesPair A z c)) := by
      simp only [Function.uncurry_def, barnesPair]
      exact ((hΓ.comp measurable_snd).mul (by fun_prop)).mul (by fun_prop)
    exact this.aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p (hp : 0 < p.1)
    refine le_of_eq ?_
    simp only [Function.uncurry_def, barnesPair, norm_mul, norm_cpow_eq_rpow_re_of_pos hp,
      ← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos zero_lt_two]
    simp
    ring

/-- For `0 < 2c < Re A` and `Re z > 0`, the Mellin representation of `e^{-u²/2}` turns the Laplace
integral of `u^(A-1) e^{-u²/2}` into the Barnes integral. -/
private theorem two_pi_mul_integral_eq_barnes {A z : ℂ} {c : ℝ} (hc : 0 < c) (hcA : 2 * c < A.re)
    (hz : 0 < z.re) :
    2 * π * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (A - 1) * exp (-(u : ℂ) ^ 2 / 2 - z * u) =
      z ^ (-A) * ∫ y : ℝ, Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) *
        2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I)) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ integral_barnesPair_right A z hc hu,
    integral_integral_swap (integrable_barnesPair hc hcA hz)]
  simp only [integral_barnesPair_left hcA hz]

/-- **The Barnes integral of `U`** (DLMF 12.5.8): for `z ≠ 0`, `|arg z| < 3π/4` and
`0 < 2c < ½ + Re a`,
`U(a, z) = e^{−z²/4} z^{−a−½} / (2π Γ(½ + a)) · ∫_ℝ Γ(t) Γ(½ + a − 2t) 2^t z^{2t} dy`, `t = c + iy`.
The line `Re t = c` separates the poles of `Γ(t)` from those of `Γ(½ + a − 2t)`. -/
theorem parabolicCylinderU_eq_barnes_integral {a z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3 * π / 4) {c : ℝ} (hc : 0 < c) (hca : 2 * c < 1 / 2 + a.re) :
    parabolicCylinderU a z = exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) /
      (2 * π * Gamma (1 / 2 + a)) *
        ∫ y : ℝ, Gamma (c + y * I) * Gamma (1 / 2 + a - 2 * (c + y * I)) *
          2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I)) := by
  have hA : (1 / 2 + a).re = 1 / 2 + a.re := by simp
  have hslit {w : ℂ} (hw : |arg w| < 3 * π / 4 ∧ 0 < ‖w‖) : w ∈ slitPlane :=
    mem_slitPlane_of_abs_arg_lt (hw.1.trans (by linarith [Real.pi_pos])) (norm_pos_iff.mp hw.2)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (g := fun w ↦ exp (-w ^ 2 / 4) * w ^ (-a - 1 / 2) / (2 * π * Gamma (1 / 2 + a)) *
      ∫ y : ℝ, Gamma (c + y * I) * Gamma (1 / 2 + a - 2 * (c + y * I)) *
        2 ^ ((c : ℂ) + y * I) * w ^ (2 * ((c : ℂ) + y * I)))
    (U := {w : ℂ | |arg w| < 3 * π / 4 ∧ 0 < ‖w‖}) (z₀ := 1)
    (fun w _ ↦ (differentiable_parabolicCylinderU a).analyticAt w)
    (AnalyticOnNhd.mul (fun w hw ↦ ?_) (analyticOnNhd_integral_barnes_kernel _
      (fun n ↦ ((neg_nonpos.mpr n.cast_nonneg).trans_lt hc).ne')
      fun n ↦ (hca.trans_le (by rw [hA]; linarith [n.cast_nonneg (α := ℝ)])).ne))
    isPreconnected_setOf_abs_arg_lt_and_lt_norm (by simp [Real.pi_pos]) ?_
    ⟨hz, norm_pos_iff.mpr hz0⟩
  · have h₁ : AnalyticAt ℂ (fun w : ℂ ↦ exp (-w ^ 2 / 4)) w := by fun_prop
    exact (h₁.mul (analyticAt_id.cpow analyticAt_const (hslit hw))).div_const
  · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by simp)] with w (hw : 0 < w.re)
    have h := two_pi_mul_integral_eq_barnes hc (hca.trans_eq hA.symm) hw
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [parabolicCylinderU_eq_integral (by linarith), show a - 1 / 2 = 1 / 2 + a - 1 by ring,
      show -a - 1 / 2 = -(1 / 2 + a) by ring, mul_div_right_comm, mul_assoc, ← h]
    field_simp

/-! ### Separating contours: residue corrections -/

/-- The residue of the Barnes kernel `Γ(t) Γ(A - 2t) 2^t z^(2t)` at `t = (A + n) / 2`. -/
private noncomputable def barnesResidue (A z : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ (n + 1) * Gamma ((A + n) / 2) * 2 ^ ((A + n) / 2) * z ^ (A + n) / (2 * (n ! : ℂ))

/-- The Barnes integral over the line `Re t = c`, divided by `2π`, minus the residues of the poles
`t = (A + n) / 2` to the left of the line. -/
private noncomputable def barnesCorrected (A z : ℂ) (c : ℝ) : ℂ :=
  (∫ y : ℝ, Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) * 2 ^ ((c : ℂ) + y * I) *
    z ^ (2 * ((c : ℂ) + y * I))) / (2 * π) -
      ∑ n ∈ Finset.range ⌈2 * c - A.re⌉₊, barnesResidue A z n

private theorem differentiableAt_barnes_kernel {A z t : ℂ} (hz0 : z ≠ 0) (ht : 0 < t.re)
    (hA : ∀ n : ℕ, t ≠ (A + n) / 2) :
    DifferentiableAt ℂ (fun t ↦ Gamma t * Gamma (A - 2 * t) * 2 ^ t * z ^ (2 * t)) t := by
  have h₁ : DifferentiableAt ℂ Gamma t := differentiableAt_Gamma t fun m hm ↦ by
    simp [hm] at ht
    linarith [m.cast_nonneg (α := ℝ)]
  have h₂ : DifferentiableAt ℂ (fun t ↦ Gamma (A - 2 * t)) t :=
    (differentiableAt_Gamma (A - 2 * t) fun m hm ↦ hA m (by linear_combination -hm / 2)).comp t
      (by fun_prop)
  exact ((h₁.mul h₂).mul (differentiableAt_id.const_cpow (.inl two_ne_zero))).mul
    ((differentiableAt_id.const_mul 2).const_cpow (.inl hz0))

private theorem residue_barnes_kernel {A z : ℂ} (hz0 : z ≠ 0) (n : ℕ)
    (hA : ∀ m : ℕ, (A + n) / 2 ≠ -m) :
    Contour.residue (fun t ↦ Gamma t * Gamma (A - 2 * t) * 2 ^ t * z ^ (2 * t)) ((A + n) / 2) =
      barnesResidue A z n := by
  refine Contour.residue_eq_of_tendsto_sub_mul ?_ (tendsto_sub_mul_barnes_kernel A z n hA)
  have h₂ : MeromorphicAt (fun t ↦ Gamma (A - 2 * t)) ((A + n) / 2) :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  exact (((Meromorphic.Gamma _).mul h₂).mul
    (analyticAt_const.cpow analyticAt_id (by simp)).meromorphicAt).mul
      (Differentiable.analyticAt (fun t ↦ (differentiableAt_id.const_mul 2).const_cpow
        (.inl hz0)) _).meromorphicAt

/-- Moving the line to the right past the poles `t = (A + n) / 2` adds their residues. -/
private theorem barnesCorrected_eq {A z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 3 * π / 4) {c d : ℝ}
    (hd : 0 < d) (hdA : 2 * d < A.re) (hdc : d ≤ c) (havoid : ∀ n : ℕ, 2 * c ≠ A.re + n) :
    barnesCorrected A z c = (∫ y : ℝ, Gamma (d + y * I) * Gamma (A - 2 * (d + y * I)) *
      2 ^ ((d : ℂ) + y * I) * z ^ (2 * ((d : ℂ) + y * I))) / (2 * π) := by
  have hpos {x : ℝ} (hx : 0 < x) (n : ℕ) : x ≠ -n :=
    ((neg_nonpos.mpr n.cast_nonneg).trans_lt hx).ne'
  have hre (n : ℕ) : ((A + n) / 2).re = (A.re + n) / 2 := by simp
  have hinj : Function.Injective fun n : ℕ ↦ (A + n) / 2 := fun m n h ↦ by simpa using h
  set P := (Finset.range ⌈2 * c - A.re⌉₊).image fun n : ℕ ↦ (A + n) / 2
  have hdiff (t : ℂ) (ht : 0 < t.re) (htc : t.re ≤ c) (htP : t ∉ P) :
      DifferentiableAt ℂ (fun t ↦ Gamma t * Gamma (A - 2 * t) * 2 ^ t * z ^ (2 * t)) t := by
    refine differentiableAt_barnes_kernel hz0 ht fun n hn ↦ htP ?_
    have h := (hre n).symm.trans_le (hn ▸ htc)
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_ceil.mpr
      (lt_sub_iff_add_lt'.mpr ((havoid n).symm.lt_of_le (by linarith)))), hn.symm⟩
  have h := Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue
    (fun t ↦ Gamma t * Gamma (A - 2 * t) * 2 ^ t * z ^ (2 * t)) hdc P
    (by
      simp only [P, Finset.forall_mem_image, Finset.mem_range, Nat.lt_ceil, hre]
      intro n hn
      constructor <;> linarith [n.cast_nonneg (α := ℝ)])
    (fun t ht ↦ (hdiff t (hd.trans_le ht.1.1) ht.1.2 ht.2).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t (hd.trans ht.1.1) ht.1.2.le ht.2).differentiableWithinAt)
    (integrable_barnes_kernel hz (hpos (hd.trans_le hdc)) havoid)
    (integrable_barnes_kernel hz (hpos hd) fun n ↦
      (hdA.trans_le (le_add_of_nonneg_right n.cast_nonneg)).ne)
    (tendsto_intervalIntegral_barnes_kernel hz d c atTop_le_cocompact)
    (tendsto_intervalIntegral_barnes_kernel hz d c atBot_le_cocompact)
  have hres : ∑ p ∈ P, Contour.residue
      (fun t ↦ Gamma t * Gamma (A - 2 * t) * 2 ^ t * z ^ (2 * t)) p =
        ∑ n ∈ Finset.range ⌈2 * c - A.re⌉₊, barnesResidue A z n := by
    rw [Finset.sum_image hinj.injOn]
    refine Finset.sum_congr rfl fun n _ ↦ residue_barnes_kernel hz0 n fun m hm ↦ ?_
    have := congrArg re hm
    rw [hre] at this
    simp at this
    linarith [n.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [barnesCorrected, sub_eq_iff_eq_add.mp h, hres, add_div, mul_div_cancel_left₀ _ hπ,
    add_sub_cancel_left]

/-- The Barnes kernels at `A`, `A + 1` and `A + 2` satisfy a three-term relation, in which the last
kernel is taken on the line shifted by `1`. -/
private theorem mul_barnes_kernel {A z t : ℂ} (hz0 : z ≠ 0) (ht : t ≠ 0) (hAt : A - 2 * t ≠ 0) :
    A * (Gamma t * Gamma (A - 2 * t) * 2 ^ t * z ^ (2 * t)) =
      Gamma t * Gamma (A + 1 - 2 * t) * 2 ^ t * z ^ (2 * t) +
        Gamma (t + 1) * Gamma (A + 2 - 2 * (t + 1)) * 2 ^ (t + 1) * z ^ (2 * (t + 1)) / z ^ 2 := by
  rw [show A + 1 - 2 * t = A - 2 * t + 1 by ring, show A + 2 - 2 * (t + 1) = A - 2 * t by ring,
    Gamma_add_one _ ht, Gamma_add_one _ hAt, cpow_add _ _ two_ne_zero, cpow_one,
    show 2 * (t + 1) = 2 * t + 2 by ring, cpow_add _ _ hz0, cpow_ofNat]
  field_simp
  ring

/-- The residues satisfy the relation of `mul_barnes_kernel`; at `n = 0` the kernel at `A + 1` is
regular. -/
private theorem mul_barnesResidue_zero {A z : ℂ} (hz0 : z ≠ 0) (hA : A ≠ 0) :
    A * barnesResidue A z 0 = barnesResidue (A + 2) z 0 / z ^ 2 := by
  simp only [barnesResidue, Nat.cast_zero, add_zero]
  rw [show (A + 2) / 2 = A / 2 + 1 by ring, Gamma_add_one _ (div_ne_zero hA two_ne_zero),
    cpow_add _ _ two_ne_zero, cpow_one, cpow_add _ _ hz0, cpow_ofNat]
  field_simp

private theorem mul_barnesResidue_succ {A z : ℂ} (hz0 : z ≠ 0) {n : ℕ} (hA : A + n + 1 ≠ 0) :
    A * barnesResidue A z (n + 1) =
      barnesResidue (A + 1) z n + barnesResidue (A + 2) z (n + 1) / z ^ 2 := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [barnesResidue, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
  rw [show A + 1 + n = A + n + 1 by ring, show A + (n + 1) = A + n + 1 by ring,
    show A + 2 + (n + 1) = A + n + 1 + 2 by ring,
    show (A + n + 1 + 2) / 2 = (A + n + 1) / 2 + 1 by ring,
    Gamma_add_one _ (div_ne_zero hA two_ne_zero), cpow_add _ _ two_ne_zero, cpow_one,
    cpow_add _ 2 hz0, cpow_ofNat]
  field_simp
  ring

/-- The three-term relation for the corrected Barnes integrals, which is the recurrence
DLMF 12.8.1 of `U`. -/
private theorem mul_barnesCorrected {A z : ℂ} (hA : ∀ n : ℕ, A ≠ -(n : ℂ)) (hz0 : z ≠ 0)
    (hz : |arg z| < 3 * π / 4) {c : ℝ} (hc : 0 < c) (havoid : ∀ n : ℕ, 2 * c ≠ A.re + n) :
    A * barnesCorrected A z c =
      barnesCorrected (A + 1) z c + barnesCorrected (A + 2) z (c + 1) / z ^ 2 := by
  have hpos {x : ℝ} (hx : 0 < x) (n : ℕ) : x ≠ -n :=
    ((neg_nonpos.mpr n.cast_nonneg).trans_lt hx).ne'
  have h₁ := integrable_barnes_kernel (A := A + 1) hz (hpos hc) fun n h ↦
    havoid (n + 1) (by simp at h; push_cast; linarith)
  have h₂ := integrable_barnes_kernel (A := A + 2) hz (hpos (add_pos hc one_pos)) fun n h ↦
    havoid n (by simp at h; linarith)
  have hint : A * ∫ y : ℝ, Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) *
      2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I)) =
      (∫ y : ℝ, Gamma (c + y * I) * Gamma (A + 1 - 2 * (c + y * I)) *
        2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I))) +
      (∫ y : ℝ, Gamma ((c + 1 : ℝ) + y * I) * Gamma (A + 2 - 2 * ((c + 1 : ℝ) + y * I)) *
        2 ^ (((c + 1 : ℝ) : ℂ) + y * I) * z ^ (2 * (((c + 1 : ℝ) : ℂ) + y * I))) / z ^ 2 := by
    rw [← integral_const_mul, ← integral_div, ← integral_add h₁ (h₂.div_const _)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hy : ((c + 1 : ℝ) : ℂ) + y * I = c + y * I + 1 := by push_cast; ring
    simp only [hy]
    refine mul_barnes_kernel hz0 (fun h ↦ hc.ne' (by simpa using congrArg re h)) fun h ↦
      havoid 0 ?_
    have := congrArg re h
    simp at this
    simp
    linarith
  have hsum : A * ∑ n ∈ Finset.range ⌈2 * c - A.re⌉₊, barnesResidue A z n =
      ∑ n ∈ Finset.range ⌈2 * c - (A + 1).re⌉₊, barnesResidue (A + 1) z n +
        (∑ n ∈ Finset.range ⌈2 * (c + 1) - (A + 2).re⌉₊, barnesResidue (A + 2) z n) / z ^ 2 := by
    rw [show 2 * c - (A + 1).re = 2 * c - A.re - 1 by simp; ring, Nat.ceil_sub_one,
      show 2 * (c + 1) - (A + 2).re = 2 * c - A.re by simp; ring]
    rcases ⌈2 * c - A.re⌉₊ with _ | N
    · simp
    rw [Nat.add_sub_cancel, Finset.sum_range_succ', Finset.sum_range_succ', mul_add, Finset.mul_sum,
      mul_barnesResidue_zero hz0 (by simpa using hA 0), Finset.sum_congr rfl fun n _ ↦
        mul_barnesResidue_succ hz0 (n := n) fun h ↦ hA (n + 1) (by push_cast; linear_combination h),
      Finset.sum_add_distrib, ← Finset.sum_div]
    ring
  simp only [barnesCorrected]
  linear_combination hint / (2 * π) - hsum

private theorem parabolicCylinderU_eq_barnesCorrected (m : ℕ) :
    ∀ {a z : ℂ} {c : ℝ}, -(m : ℝ) < 1 / 2 + a.re → (∀ n : ℕ, a + 1 / 2 ≠ -(n : ℂ)) → z ≠ 0 →
      |arg z| < 3 * π / 4 → 0 < c → (∀ n : ℕ, 2 * c ≠ 1 / 2 + a.re + n) →
      parabolicCylinderU a z = exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) / Gamma (1 / 2 + a) *
        barnesCorrected (1 / 2 + a) z c := by
  induction m with
  | zero =>
    intro a z c hm _ hz0 hz hc havoid
    have hA : (1 / 2 + a).re = 1 / 2 + a.re := by simp
    obtain ⟨d, hd, hdc⟩ := exists_between (lt_min hc (show 0 < (1 / 2 + a.re) / 2 by
      simp at hm; linarith))
    have hd₂ := (lt_min_iff.mp hdc).2
    rw [barnesCorrected_eq hz0 hz hd (by rw [hA]; linarith) (lt_min_iff.mp hdc).1.le
      (by simpa only [hA] using havoid),
      parabolicCylinderU_eq_barnes_integral hz0 hz hd (by linarith)]
    ring
  | succ m ih =>
    intro a z c hm ha hz0 hz hc havoid
    push_cast at hm
    have hA0 : 1 / 2 + a ≠ 0 := by simpa [add_comm] using ha 0
    have hA1 : 1 / 2 + a + 1 ≠ 0 := fun h ↦ ha 1 (by push_cast; linear_combination h)
    have h₁ := ih (a := a + 1) (z := z) (c := c) (by simp; linarith)
      (fun n h ↦ ha (n + 1) (by push_cast; linear_combination h)) hz0 hz hc
      fun n h ↦ havoid (n + 1) (by simp at h; push_cast; linarith)
    have h₂ := ih (a := a + 2) (z := z) (c := c + 1) (by simp; linarith)
      (fun n h ↦ ha (n + 2) (by push_cast; linear_combination h)) hz0 hz (by linarith)
      fun n h ↦ havoid n (by simp at h; linarith)
    have hrec := parabolicCylinderU_recurrence (a + 1) z
    have hB := mul_barnesCorrected (A := 1 / 2 + a) (z := z) (c := c)
      (fun n h ↦ ha n (by linear_combination h)) hz0 hz hc (by simpa using havoid)
    have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero fun n h ↦ ha n (by linear_combination h)
    rw [show 1 / 2 + (a + 1) = 1 / 2 + a + 1 by ring, Gamma_add_one _ hA0,
      show -(a + 1) - 1 / 2 = -a - 1 / 2 - 1 by ring, cpow_sub _ _ hz0, cpow_one] at h₁
    rw [show 1 / 2 + (a + 2) = 1 / 2 + a + 2 by ring,
      show Gamma (1 / 2 + a + 2) = (1 / 2 + a + 1) * ((1 / 2 + a) * Gamma (1 / 2 + a)) by
        rw [show 1 / 2 + a + 2 = 1 / 2 + a + 1 + 1 by ring, Gamma_add_one _ hA1,
          Gamma_add_one _ hA0],
      show -(a + 2) - 1 / 2 = -a - 1 / 2 - 2 by ring, cpow_sub _ _ hz0, cpow_ofNat] at h₂
    rw [add_sub_cancel_right, show a + 1 + 1 = a + 2 by ring, h₁, h₂] at hrec
    rw [eq_sub_of_add_eq hB.symm, show a + 1 + 1 / 2 = 1 / 2 + a + 1 by ring] at hrec
    generalize 1 / 2 + a = A at *
    generalize z ^ (-a - 1 / 2) = Z at *
    field_simp at hrec ⊢
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hz0) hA0) ?_
    linear_combination -hrec

/-- **The Barnes integral of `U` for a separating contour** (DLMF 12.5.8), for every `a` with
`½ + a ∉ {0, −1, −2, …}`, `z ≠ 0` and `|arg z| < 3π/4`. The separating contour is replaced by a line
`Re t = c`, `c > 0`, which misses the poles `t = (½ + a + n)/2` of `Γ(½ + a − 2t)`; the residues
of the kernel at the finitely many of these poles with `½ + Re a + n < 2c` are subtracted. -/
theorem parabolicCylinderU_eq_barnes_integral_sub_residues {a z : ℂ}
    (ha : ∀ n : ℕ, a + 1 / 2 ≠ -(n : ℂ)) (hz0 : z ≠ 0) (hz : |arg z| < 3 * π / 4) {c : ℝ}
    (hc : 0 < c) (havoid : ∀ n : ℕ, 2 * c ≠ 1 / 2 + a.re + n) :
    parabolicCylinderU a z = exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) / Gamma (1 / 2 + a) *
      ((∫ y : ℝ, Gamma (c + y * I) * Gamma (1 / 2 + a - 2 * (c + y * I)) *
          2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I))) / (2 * π) -
        ∑ n ∈ Finset.range ⌈2 * c - (1 / 2 + a.re)⌉₊,
          (-1) ^ (n + 1) * Gamma ((1 / 2 + a + n) / 2) * 2 ^ ((1 / 2 + a + n) / 2) *
            z ^ (1 / 2 + a + n) / (2 * (n ! : ℂ))) := by
  have h := parabolicCylinderU_eq_barnesCorrected ⌈-(1 / 2 + a.re) + 1⌉₊
    (by linarith [Nat.le_ceil (-(1 / 2 + a.re) + 1)]) ha hz0 hz hc havoid
  simpa only [barnesCorrected, barnesResidue, show (1 / 2 + a).re = 1 / 2 + a.re by simp] using h

/-! ### The formula for `V` -/

/-- For `|arg z| < π/4` and a sign `ε`, principal powers of `ε i z` split. -/
private theorem sign_mul_I_mul_cpow {z ε : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π / 4)
    (hε : ε = 1 ∨ ε = -1) :
    |arg (ε * I * z)| < 3 * π / 4 ∧
      ∀ s : ℂ, (ε * I * z) ^ s = exp (ε * I * π * (s / 2)) * z ^ s := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
  rcases hε with rfl | rfl
  · rw [one_mul, arg_I_mul hz0 (by linarith), abs_lt]
    refine ⟨by constructor <;> linarith [Real.pi_pos], fun s ↦ ?_⟩
    rw [mul_cpow (by rw [arg_I]; constructor <;> linarith), cpow_def_of_ne_zero I_ne_zero, log_I]
    ring_nf
  · rw [neg_one_mul, arg_neg_I_mul hz0 (by linarith), abs_lt]
    refine ⟨by constructor <;> linarith [Real.pi_pos], fun s ↦ ?_⟩
    rw [mul_cpow (by rw [arg_neg_I]; constructor <;> linarith),
      cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
    ring_nf

/-- The average of the corrected Barnes integrals at `± i z` carries a factor `cos (π t)`. -/
private theorem barnesCorrected_rotations {A z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π / 4) {c : ℝ}
    (hc : 0 < c) (havoid : ∀ n : ℕ, 2 * c ≠ A.re + n) :
    (barnesCorrected A (1 * I * z) c + barnesCorrected A (-1 * I * z) c) / 2 =
      (∫ y : ℝ, Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) * 2 ^ ((c : ℂ) + y * I) *
        z ^ (2 * ((c : ℂ) + y * I)) * cos (π * (c + y * I))) / (2 * π) -
      ∑ n ∈ Finset.range ⌈2 * c - A.re⌉₊,
        (-1) ^ (n + 1) * Gamma ((A + n) / 2) * 2 ^ ((A + n) / 2) * z ^ (A + n) /
          (2 * (n ! : ℂ)) * cos (π * ((A + n) / 2)) := by
  obtain ⟨hz₁, hp₁⟩ := sign_mul_I_mul_cpow hz0 hz (.inl rfl)
  obtain ⟨hz₂, hp₂⟩ := sign_mul_I_mul_cpow hz0 hz (.inr rfl)
  have hc' : ∀ n : ℕ, c ≠ -n := fun n ↦ ((neg_nonpos.mpr n.cast_nonneg).trans_lt hc).ne'
  have hcos (s : ℂ) : cos (π * s) = (exp (1 * I * π * s) + exp (-1 * I * π * s)) / 2 := by
    rw [Complex.cos]
    ring_nf
  have hint := integral_add (integrable_barnes_kernel hz₁ hc' havoid)
    (integrable_barnes_kernel hz₂ hc' havoid)
  have hsum : (∑ n ∈ Finset.range ⌈2 * c - A.re⌉₊, barnesResidue A (1 * I * z) n +
      ∑ n ∈ Finset.range ⌈2 * c - A.re⌉₊, barnesResidue A (-1 * I * z) n) / 2 =
        ∑ n ∈ Finset.range ⌈2 * c - A.re⌉₊,
          (-1) ^ (n + 1) * Gamma ((A + n) / 2) * 2 ^ ((A + n) / 2) * z ^ (A + n) /
            (2 * (n ! : ℂ)) * cos (π * ((A + n) / 2)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [barnesResidue, barnesResidue, hp₁, hp₂, hcos]
    ring
  rw [← hsum, barnesCorrected, barnesCorrected]
  have hI : ∫ y : ℝ, Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) * 2 ^ ((c : ℂ) + y * I) *
      z ^ (2 * ((c : ℂ) + y * I)) * cos (π * (c + y * I)) =
      ((∫ y : ℝ, Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) * 2 ^ ((c : ℂ) + y * I) *
        (1 * I * z) ^ (2 * ((c : ℂ) + y * I))) +
      ∫ y : ℝ, Gamma (c + y * I) * Gamma (A - 2 * (c + y * I)) * 2 ^ ((c : ℂ) + y * I) *
        (-1 * I * z) ^ (2 * ((c : ℂ) + y * I))) / 2 := by
    rw [← hint, ← integral_div]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [hp₁, hp₂, hcos, mul_div_cancel_left₀ _ (two_ne_zero (α := ℂ))]
    ring
  rw [hI]
  ring

/-- **The Barnes integral of `V` for a separating contour** (DLMF 12.5.9), for every `a` with
`½ − a ∉ {0, −1, −2, …}`, `z ≠ 0` and `|arg z| < π/4`. The separating contour is replaced by a line
`Re t = c`, `c > 0`, which misses the poles `t = (½ − a + n)/2` of `Γ(½ − a − 2t)`; the residues
of the integrand at the finitely many of these poles with `½ − Re a + n < 2c` are subtracted. -/
theorem parabolicCylinderV_eq_barnes_integral_sub_residues {a z : ℂ}
    (ha : ∀ n : ℕ, 1 / 2 - a ≠ -(n : ℂ)) (hz0 : z ≠ 0) (hz : |arg z| < π / 4) {c : ℝ}
    (hc : 0 < c) (havoid : ∀ n : ℕ, 2 * c ≠ 1 / 2 - a.re + n) :
    parabolicCylinderV a z =
      Real.sqrt (2 / π) * exp (z ^ 2 / 4) * z ^ (a - 1 / 2) / Gamma (1 / 2 - a) *
        ((∫ y : ℝ, Gamma (c + y * I) * Gamma (1 / 2 - a - 2 * (c + y * I)) *
            2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I)) * cos (π * (c + y * I))) /
              (2 * π) -
          ∑ n ∈ Finset.range ⌈2 * c - (1 / 2 - a.re)⌉₊,
            (-1) ^ (n + 1) * Gamma ((1 / 2 - a + n) / 2) * 2 ^ ((1 / 2 - a + n) / 2) *
              z ^ (1 / 2 - a + n) / (2 * (n ! : ℂ)) * cos (π * ((1 / 2 - a + n) / 2))) := by
  have hre : (1 / 2 - a).re = 1 / 2 - a.re := by simp
  -- The two rotated values of `U(−a, ·)` in DLMF 12.2.20.
  have hU {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
      exp (-ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU (-a) (ε * I * z) =
        exp (z ^ 2 / 4) * z ^ (a - 1 / 2) / Gamma (1 / 2 - a) *
          barnesCorrected (1 / 2 - a) (ε * I * z) c := by
    obtain ⟨hzε, hp⟩ := sign_mul_I_mul_cpow hz0 hz hε
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [parabolicCylinderU_eq_barnesCorrected ⌈-(1 / 2 - a.re) + 1⌉₊
      (by simp only [neg_re]; linarith [Nat.le_ceil (-(1 / 2 - a.re) + 1)])
      (fun n h ↦ ha n (by linear_combination h))
      (mul_ne_zero (mul_ne_zero (by rintro rfl; simp at hε2) I_ne_zero) hz0) hzε hc
      (by simpa [sub_eq_add_neg] using havoid), hp, neg_neg, ← sub_eq_add_neg,
      show -(ε * I * z) ^ 2 / 4 = z ^ 2 / 4 by rw [mul_pow, mul_pow, hε2, I_sq]; ring]
    have hexp : exp (-ε * I * π * (a / 2 - 1 / 4)) * exp (ε * I * π * ((a - 1 / 2) / 2)) = 1 := by
      rw [← exp_add, ← exp_zero]
      ring_nf
    linear_combination exp (z ^ 2 / 4) * z ^ (a - 1 / 2) / Gamma (1 / 2 - a) *
      barnesCorrected (1 / 2 - a) (ε * I * z) c * hexp
  have hB := barnesCorrected_rotations (A := 1 / 2 - a) hz0 hz hc (by simpa only [hre] using havoid)
  rw [hre] at hB
  rw [← hB]
  linear_combination (parabolicCylinderV_eq_add_rotation a z 1 (.inl rfl) +
    parabolicCylinderV_eq_add_rotation a z (-1) (.inr rfl)) / 2 +
      Real.sqrt (2 / π) / 2 * (hU (.inl rfl) + hU (.inr rfl))

/-- **The Barnes integral of `V`** (DLMF 12.5.9): for `z ≠ 0`, `|arg z| < π/4` and
`0 < 2c < ½ − Re a`,
`V(a, z) = √(2/π) e^{z²/4} z^{a−½} / (2π Γ(½ − a)) ·
∫_ℝ Γ(t) Γ(½ − a − 2t) 2^t z^{2t} cos(πt) dy`, `t = c + iy`.
The line `Re t = c` separates the poles of `Γ(t)` from those of `Γ(½ − a − 2t)`. -/
theorem parabolicCylinderV_eq_barnes_integral {a z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < π / 4) {c : ℝ} (hc : 0 < c) (hca : 2 * c < 1 / 2 - a.re) :
    parabolicCylinderV a z = Real.sqrt (2 / π) * exp (z ^ 2 / 4) * z ^ (a - 1 / 2) /
      (2 * π * Gamma (1 / 2 - a)) *
        ∫ y : ℝ, Gamma (c + y * I) * Gamma (1 / 2 - a - 2 * (c + y * I)) *
          2 ^ ((c : ℂ) + y * I) * z ^ (2 * ((c : ℂ) + y * I)) * cos (π * (c + y * I)) := by
  rw [parabolicCylinderV_eq_barnes_integral_sub_residues (fun n h ↦ ?_) hz0 hz hc
    fun n ↦ (hca.trans_le (le_add_of_nonneg_right n.cast_nonneg)).ne,
    Nat.ceil_eq_zero.mpr (by linarith), Finset.sum_range_zero, sub_zero]
  · ring
  · have := congrArg re h
    simp at this
    linarith [n.cast_nonneg (α := ℝ)]

end TauCeti
