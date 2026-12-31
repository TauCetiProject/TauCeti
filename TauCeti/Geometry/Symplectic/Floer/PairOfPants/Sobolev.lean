/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Real.Sqrt

/-!
# The Sobolev space `W^{1,2}` of the pair of pants

The Fredholm theory of the linearized Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` uses
Sobolev norms of a metric that is cylindrical on the three ends: on the end `q` it is
`ds² + dt²` in the end coordinates `(s, t)` of the end chart `φ_q`
(`TauCeti.Floer.endChart`). In the coordinate `w` of `ℂ` this metric is conformal, of the form
`ρ |dw|²` with `ρ ≍ |w - c|⁻²` near a finite puncture `c` and `ρ ≍ |w|⁻²` near `∞`, so the
`W^{1,2}` norm of a section is `∫_S (ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²)` in the coordinates of `ℂ`, up to
constants. This file fixes the conformal weight

`ρ(w) = |w|⁻² + |w - 1|⁻²` (`TauCeti.Floer.cylindricalWeight`),

a conformal weight on `S` (`TauCeti.Floer.isWeight_cylindricalWeight`) invariant under the
exchange `w ↦ 1 - w` of the two inputs (`TauCeti.Floer.cylindricalWeight_const_sub`). The Sobolev
space `TauCeti.ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight` of
`TauCeti.Analysis.Sobolev.Conformal` is then the completion of the compactly supported sections of
`S` in a norm that agrees on the ends, up to constants, with the `W^{1,2}` norm of the cylindrical
metric, and it comes with Rellich's theorem on compact subsets of `S` and Peetre's argument.

The comparison with the cylindrical metric on the ends is exact up to constants. The end chart
`φ_q(z) = c_q + b_q exp (-2πz)` is holomorphic with Jacobian `4π² |φ_q(z) - c_q|²`, and on the part
`±s ≥ 0` of each end the product of the weight and the Jacobian lies between `4π²` and `20π²`
(`TauCeti.Floer.cylindricalWeight_endChart_mul_det_fderiv_mem_Icc`). Since the Dirichlet density
changes by the Jacobian under a holomorphic change of coordinates, up to a factor `2` in a normed
space (`TauCeti.norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq_le`), the `W^{1,2}` density
`‖∂s ζ‖² + ‖∂t ζ‖² + ‖ζ‖²` of `ζ = ξ ∘ φ_q` in the end coordinates and the weighted density of `ξ`
times the Jacobian agree up to the factors `2` and `20π²`
(`TauCeti.Floer.norm_fderiv_comp_endChart_sq_add_le`,
`TauCeti.Floer.det_fderiv_endChart_mul_le`). By the change of variables formula, the
`W^{1,2}` energy of `ξ` over the image `φ_q(P × [0, 1))` of a band of the end and the energy of
`ζ` over the band agree up to the same factors
(`TauCeti.Floer.lintegral_comp_endChart_le`, `TauCeti.Floer.lintegral_image_endChart_le`), and
the same comparison holds in the positive end charts `φ'_q`, which read every end as a positive end
(`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_sq_add_le`,
`TauCeti.Floer.det_fderiv_positiveEndChart_mul_le`,
`TauCeti.Floer.lintegral_comp_positiveEndChart_le`,
`TauCeti.Floer.lintegral_image_positiveEndChart_le`). So estimates stated in the end coordinates,
such as the semi-Fredholm estimate of the linearized Floer operator along a Floer pair of pants,
transfer to the norm of `H1`. Pointwise, the weight is at least `|w - c_q|⁻²` for the center `c_q`
of every end
(`TauCeti.Floer.inv_norm_sub_endCenter_sq_le_cylindricalWeight`,
`TauCeti.Floer.inv_sqrt_cylindricalWeight_le_norm_sub_endCenter`), so the form `dt` of every end is
bounded in the cylindrical metric
(`TauCeti.Floer.abs_inv_sqrt_cylindricalWeight_mul_endAngularForm_le`). On the end `q` the weight is
at most `5 |w - c_q|⁻²` (`TauCeti.Floer.norm_sub_endCenter_sq_mul_cylindricalWeight_le`,
`TauCeti.Floer.norm_sub_endCenter_sq_le_mul_inv_cylindricalWeight`): the distance
`|w - c_q|` to the center of the end is, up to the constant `2π`, the conformal factor of the end
chart. In the positive end chart this distance is `|φ'_q(s, t) - c_q| = |b_q| exp (∓2πs)`
(`TauCeti.Floer.norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter`). Away from the
punctures, at `|w| ≥ 2`, translating by `c ∈ [0, 1]` changes the weight by at most a factor `8`
(`TauCeti.Floer.cylindricalWeight_add_le`), and at `|w| > 1`, for `|c| ≤ 1`, `√ρ(w + c)` is at
least `(2 |w|)⁻¹` (`TauCeti.Floer.inv_two_mul_norm_le_sqrt_cylindricalWeight_add`), so energies
measured in the end chart of the output end and in its translate by `c` are comparable; as
`w → ∞`, `|w|² ρ(w + v)` tends to `2` for every `v`
(`TauCeti.Floer.tendsto_normSq_mul_cylindricalWeight_add`), so translating by `v` changes the
weight by a factor tending to `1`
(`TauCeti.Floer.tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add`). In the end chart
the weighted conformal scale `r √ρ` is `2π √(|w - c_q|² ρ(w))`
(`TauCeti.Floer.positiveEndChartScale_mul_sqrt_cylindricalWeight`), which is at least `1`
(`TauCeti.Floer.inv_sqrt_cylindricalWeight_mul_inv_positiveEndChartScale_le_one`), so the positive
end charts parametrise cylindrical ends of `S` with the weight `ρ`
(`TauCeti.Floer.isCylindricalEndChart_positiveEndChart`); on the output end this is
`2π √(|w|² ρ(w))`
(`TauCeti.Floer.positiveEndChartScale_inf_mul_sqrt_cylindricalWeight`), and
`|w|² ρ(w)` (`TauCeti.Floer.normSqMulCylindricalWeight`) tends to `2`
(`TauCeti.Floer.tendsto_normSqMulCylindricalWeight_cobounded`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator.
-/

public section

noncomputable section

open Set Real MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **cylindrical weight** of the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates
`ℝ × ℝ ≃ ℂ`: `ρ(w) = |w|⁻² + |w - 1|⁻²`. The conformal metric `ρ |dw|²` agrees with the cylindrical
metric `ds² + dt²` of each end up to constants
(`TauCeti.Floer.cylindricalWeight_endChart_mul_det_fderiv_mem_Icc`). -/
def cylindricalWeight (z : ℝ × ℝ) : ℝ :=
  (Complex.normSq (Complex.equivRealProdCLM.symm z))⁻¹ +
    (Complex.normSq (Complex.equivRealProdCLM.symm z - 1))⁻¹

theorem cylindricalWeight_apply (z : ℝ × ℝ) :
    cylindricalWeight z = (Complex.normSq (Complex.equivRealProdCLM.symm z))⁻¹ +
      (Complex.normSq (Complex.equivRealProdCLM.symm z - 1))⁻¹ :=
  (rfl)

/-- The cylindrical weight is nonnegative everywhere. -/
theorem cylindricalWeight_nonneg (z : ℝ × ℝ) : 0 ≤ cylindricalWeight z :=
  add_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _)) (inv_nonneg.2 (Complex.normSq_nonneg _))

/-- The cylindrical weight is measurable on all of `ℝ × ℝ`, including the punctures, where it takes
the junk value of the inverse at `0`. -/
@[fun_prop]
theorem measurable_cylindricalWeight : Measurable cylindricalWeight := by
  rw [funext cylindricalWeight_apply]
  fun_prop

/-- The cylindrical weight is smooth on the pair of pants. -/
theorem contDiffOn_cylindricalWeight {n : WithTop ℕ∞} :
    ContDiffOn ℝ n cylindricalWeight thricePuncturedSphereReal := by
  have he : ContDiff ℝ n fun z : ℝ × ℝ ↦ Complex.equivRealProdCLM.symm z :=
    Complex.equivRealProdCLM.symm.contDiff
  simp only [funext cylindricalWeight_apply, Complex.normSq_eq_norm_sq]
  refine ((he.norm_sq ℝ).contDiffOn.inv fun z hz ↦ ?_).add
    (((he.sub contDiff_const).norm_sq ℝ).contDiffOn.inv fun z hz ↦ ?_)
  · exact pow_ne_zero 2 (norm_ne_zero_iff.2 (mem_thricePuncturedSphereReal_iff.1 hz).1)
  · exact pow_ne_zero 2 (norm_ne_zero_iff.2
      (sub_ne_zero.2 (mem_thricePuncturedSphereReal_iff.1 hz).2))

/-- The cylindrical weight is a conformal weight on the pair of pants: it is continuous and
positive on `S`. -/
theorem isWeight_cylindricalWeight :
    ConformalSobolev.IsWeight thricePuncturedSphereReal cylindricalWeight where
  isOpen := isOpen_thricePuncturedSphereReal
  continuousOn := by
    have he := Complex.equivRealProdCLM.symm.continuous
    refine ((Complex.continuous_normSq.comp he).continuousOn.inv₀ fun z hz ↦ ?_).add
      ((Complex.continuous_normSq.comp (he.sub continuous_const)).continuousOn.inv₀ fun z hz ↦ ?_)
    · exact Complex.normSq_eq_zero.not.2 (mem_thricePuncturedSphereReal_iff.1 hz).1
    · exact Complex.normSq_eq_zero.not.2 (sub_ne_zero.2 (mem_thricePuncturedSphereReal_iff.1 hz).2)
  pos z hz := by
    obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
    exact add_pos (inv_pos.2 (Complex.normSq_pos.2 h₀))
      (inv_pos.2 (Complex.normSq_pos.2 (sub_ne_zero.2 h₁)))

/-- The cylindrical weight `|w|⁻² + |w - 1|⁻²` is invariant under the exchange `w ↦ 1 - w` of the
two inputs. -/
theorem cylindricalWeight_const_sub (z : ℝ × ℝ) :
    cylindricalWeight ((1, 0) - z) = cylindricalWeight z := by
  simp [cylindricalWeight_apply, Complex.equivRealProdCLM_symm_prodMk_zero_sub, add_comm,
    Complex.normSq_eq_norm_sq, norm_sub_rev]

/-- The inverse of the cylindrical weight is continuous on the pair of pants. -/
theorem continuousOn_inv_cylindricalWeight :
    ContinuousOn (fun z ↦ (cylindricalWeight z)⁻¹) thricePuncturedSphereReal :=
  isWeight_cylindricalWeight.continuousOn.inv₀ fun z hz ↦ (isWeight_cylindricalWeight.pos z hz).ne'

/-- The arithmetic of the weight on an end: if a point lies at distance `x > 0` from the center of
its end and at distance `y ≥ x / 2` from the other finite puncture, then
`(x⁻² + y⁻²) 4π² x² ∈ [4π², 20π²]`. -/
private theorem inv_sq_add_inv_sq_mul_mem_Icc {x y : ℝ} (hx : 0 < x) (hxy : x ≤ 2 * y) :
    ((x ^ 2)⁻¹ + (y ^ 2)⁻¹) * (4 * π ^ 2 * x ^ 2) ∈ Icc (4 * π ^ 2) (20 * π ^ 2) := by
  have hy : 0 < y := by linarith
  have hr : x ^ 2 / y ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hr0 : 0 ≤ x ^ 2 / y ^ 2 := by positivity
  have h : ((x ^ 2)⁻¹ + (y ^ 2)⁻¹) * (4 * π ^ 2 * x ^ 2) = 4 * π ^ 2 * (1 + x ^ 2 / y ^ 2) := by
    field_simp
  rw [h]
  constructor <;> nlinarith [pi_pos]

/-- **The cylindrical weight on the ends.** On the part `±s ≥ 0` of the end `q`, the cylindrical
weight times the Jacobian of the end chart lies between `4π²` and `20π²`: the conformal metric
`ρ |dw|²` and the cylindrical metric `ds² + dt²` of the end agree up to these factors. -/
theorem cylindricalWeight_endChart_mul_det_fderiv_mem_Icc (q : Puncture) {z : ℝ × ℝ}
    (hz : 0 ≤ q.endSign * z.1) :
    cylindricalWeight (endChart q z) * (fderiv ℝ (endChart q) z).det ∈
      Icc (4 * π ^ 2) (20 * π ^ 2) := by
  rw [det_fderiv_endChart, cylindricalWeight_apply, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  set w := Complex.equivRealProdCLM.symm (endChart q z)
  have hd : ‖w - q.endCenter‖ = ‖q.endScale‖ * Real.exp (-(2 * π * z.1)) := by
    simp only [w, equivRealProdCLM_symm_endChart, norm_cylindricalEndLift_sub_endCenter,
      endRadius_def]
    simp [Complex.equivRealProdCLM_symm_apply]
  cases q with
  | zero =>
    -- Near `0` the point is within `1/2` of `0`, hence at least `1/2` from `1`.
    simp only [endSign_zero, one_mul, endCenter_zero, sub_zero, endScale_zero] at hz hd ⊢
    have hle : Real.exp (-(2 * π * z.1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg pi_pos.le hz])
    have hb : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h₁ : ‖w‖ ≤ 1 / 2 := by rw [hd, hb]; linarith
    have h₂ : 1 - ‖w‖ ≤ ‖w - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rwa [norm_one, norm_sub_rev] at this
    exact inv_sq_add_inv_sq_mul_mem_Icc (by rw [hd, hb]; positivity) (by linarith)
  | one =>
    -- Near `1` the point is within `1/2` of `1`, hence at least `1/2` from `0`.
    simp only [endSign_one, one_mul, endCenter_one, endScale_one] at hz hd ⊢
    have hle : Real.exp (-(2 * π * z.1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg pi_pos.le hz])
    have hb : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    have h₁ : ‖w - 1‖ ≤ 1 / 2 := by rw [hd, hb]; linarith
    have h₂ : 1 - ‖w - 1‖ ≤ ‖w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - w)
      rwa [norm_one, sub_sub_cancel, norm_sub_rev] at this
    rw [add_comm]
    exact inv_sq_add_inv_sq_mul_mem_Icc (by rw [hd, hb]; positivity) (by linarith)
  | inf =>
    -- Near `∞` the point is at distance at least `2` from `0`, hence comparable to its distance
    -- from `1`.
    simp only [endSign_inf, neg_one_mul, endCenter_inf, sub_zero, endScale_inf] at hz hd ⊢
    have hge : 1 ≤ Real.exp (-(2 * π * z.1)) :=
      Real.one_le_exp_iff.2 (by nlinarith [mul_nonneg pi_pos.le hz])
    have hb : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h₁ : 2 ≤ ‖w‖ := by rw [hd, hb]; linarith
    have h₂ : ‖w‖ - 1 ≤ ‖w - 1‖ := by
      have := norm_sub_norm_le w 1
      rwa [norm_one] at this
    exact inv_sq_add_inv_sq_mul_mem_Icc (by linarith) (by linarith)

/-- The cylindrical weight of the pair of pants is at least `|z - c_q|⁻²` for the center `c_q` of
every end: `0` for the ends at `0` and `∞`, and `1` for the end at `1`. -/
theorem inv_norm_sub_endCenter_sq_le_cylindricalWeight (q : Puncture) (z : ℝ × ℝ) :
    (‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2)⁻¹ ≤ cylindricalWeight z := by
  rw [cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h₀ : 0 ≤ (‖Complex.equivRealProdCLM.symm z‖ ^ 2)⁻¹ := by positivity
  have h₁ : 0 ≤ (‖Complex.equivRealProdCLM.symm z - 1‖ ^ 2)⁻¹ := by positivity
  cases q
  · simp only [endCenter_zero, sub_zero]
    linarith
  · simp only [endCenter_one]
    linarith
  · simp only [endCenter_inf, sub_zero]
    linarith

/-- Away from the center `c_q` of an end, the inverse square root of the cylindrical weight is at
most the distance `|z - c_q|`. -/
theorem inv_sqrt_cylindricalWeight_le_norm_sub_endCenter (q : Puncture) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    (√(cylindricalWeight z))⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ :=
  Real.inv_sqrt_le_of_inv_sq_le (norm_pos_iff.2 (sub_ne_zero.2 hz))
    (inv_norm_sub_endCenter_sq_le_cylindricalWeight q z)

/-- **The form `dt` of an end is bounded in the cylindrical metric**: away from the center of the
end `q`, the angular form of `q` has absolute value at most `1` on `ρ^(-1/2) v`, for `|v| ≤ 1`. -/
theorem abs_inv_sqrt_cylindricalWeight_mul_endAngularForm_le (q : Puncture) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |(√(cylindricalWeight z))⁻¹ * q.endAngularForm (Complex.equivRealProdCLM.symm z) v| ≤ 1 := by
  set w := Complex.equivRealProdCLM.symm z
  have hn : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have h : |q.endAngularForm w v| ≤ (2 * π * ‖w - q.endCenter‖)⁻¹ := by
    rw [endAngularForm_apply]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_inv, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg pi_pos.le]
    exact mul_le_of_le_one_right (by positivity) hv
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ ‖w - q.endCenter‖ * (2 * π * ‖w - q.endCenter‖)⁻¹ := by
        gcongr
        exact inv_sqrt_cylindricalWeight_le_norm_sub_endCenter q hz
    _ = (2 * π)⁻¹ := by field_simp
    _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [two_le_pi])

/-- The inverse distance `|z - c_q|⁻¹` to the center `c_q` of an end is at most the square root of
the cylindrical weight. -/
theorem inv_norm_sub_endCenter_le_sqrt_cylindricalWeight (q : Puncture) (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z - q.endCenter‖⁻¹ ≤ √(cylindricalWeight z) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (by
    rw [inv_pow]; exact inv_norm_sub_endCenter_sq_le_cylindricalWeight q z))

/-- The cylindrical weight is positive at every point `φ'_q(ζ)` of an end chart, which is not the
center of the end. -/
theorem sqrt_cylindricalWeight_positiveEndChart_pos (q : Puncture) (ζ : ℝ × ℝ) :
    0 < √(cylindricalWeight (positiveEndChart q ζ)) := by
  have hd := norm_pos_iff.2
    (sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  exact Real.sqrt_pos.2 ((inv_pos.2 (pow_pos hd 2)).trans_le
    (inv_norm_sub_endCenter_sq_le_cylindricalWeight q _))

/-- The square root of the cylindrical weight times the conformal scale of the positive end chart is
at least `1`: `ρ^{-1/2} r⁻¹ ≤ 1` at every point `φ'_q(ζ)` of an end chart. -/
theorem inv_sqrt_cylindricalWeight_mul_inv_positiveEndChartScale_le_one (q : Puncture) (ζ : ℝ × ℝ) :
    (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ * (positiveEndChartScale q ζ)⁻¹ ≤ 1 := by
  have hρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
  have h := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight q (positiveEndChart q ζ)
  have hn : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  rw [inv_mul_le_one₀ hρ, positiveEndChartScale_apply, mul_inv]
  refine le_trans (mul_le_of_le_one_left (inv_nonneg.2 hn.le) (inv_le_one_of_one_le₀ ?_)) h
  linarith [Real.two_le_pi]

/-- **The ends of the pair of pants are cylindrical ends.** The positive end charts parametrise
cylindrical ends of the pair of pants with its cylindrical weight. -/
theorem isCylindricalEndChart_positiveEndChart (q : Puncture) :
    IsCylindricalEndChart thricePuncturedSphereReal cylindricalWeight (positiveEndChart q) where
  contDiff := contDiff_positiveEndChart q _
  mem _ hζ := positiveEndChart_mem_thricePuncturedSphereReal hζ
  exists_localInverse ζ _ := by
    obtain ⟨ψ, hψζ, hψ, L, hL, hLe⟩ := exists_localInverse_positiveEndChart q ζ
    have key {c : ℝ} (hc : |c| ≤ (positiveEndChartScale q ζ)⁻¹) :
        |(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ * c| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (inv_sqrt_cylindricalWeight_mul_inv_positiveEndChartScale_le_one q ζ)
    exact ⟨ψ, hψζ, hψ, L, hL, fun e he ↦ ⟨key (hLe e he).1, key (hLe e he).2⟩⟩

/-- **The cylindrical weight on an end chart, from above.** On the part `s ≥ 0` of the positive
end chart `φ'_q`, the cylindrical weight at `φ'_q(ζ)` times the square of the conformal scale of
`φ'_q` at `ζ` is at most `20π²`: there the conformal metric `ρ |dw|²` is at most `20π²` times the
cylindrical metric `ds² + dt²` of the end. -/
theorem cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le (q : Puncture)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    cylindricalWeight (positiveEndChart q ζ) * positiveEndChartScale q ζ ^ 2 ≤ 20 * π ^ 2 := by
  have h := (cylindricalWeight_endChart_mul_det_fderiv_mem_Icc q (z := q.endSign • ζ)
    (by simpa [← mul_assoc] using hζ)).2
  rwa [det_fderiv_endChart, ← positiveEndChart_apply, ← det_fderiv_positiveEndChart,
    ← sq_positiveEndChartScale] at h

/-- **The cylindrical weight under a horizontal translation.** Away from the punctures, at
`|w| ≥ 2`, translating by `c ∈ [0, 1]` changes the cylindrical weight `ρ` of the pair of pants by
at most a factor `8`: `ρ(w + c) ≤ 8 ρ(w)`. -/
theorem cylindricalWeight_add_le {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {v : ℝ × ℝ}
    (hv : 2 ≤ ‖Complex.equivRealProdCLM.symm v‖) :
    cylindricalWeight (v + (c, 0)) ≤ 8 * cylindricalWeight v := by
  set w := Complex.equivRealProdCLM.symm v
  have hw : Complex.equivRealProdCLM.symm (v + (c, 0)) = w + c :=
    TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero v c
  have hc : ‖(c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hc' : ‖(c : ℂ) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- Both distances to the inputs `-c` and `1 - c` are at least `|w| / 2`.
  have h₁ : ‖w‖ / 2 ≤ ‖w + c‖ := by
    have := norm_sub_norm_le w (-(c : ℂ))
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  have h₂ : ‖w‖ / 2 ≤ ‖w + c - 1‖ := by
    have := norm_sub_norm_le w (-((c : ℂ) - 1))
    rw [norm_neg, sub_neg_eq_add, ← add_sub_assoc] at this
    linarith
  have hw₁ : 0 < ‖w + c‖ := by linarith
  have hw₂ : 0 < ‖w + c - 1‖ := by linarith
  have hρ := inv_norm_sub_endCenter_sq_le_cylindricalWeight inf v
  rw [endCenter_inf, sub_zero] at hρ
  rw [cylindricalWeight_apply, hw, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have e₁ : (‖w + c‖ ^ 2)⁻¹ ≤ 4 * (‖w‖ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    nlinarith
  have e₂ : (‖w + c - 1‖ ^ 2)⁻¹ ≤ 4 * (‖w‖ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    nlinarith
  linarith

/-- **The cylindrical weight after a horizontal translation is bounded below.** Away from the
punctures, at `|w| > 1`, translating by `c` with `|c| ≤ 1` keeps `√ρ` at least `(2 |w|)⁻¹`:
`√ρ(w + c) ≥ |w + c|⁻¹` and `|w + c| ≤ |w| + 1 ≤ 2 |w|`. -/
theorem inv_two_mul_norm_le_sqrt_cylindricalWeight_add {c : ℝ} (hc : |c| ≤ 1) {v : ℝ × ℝ}
    (hv : 1 < ‖Complex.equivRealProdCLM.symm v‖) :
    (2 * ‖Complex.equivRealProdCLM.symm v‖)⁻¹ ≤ √(cylindricalWeight (v + (c, 0))) := by
  set w := Complex.equivRealProdCLM.symm v
  have hcn : ‖(c : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hρ := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight inf (v + (c, 0))
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero, endCenter_inf, sub_zero] at hρ
  have h₁ : ‖w + c‖ ≤ 2 * ‖w‖ := by linarith [norm_add_le w (c : ℂ)]
  have h₂ : 0 < ‖w + c‖ := by
    have := norm_sub_norm_le w (-(c : ℂ))
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  exact (inv_anti₀ h₂ h₁).trans hρ

open Filter Topology in
/-- **The cylindrical weight far out.** For every `w`, `|z|² ρ(z + w)` tends to `2` as `z → ∞`, in
complex notation: near `∞` the cylindrical weight `|z|⁻² + |z - 1|⁻²` is about `2 |z|⁻²`, also
after translating by `w`. -/
theorem tendsto_normSq_mul_cylindricalWeight_add (w : ℝ × ℝ) :
    Tendsto (fun z ↦ Complex.normSq (Complex.equivRealProdCLM.symm z) * cylindricalWeight (z + w))
      (cocompact (ℝ × ℝ)) (𝓝 2) := by
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have he : Tendsto e (cocompact (ℝ × ℝ)) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact, ← e.toHomeomorph.map_cocompact]
    exact tendsto_map
  have hinv : Tendsto (fun z ↦ (e z)⁻¹) (cocompact (ℝ × ℝ)) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp he
  have hne : ∀ᶠ z in cocompact (ℝ × ℝ), e z ≠ 0 :=
    he.eventually (Bornology.eventually_ne_cobounded 0)
  -- `|Z|² / |Z + a|² → 1`, since `Z + a = Z (1 + a / Z)`.
  have key (a : ℂ) : Tendsto (fun z ↦ Complex.normSq (e z) * (Complex.normSq (e z + a))⁻¹)
      (cocompact (ℝ × ℝ)) (𝓝 1) := by
    have hc : Continuous fun w : ℂ ↦ Complex.normSq (1 + a * w) :=
      Complex.continuous_normSq.comp (continuous_const.add (continuous_const.mul continuous_id))
    have h := ((hc.tendsto 0).comp hinv).inv₀ (by simp)
    simp only [mul_zero, add_zero, map_one, inv_one] at h
    refine h.congr' (hne.mono fun z hz ↦ ?_)
    have hz' : Complex.normSq (e z) ≠ 0 := by simpa using hz
    simp only [Function.comp_apply]
    rw [show e z + a = e z * (1 + a * (e z)⁻¹) by field_simp, map_mul, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ hz', one_mul]
  have h := (key (e w)).add (key (e w - 1))
  rw [one_add_one_eq_two] at h
  refine h.congr fun z ↦ ?_
  have hzw : Complex.equivRealProdCLM.symm (z + w) = e z + e w := map_add e z w
  rw [cylindricalWeight_apply, hzw, mul_add, add_sub_assoc]

/-- The weighted conformal scale `r √ρ` of the positive end chart `φ'_q` at `ζ` is `2π √(d² ρ)`,
where `d` is the distance from the point `φ'_q(ζ)` to the center `c_q` of the end. -/
theorem positiveEndChartScale_mul_sqrt_cylindricalWeight (q : Puncture) (ζ : ℝ × ℝ) :
    positiveEndChartScale q ζ * √(cylindricalWeight (positiveEndChart q ζ)) =
      2 * π * √(‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 *
        cylindricalWeight (positiveEndChart q ζ)) := by
  rw [positiveEndChartScale_apply, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    mul_assoc]

/-- The quantity `|Z|² ρ(Z)` for the cylindrical weight `ρ(Z) = |Z|⁻² + |Z - 1|⁻²` of the pair of
pants in complex coordinates. Far out it tends to `2`
(`TauCeti.Floer.tendsto_normSqMulCylindricalWeight_cobounded`), and the weighted conformal scale
`r √ρ` of the output end chart is `2π` times its square root
(`TauCeti.Floer.positiveEndChartScale_inf_mul_sqrt_cylindricalWeight`). -/
def normSqMulCylindricalWeight (Z : ℂ) : ℝ := ‖Z‖ ^ 2 * ((‖Z‖ ^ 2)⁻¹ + (‖Z - 1‖ ^ 2)⁻¹)

theorem normSqMulCylindricalWeight_apply (Z : ℂ) :
    normSqMulCylindricalWeight Z = ‖Z‖ ^ 2 * ((‖Z‖ ^ 2)⁻¹ + (‖Z - 1‖ ^ 2)⁻¹) := (rfl)

/-- In terms of the point `z` of the plane, `|Z|² ρ(Z)` is `Complex.normSq Z * ρ(z)`. -/
theorem normSqMulCylindricalWeight_equivRealProdCLM_symm (z : ℝ × ℝ) :
    normSqMulCylindricalWeight (Complex.equivRealProdCLM.symm z) =
      Complex.normSq (Complex.equivRealProdCLM.symm z) * cylindricalWeight z := by
  rw [normSqMulCylindricalWeight_apply, cylindricalWeight_apply, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]

/-- In terms of the point `z` of the plane, `√(|Z|² ρ(Z)) = |Z| √ρ(z)`. -/
theorem sqrt_normSqMulCylindricalWeight_eq (z : ℝ × ℝ) :
    √(normSqMulCylindricalWeight (Complex.equivRealProdCLM.symm z)) =
      ‖Complex.equivRealProdCLM.symm z‖ * √(cylindricalWeight z) := by
  rw [normSqMulCylindricalWeight_equivRealProdCLM_symm, Complex.normSq_eq_norm_sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Away from `0`, `|Z|² ρ(Z) = 1 + |Z|² / |Z - 1|²` is at least `1`. -/
theorem one_le_normSqMulCylindricalWeight {Z : ℂ} (hZ : Z ≠ 0) :
    1 ≤ normSqMulCylindricalWeight Z := by
  rw [normSqMulCylindricalWeight_apply, mul_add,
    mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hZ))]
  exact le_add_of_nonneg_right (by positivity)

open Filter Topology in
/-- Far out, `|Z|² ρ(Z)` tends to `2`: near `∞` the cylindrical weight `|Z|⁻² + |Z - 1|⁻²` is about
`2 |Z|⁻²`. -/
theorem tendsto_normSqMulCylindricalWeight_cobounded :
    Tendsto normSqMulCylindricalWeight (Bornology.cobounded ℂ) (𝓝 2) := by
  have he : Tendsto Complex.equivRealProdCLM (Bornology.cobounded ℂ) (cocompact (ℝ × ℝ)) := by
    rw [Metric.cobounded_eq_cocompact, ← Complex.equivRealProdCLM.toHomeomorph.map_cocompact]
    exact tendsto_map
  have h := (tendsto_normSq_mul_cylindricalWeight_add 0).comp he
  simp only [add_zero, Function.comp_def, ← normSqMulCylindricalWeight_equivRealProdCLM_symm,
    ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

/-- The weighted conformal scale `r √ρ` of the output end chart is `2π √(|Z|² ρ(Z))`, the case
`q = ∞` of `TauCeti.Floer.positiveEndChartScale_mul_sqrt_cylindricalWeight`. -/
theorem positiveEndChartScale_inf_mul_sqrt_cylindricalWeight (ζ : ℝ × ℝ) :
    positiveEndChartScale inf ζ * √(cylindricalWeight (positiveEndChart inf ζ)) =
      2 * π * √(normSqMulCylindricalWeight
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))) := by
  rw [positiveEndChartScale_mul_sqrt_cylindricalWeight, endCenter_inf, sub_zero,
    normSqMulCylindricalWeight_equivRealProdCLM_symm, Complex.normSq_eq_norm_sq]

/-- For `Z ≠ 0`, `|Z|² ρ(Z)` is `1 + |(1 - Z⁻¹)⁻¹|²`, a continuous function of `Z⁻¹` near `0`. -/
theorem normSqMulCylindricalWeight_eq_one_add {Z : ℂ} (hZ : Z ≠ 0) :
    normSqMulCylindricalWeight Z = 1 + ‖(1 - Z⁻¹)⁻¹‖ ^ 2 := by
  rcases eq_or_ne Z 1 with rfl | hZ1
  · simp [normSqMulCylindricalWeight_apply]
  have h1 : (1 - Z⁻¹)⁻¹ = Z / (Z - 1) := by
    field_simp [sub_ne_zero.2 hZ1]
  have hZn : ‖Z‖ ≠ 0 := norm_ne_zero_iff.2 hZ
  rw [normSqMulCylindricalWeight_apply, h1, norm_div, mul_add, mul_inv_cancel₀ (pow_ne_zero 2 hZn),
    div_pow, div_eq_mul_inv]

open Filter Topology in
/-- **Far out, a translation barely changes the cylindrical weight.** For every `v`, the ratio
`√ρ(z) / √ρ(z + v)` of the cylindrical weight tends to `1` as `z → ∞`: in complex notation both
`|z|² ρ(z)` and `|z|² ρ(z + v)` tend to `2`
(`TauCeti.Floer.tendsto_normSq_mul_cylindricalWeight_add`). -/
theorem tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add (v : ℝ × ℝ) :
    Tendsto (fun z ↦ √(cylindricalWeight z) / √(cylindricalWeight (z + v)))
      (cocompact (ℝ × ℝ)) (𝓝 1) := by
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have h0 := tendsto_normSq_mul_cylindricalWeight_add 0
  simp only [add_zero] at h0
  -- Far out `|z|² ρ(z)` is near `2`, so `z ≠ 0`.
  have hne : ∀ᶠ z in cocompact (ℝ × ℝ), e z ≠ 0 :=
    (h0.eventually_ne two_ne_zero).mono fun z hz h ↦ hz (by simp [e, h])
  have h2 : (0 : ℝ) < √2 := by positivity
  have hdiv := ((Real.continuous_sqrt.tendsto 2).comp h0).div
    ((Real.continuous_sqrt.tendsto 2).comp (tendsto_normSq_mul_cylindricalWeight_add v)) h2.ne'
  rw [div_self h2.ne'] at hdiv
  refine hdiv.congr' (hne.mono fun z hz ↦ ?_)
  have hz' : √(Complex.normSq (e z)) ≠ 0 := Real.sqrt_ne_zero'.2 (Complex.normSq_pos.2 hz)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [Real.sqrt_mul (Complex.normSq_nonneg _), Real.sqrt_mul (Complex.normSq_nonneg _),
    mul_div_mul_left _ _ hz']

/-- **The weight on the ends, from above.** On the part `±s ≥ 0` of the end `q`, the squared
distance `|w - c_q|²` to the center of the end is at most `5` times the inverse of the cylindrical
weight. Together with `inv_norm_sub_endCenter_sq_le_cylindricalWeight`, this makes `|w - c_q|²`
and `ρ(w)⁻¹` comparable on the end: both are, up to constants, the inverse of the conformal factor
of the end chart. -/
theorem norm_sub_endCenter_sq_mul_cylindricalWeight_le (q : Puncture) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (h : 0 ≤ (positiveEndCoord q z).1) :
    ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 * cylindricalWeight z ≤ 5 := by
  have hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter :=
    ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  set ζ := positiveEndCoord q z
  -- The point is the end chart at `±ζ`, where the weight times the Jacobian is at most `20π²`.
  have hφ : endChart q (q.endSign • ζ) = z := by
    rw [← positiveEndChart_apply, positiveEndChart_positiveEndCoord q hc]
  have hζ : 0 ≤ q.endSign * (q.endSign • ζ).1 := by
    rwa [Prod.smul_fst, smul_eq_mul, ← mul_assoc, endSign_mul_self, one_mul]
  have h' := (cylindricalWeight_endChart_mul_det_fderiv_mem_Icc q hζ).2
  rw [det_fderiv_endChart, hφ] at h'
  have hπ : 0 < 4 * π ^ 2 := by positivity
  nlinarith

/-- On the part `±s ≥ 0` of the end `q`, the squared distance `|w - c_q|²` to the center of the end
is at most `5 ρ(w)⁻¹` for the cylindrical weight `ρ`: the form of
`norm_sub_endCenter_sq_mul_cylindricalWeight_le` that compares `|w - c_q|²` with the weight `ρ⁻¹`
on the formal adjoint. -/
theorem norm_sub_endCenter_sq_le_mul_inv_cylindricalWeight (q : Puncture) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (h : 0 ≤ (positiveEndCoord q z).1) :
    ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 ≤ 5 * (cylindricalWeight z)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (isWeight_cylindricalWeight.pos z hz)]
  exact norm_sub_endCenter_sq_mul_cylindricalWeight_le q hz h

/-- **The `W^{1,2}` density on the ends, from the weighted density.** On the part `±s ≥ 0` of the
end `q`, the `W^{1,2}` density `‖∂s ζ‖² + ‖∂t ζ‖² + ‖ζ‖²` of `ζ = ξ ∘ φ_q` in the end coordinates
is at most twice the Jacobian of `φ_q` times the weighted density
`ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²` at `φ_q(z)`. -/
theorem norm_fderiv_comp_endChart_sq_add_le (q : Puncture) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hz : 0 ≤ q.endSign * z.1) (hξ : DifferentiableAt ℝ ξ (endChart q z)) :
    ‖fderiv ℝ (ξ ∘ endChart q) z (1, 0)‖ ^ 2 + ‖fderiv ℝ (ξ ∘ endChart q) z (0, 1)‖ ^ 2 +
        ‖ξ (endChart q z)‖ ^ 2 ≤
      2 * ((fderiv ℝ (endChart q) z).det *
        (cylindricalWeight (endChart q z) * ‖ξ (endChart q z)‖ ^ 2 +
          ‖fderiv ℝ ξ (endChart q z) (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ (endChart q z) (0, 1)‖ ^ 2)) := by
  obtain ⟨c, hc⟩ : ∃ c, HasDerivAt q.cylindricalEndLift c (Complex.equivRealProdCLM.symm z) :=
    ⟨_, q.hasDerivAt_cylindricalEndLift _⟩
  have hρ := (cylindricalWeight_endChart_mul_det_fderiv_mem_Icc q hz).1
  rw [endChart_eq_realChart] at hξ hρ ⊢
  have hconf := norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq_le c.re c.im
    (fderiv ℝ ξ (Complex.realChart q.cylindricalEndLift z) (1, 0))
    (fderiv ℝ ξ (Complex.realChart q.cylindricalEndLift z) (0, 1))
  rw [Complex.fderiv_comp_realChart_apply_one_zero hc hξ,
    Complex.fderiv_comp_realChart_apply_zero_one hc hξ]
  rw [Complex.det_fderiv_realChart hc, Complex.normSq_apply] at hρ ⊢
  have hπ : 1 ≤ 4 * π ^ 2 := by nlinarith [two_le_pi]
  nlinarith [sq_nonneg ‖ξ (endChart q z)‖]

/-- **The weighted density, from the `W^{1,2}` density on the ends.** On the part `±s ≥ 0` of the
end `q`, the Jacobian of `φ_q` times the weighted density `ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²` at
`φ_q(z)` is at most `20π²` times the `W^{1,2}` density of `ζ = ξ ∘ φ_q` in the end coordinates. -/
theorem det_fderiv_endChart_mul_le (q : Puncture) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hz : 0 ≤ q.endSign * z.1) (hξ : DifferentiableAt ℝ ξ (endChart q z)) :
    (fderiv ℝ (endChart q) z).det *
        (cylindricalWeight (endChart q z) * ‖ξ (endChart q z)‖ ^ 2 +
          ‖fderiv ℝ ξ (endChart q z) (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ (endChart q z) (0, 1)‖ ^ 2) ≤
      20 * π ^ 2 * (‖fderiv ℝ (ξ ∘ endChart q) z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (ξ ∘ endChart q) z (0, 1)‖ ^ 2 + ‖ξ (endChart q z)‖ ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c, HasDerivAt q.cylindricalEndLift c (Complex.equivRealProdCLM.symm z) :=
    ⟨_, q.hasDerivAt_cylindricalEndLift _⟩
  have hρ := (cylindricalWeight_endChart_mul_det_fderiv_mem_Icc q hz).2
  rw [endChart_eq_realChart] at hξ hρ ⊢
  exact Complex.det_fderiv_realChart_mul_le hc hξ hρ (by nlinarith [two_le_pi])

/-- The change of variables along the end chart, on a band `P × [0, 1)` of the end. -/
private theorem lintegral_image_endChart (q : Puncture) {P : Set ℝ} (hP : MeasurableSet P)
    (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ w in endChart q '' (P ×ˢ Ico 0 1), g w =
      ∫⁻ z in P ×ˢ Ico 0 1, ENNReal.ofReal |(fderiv ℝ (endChart q) z).det| * g (endChart q z) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hP.prod measurableSet_Ico)
    (fun z _ ↦ ((contDiff_endChart q 1).differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_endChart_univ_prod_Ico q 0).mono (prod_mono (subset_univ _) (by norm_num))) g

/-- The change of variables along the positive end chart `φ'_q`, on a band `P × [0, 1)` of the
strip. -/
theorem lintegral_image_positiveEndChart (q : Puncture) {P : Set ℝ} (hP : MeasurableSet P)
    (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ w in positiveEndChart q '' (P ×ˢ Ico 0 1), g w =
      ∫⁻ ζ in P ×ˢ Ico 0 1,
        ENNReal.ofReal |(fderiv ℝ (positiveEndChart q) ζ).det| * g (positiveEndChart q ζ) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hP.prod measurableSet_Ico)
    (fun ζ _ ↦ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero
      ζ).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_positiveEndChart q 0).mono (prod_mono (subset_univ _) (by norm_num))) g

/-- **The `W^{1,2}` energy on a band of an end, from the weighted energy.** For a band
`P × [0, 1)` of the part `±s ≥ 0` of the end `q` and a `ξ` differentiable on the image of the
band, the `W^{1,2}` energy of `ζ = ξ ∘ φ_q` over the band is at most twice the weighted energy
`∫ (ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²)` of `ξ` over the image of the band. -/
theorem lintegral_comp_endChart_le (q : Puncture) {P : Set ℝ} (hP : MeasurableSet P)
    (hP0 : ∀ s ∈ P, 0 ≤ q.endSign * s) {ξ : ℝ × ℝ → V}
    (hξ : ∀ z ∈ P ×ˢ Ico 0 1, DifferentiableAt ℝ ξ (endChart q z)) :
    ∫⁻ z in P ×ˢ Ico 0 1, ENNReal.ofReal (‖fderiv ℝ (ξ ∘ endChart q) z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (ξ ∘ endChart q) z (0, 1)‖ ^ 2 + ‖ξ (endChart q z)‖ ^ 2) ≤
      2 * ∫⁻ w in endChart q '' (P ×ˢ Ico 0 1), ENNReal.ofReal (cylindricalWeight w * ‖ξ w‖ ^ 2 +
        ‖fderiv ℝ ξ w (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ w (0, 1)‖ ^ 2) := by
  rw [lintegral_image_endChart q hP, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_mono' (hP.prod measurableSet_Ico) fun z hz ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), abs_of_pos (det_fderiv_endChart_pos q z)]
  exact ENNReal.ofReal_le_ofReal (norm_fderiv_comp_endChart_sq_add_le q (hP0 z.1 hz.1) (hξ z hz))

/-- **The weighted energy on the image of a band of an end, from the `W^{1,2}` energy.** For a
band `P × [0, 1)` of the part `±s ≥ 0` of the end `q` and a `ξ` differentiable on the image of
the band, the weighted energy `∫ (ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²)` of `ξ` over the image of the band
is at most `20π²` times the `W^{1,2}` energy of `ζ = ξ ∘ φ_q` over the band. -/
theorem lintegral_image_endChart_le (q : Puncture) {P : Set ℝ} (hP : MeasurableSet P)
    (hP0 : ∀ s ∈ P, 0 ≤ q.endSign * s) {ξ : ℝ × ℝ → V}
    (hξ : ∀ z ∈ P ×ˢ Ico 0 1, DifferentiableAt ℝ ξ (endChart q z)) :
    ∫⁻ w in endChart q '' (P ×ˢ Ico 0 1), ENNReal.ofReal (cylindricalWeight w * ‖ξ w‖ ^ 2 +
        ‖fderiv ℝ ξ w (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ w (0, 1)‖ ^ 2) ≤
      ENNReal.ofReal (20 * π ^ 2) * ∫⁻ z in P ×ˢ Ico 0 1,
        ENNReal.ofReal (‖fderiv ℝ (ξ ∘ endChart q) z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (ξ ∘ endChart q) z (0, 1)‖ ^ 2 + ‖ξ (endChart q z)‖ ^ 2) := by
  rw [lintegral_image_endChart q hP, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hP.prod measurableSet_Ico) fun z hz ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (det_fderiv_endChart_pos q z)]
  exact ENNReal.ofReal_le_ofReal (det_fderiv_endChart_mul_le q (hP0 z.1 hz.1) (hξ z hz))

/-- The positive end chart at `ζ` with `ζ.1 ≥ 0` is the end chart at the reflected point `±ζ`,
which lies on the part `±s ≥ 0` of the end; the two charts have the same Jacobian there, and the
derivatives of `ξ` read in them have the same norms. -/
private theorem positiveEndChart_eq_endChart_reflect (q : Puncture) (ξ : ℝ × ℝ → V) (ζ : ℝ × ℝ)
    (hζ : 0 ≤ ζ.1) :
    positiveEndChart q ζ = endChart q (q.endSign • ζ) ∧ 0 ≤ q.endSign * (q.endSign • ζ).1 ∧
      (fderiv ℝ (positiveEndChart q) ζ).det = (fderiv ℝ (endChart q) (q.endSign • ζ)).det ∧
      ∀ v : ℝ × ℝ, ‖fderiv ℝ (ξ ∘ endChart q) (q.endSign • ζ) v‖ =
        ‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ v‖ := by
  have hφ : positiveEndChart q ζ = endChart q (q.endSign • ζ) := positiveEndChart_apply q ζ
  refine ⟨hφ, ?_, ?_, fun v ↦ ?_⟩
  · rwa [Prod.smul_fst, smul_eq_mul, ← mul_assoc, endSign_mul_self, one_mul]
  · rw [det_fderiv_positiveEndChart, det_fderiv_endChart, hφ]
  · rw [fderiv_comp_endChart]
    simp [smul_smul, norm_smul, abs_endSign]

/-- **The weighted density, from the `W^{1,2}` density in the positive end chart.** On the part
`s ≥ 0` of the positive end chart `φ'_q`, the Jacobian of `φ'_q` times the weighted density
`ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²` at `φ'_q(ζ)` is at most `20π²` times the `W^{1,2}` density of
`ξ ∘ φ'_q` at `ζ`. -/
theorem det_fderiv_positiveEndChart_mul_le (q : Puncture) {ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) (hξ : DifferentiableAt ℝ ξ (positiveEndChart q ζ)) :
    (fderiv ℝ (positiveEndChart q) ζ).det *
        (cylindricalWeight (positiveEndChart q ζ) * ‖ξ (positiveEndChart q ζ)‖ ^ 2 +
          ‖fderiv ℝ ξ (positiveEndChart q ζ) (1, 0)‖ ^ 2 +
          ‖fderiv ℝ ξ (positiveEndChart q ζ) (0, 1)‖ ^ 2) ≤
      20 * π ^ 2 * (‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (0, 1)‖ ^ 2 + ‖ξ (positiveEndChart q ζ)‖ ^ 2) := by
  obtain ⟨hφ, hz, hdet, hd⟩ := positiveEndChart_eq_endChart_reflect q ξ ζ hζ
  have h := det_fderiv_endChart_mul_le q hz (hφ ▸ hξ)
  rwa [hd, hd, ← hdet, ← hφ] at h

/-- **The weighted energy on the image of a band of the positive end chart, from the `W^{1,2}`
energy.** For a band `P × [0, 1)` of the part `s ≥ 0` of the positive end chart `φ'_q` and a `ξ`
differentiable on the image of the band, the weighted energy `∫ (ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²)` of `ξ`
over the image of the band is at most `20π²` times the `W^{1,2}` energy of `ξ ∘ φ'_q` over the
band. -/
theorem lintegral_image_positiveEndChart_le (q : Puncture) {P : Set ℝ} (hP : MeasurableSet P)
    (hP0 : ∀ s ∈ P, 0 ≤ s) {ξ : ℝ × ℝ → V}
    (hξ : ∀ ζ ∈ P ×ˢ Ico 0 1, DifferentiableAt ℝ ξ (positiveEndChart q ζ)) :
    ∫⁻ w in positiveEndChart q '' (P ×ˢ Ico 0 1),
        ENNReal.ofReal (cylindricalWeight w * ‖ξ w‖ ^ 2 + ‖fderiv ℝ ξ w (1, 0)‖ ^ 2 +
          ‖fderiv ℝ ξ w (0, 1)‖ ^ 2) ≤
      ENNReal.ofReal (20 * π ^ 2) * ∫⁻ ζ in P ×ˢ Ico 0 1,
        ENNReal.ofReal (‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (0, 1)‖ ^ 2 + ‖ξ (positiveEndChart q ζ)‖ ^ 2) := by
  rw [lintegral_image_positiveEndChart q hP, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hP.prod measurableSet_Ico) fun ζ hζ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (det_fderiv_positiveEndChart_pos q ζ)]
  exact ENNReal.ofReal_le_ofReal (det_fderiv_positiveEndChart_mul_le q (hP0 ζ.1 hζ.1) (hξ ζ hζ))

/-- **The `W^{1,2}` density in the positive end chart, from the weighted density.** On the part
`s ≥ 0` of the positive end chart `φ'_q`, the `W^{1,2}` density of `ξ ∘ φ'_q` at `ζ` is at most
twice the Jacobian of `φ'_q` times the weighted density `ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²` at
`φ'_q(ζ)`. -/
theorem norm_fderiv_comp_positiveEndChart_sq_add_le (q : Puncture) {ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) (hξ : DifferentiableAt ℝ ξ (positiveEndChart q ζ)) :
    ‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (0, 1)‖ ^ 2 + ‖ξ (positiveEndChart q ζ)‖ ^ 2 ≤
      2 * ((fderiv ℝ (positiveEndChart q) ζ).det *
        (cylindricalWeight (positiveEndChart q ζ) * ‖ξ (positiveEndChart q ζ)‖ ^ 2 +
          ‖fderiv ℝ ξ (positiveEndChart q ζ) (1, 0)‖ ^ 2 +
          ‖fderiv ℝ ξ (positiveEndChart q ζ) (0, 1)‖ ^ 2)) := by
  obtain ⟨hφ, hz, hdet, hd⟩ := positiveEndChart_eq_endChart_reflect q ξ ζ hζ
  have h := norm_fderiv_comp_endChart_sq_add_le q hz (hφ ▸ hξ)
  rwa [hd, hd, ← hdet, ← hφ] at h

/-- **The `W^{1,2}` energy on a band of the positive end chart, from the weighted energy.** For a
band `P × [0, 1)` of the part `s ≥ 0` of the positive end chart `φ'_q` and a `ξ` differentiable on
the image of the band, the `W^{1,2}` energy of `ξ ∘ φ'_q` over the band is at most twice the
weighted energy `∫ (ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²)` of `ξ` over the image of the band. -/
theorem lintegral_comp_positiveEndChart_le (q : Puncture) {P : Set ℝ} (hP : MeasurableSet P)
    (hP0 : ∀ s ∈ P, 0 ≤ s) {ξ : ℝ × ℝ → V}
    (hξ : ∀ ζ ∈ P ×ˢ Ico 0 1, DifferentiableAt ℝ ξ (positiveEndChart q ζ)) :
    ∫⁻ ζ in P ×ˢ Ico 0 1, ENNReal.ofReal (‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (ξ ∘ positiveEndChart q) ζ (0, 1)‖ ^ 2 + ‖ξ (positiveEndChart q ζ)‖ ^ 2) ≤
      2 * ∫⁻ w in positiveEndChart q '' (P ×ˢ Ico 0 1),
        ENNReal.ofReal (cylindricalWeight w * ‖ξ w‖ ^ 2 + ‖fderiv ℝ ξ w (1, 0)‖ ^ 2 +
          ‖fderiv ℝ ξ w (0, 1)‖ ^ 2) := by
  rw [lintegral_image_positiveEndChart q hP, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_mono' (hP.prod measurableSet_Ico) fun ζ hζ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), abs_of_pos (det_fderiv_positiveEndChart_pos q ζ)]
  exact ENNReal.ofReal_le_ofReal
    (norm_fderiv_comp_positiveEndChart_sq_add_le q (hP0 ζ.1 hζ.1) (hξ ζ hζ))

/-- A function continuous on `S = ℂ ∖ {0, 1}` and bounded far out on every end, on the images
`φ'_q((T, ∞) × [0, 1))` of the positive end charts, is essentially bounded on `S`: on the compact
truncation `S_T` it is bounded by continuity, and the end images cover the rest of `S`. -/
theorem memLp_top_of_continuousOn_of_norm_positiveEndChart_le {E : Type*}
    [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : ContinuousOn f thricePuncturedSphereReal)
    {T M : ℝ}
    (hM : ∀ q (ζ : ℝ × ℝ), T < ζ.1 → ζ.2 ∈ Ico (0 : ℝ) 1 → ‖f (positiveEndChart q ζ)‖ ≤ M) :
    MemLp f ∞ (volume.restrict thricePuncturedSphereReal) := by
  obtain ⟨A, hA⟩ := (isCompact_preimage_truncation T).exists_bound_of_continuousOn
    (hf.mono (preimage_truncation_subset_thricePuncturedSphereReal T))
  refine memLp_top_of_bound
    (hf.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet) (max A M) ?_
  filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet] with z hz
  rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart T hz with hzT | hzT
  · exact (hA z hzT).trans (le_max_left _ _)
  obtain ⟨q, ζ, ⟨hζ1, hζ2⟩, rfl⟩ := mem_iUnion.1 hzT
  exact (hM q ζ hζ1 hζ2).trans (le_max_right _ _)

end TauCeti.Floer
