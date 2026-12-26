/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.OfAeMem
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Analysis.Complex.RealChart.Mul
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.EquivRealProd

/-!
# The pre-glued composition in the cylindrical metric of the plumbed sphere

Composing two pair-of-pants products glues a pair of pants `u'` on `S' = ℂ ∖ {0, 1}` into the
input `q` of a pair of pants `u` on `S`, through an orbit `x`. Gluing starts from the pre-glued
composition `w_R = preglueComposition q x u u' R` (`TauCeti.Floer.preglueComposition`), a map on
the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}` of neck length `2R`, where
`ψ(w) = c_q + f w` is the plumbing map and `f` its factor, of norm `e^{-4πR} / 4`. That sphere is
the sphere with the three moving input ends centered at `c_q`, `ψ(1)` and the center `c_r` of the
other input `r` (`TauCeti.Floer.plumbedPerturbation_update_zero_eq_puncturedSpherePerturbation`),
and it carries the cylindrical weight of spheres with moving input ends,
`ρ_R(w) = |w - c_q|⁻² + |w - ψ(1)|⁻² + |w - c_r|⁻² + (1 + |w|²)⁻¹`
(`TauCeti.Floer.movingEndsWeight`), a weight of bounded geometry
(`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`). The Newton
iteration that corrects `w_R` to a solution in this metric
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`) needs a small
defect and a bounded `t`-derivative, uniformly in `R`. This file proves both.

**The weight.** The weight dominates the cylindrical weights of the two pairs of pants, and is
comparable to them on the two parts of the plumbed sphere; on the neck it is comparable to the flat
metric of the end chart.

* On the receiving pair of pants it is at least the cylindrical weight `ρ` of `S`, the sum of the
  terms of `c_q` and `c_r`, which are `0` and `1` in some order
  (`TauCeti.Floer.cylindricalWeight_le_movingEndsWeight_plumbingMap`), and up to the height `2R` of
  the end `q` it is at most `6 ρ`
  (`TauCeti.Floer.movingEndsWeight_plumbingMap_le_mul_cylindricalWeight`).
* On the inserted pair of pants, at `z = ψ(w)`, the terms of `c_q` and `ψ(1)` are `|f|⁻²` times
  the cylindrical weight of `S'` at `w`, so `ρ(w) ≤ |f|² ρ_R(z)`
  (`TauCeti.Floer.cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight`), and on
  the part `s ≥ 0` of the end `q`, `ρ_R(z) ≤ 3 |f|⁻² ρ(w)`
  (`TauCeti.Floer.movingEndsWeight_le_mul_cylindricalWeight_realChart_sub_endCenter_div`).
* In the end chart `φ'_q` of `q`, of conformal scale `λ = 2π |w - c_q|`, the term of `c_q` alone
  gives `λ √ρ_R ≥ 2π` everywhere
  (`TauCeti.Floer.two_mul_pi_le_positiveEndChartScale_mul_sqrt_movingEndsWeight`). On the part
  `0 ≤ s ≤ 2R` of the end, `|f| ≤ |w - c_q| / 2`, so the point `ψ(1)` deep inside the end is at
  distance at least `|w - c_q| / 2`, and `ρ_R λ² ≤ 25π²`
  (`TauCeti.Floer.movingEndsWeight_positiveEndChart_mul_sq_positiveEndChartScale_le`).

**The defect** (`TauCeti.SymplecticForm.`
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueComposition_le`). For every
exponent `p`, `ρ_R^(-1/2) F_R(w_R)` lies in `Lᵖ(ℂ ∖ {0, 1, ψ(1)}, ρ_R ds dt)` with norm at most
`C' e^{-κ R}`. Almost everywhere `F_R(w_R)` is `λ⁻¹ 1_N Φ_R` read in the band coordinates of the
end `q` (`TauCeti.SymplecticForm.floerOperator_preglueComposition_ae_eq_inv_smul_indicator`), for
the neck `N = [R - 1, R + 1] × [0, 1]` and the scaled end error `Φ_R`, which is at most
`C e^{-κ R}` on `N` (`TauCeti.SymplecticForm.`
`exists_eventually_continuousOn_and_norm_scaledEndError_preglueComposition_le`). The neck lies in
the part `0 ≤ s ≤ 2R` of the end, so the bounds on `λ √ρ_R` and `ρ_R λ²` there and the change of
variables along the end chart as a band chart of the plumbed sphere
(`TauCeti.ConformalBandChart.`
`memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck`) give the bound.

**The `t`-derivative** (`TauCeti.Floer.`
`exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le`). If the
derivatives of `u` and `u'` in the cylindrical metric of the pair of pants are bounded, then
`ρ_R^(-1/2) ∂t w_R` is bounded on the plumbed sphere independently of `R`.

* Below the neck, `s_q < R - 1`, `w_R` is `u` near the point, and `ρ_R ≥ ρ`.
* Beyond the neck, `s_q > R + 1`, `w_R` is `u' ∘ ψ⁻¹` near the point
  (`TauCeti.Floer.preglueComposition_eventuallyEq_comp_realChart`). The derivative of `ψ⁻¹` has
  norm comparable to `|f|⁻¹`, which `ρ(w) ≤ |f|² ρ_R(z)` compensates.
* On the neck, read in the end chart, `w_R` is the pre-glued map of the ends `u ∘ φ'_q` and
  `u' ∘ φ_∞`, which converge to `x` in `C¹`, and `λ √ρ_R ≥ 2π` converts its derivative bound
  (`TauCeti.Floer.norm_fderiv_preglue_le`) back to the metric.

The iteration on the plumbed spheres themselves, whose domains move with `R`, is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Gluing`; the third input of the
iteration, right inverses of the linearized operators bounded uniformly in `R`, is proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Linearization`.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueComposition_le`: the
  defect of the pre-glued composition is `O(e^{-κ R})` in `Lᵖ` of the metric of the plumbed sphere.
* `TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le`:
  its `t`-derivative in that metric is bounded uniformly in `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q r : Puncture}

namespace Floer

/-! ### The weight of the plumbed sphere -/

/-- **On the receiving pair of pants the weight of the plumbed sphere is at least that of the pair
of pants.** For distinct inputs `q` and `r`, the cylindrical weight of the sphere with moving input
ends centered at `c_q`, `ψ(1)` and `c_r` is at least the cylindrical weight of `ℂ ∖ {0, 1}`, whose
two terms are those of `c_q` and `c_r`. -/
theorem cylindricalWeight_le_movingEndsWeight_plumbingMap (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) (L : ℝ) (z : ℝ × ℝ) :
    cylindricalWeight z ≤ movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z := by
  rw [cylindricalWeight_apply, movingEndsWeight_apply, Fin.sum_univ_three,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set w := Complex.equivRealProdCLM.symm z
  have hψ : 0 ≤ (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ := by positivity
  have h₁ : 0 ≤ (1 + ‖w‖ ^ 2)⁻¹ := by positivity
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [endCenter_zero, endCenter_one, sub_zero]
    linarith
  · simp only [endCenter_zero, endCenter_one, sub_zero]
    linarith

/-- **On the inserted pair of pants the weight of the plumbed sphere controls that of the pair of
pants.** At `z = ψ(w)`, for the plumbing map `ψ(w) = c_q + f w` of neck length `L`, the terms of
`c_q` and `ψ(1)` in the cylindrical weight `ρ_L` of the plumbed sphere are `|f|⁻²` times the
cylindrical weight `ρ` of `ℂ ∖ {0, 1}` at `w`, so `ρ(w) ≤ |f|² ρ_L(z)`. -/
theorem cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight (q : Puncture)
    (L : ℝ) (r : Puncture) (z : ℝ × ℝ) :
    cylindricalWeight (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z) ≤
      ‖q.plumbingFactor L‖ ^ 2 *
        movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z := by
  rw [cylindricalWeight_apply, equivRealProdCLM_symm_realChart, movingEndsWeight_apply,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set w := Complex.equivRealProdCLM.symm z
  set f := q.plumbingFactor L
  have hf : f ≠ 0 := q.plumbingFactor_ne_zero L
  -- The second input of the inserted pair of pants sits at `ψ(1) = c_q + f`.
  have h1 : (w - q.endCenter) / f - 1 = (w - q.plumbingMap L 1) / f := by
    rw [plumbingMap_apply, mul_one]
    field_simp
    ring
  rw [h1]
  simp only [Complex.normSq_eq_norm_sq, norm_div, div_pow, inv_div]
  have hr : 0 ≤ (‖w - r.endCenter‖ ^ 2)⁻¹ := by positivity
  have h₁ : 0 ≤ (1 + ‖w‖ ^ 2)⁻¹ := by positivity
  calc ‖f‖ ^ 2 / ‖w - q.endCenter‖ ^ 2 + ‖f‖ ^ 2 / ‖w - q.plumbingMap L 1‖ ^ 2 =
        ‖f‖ ^ 2 * ((‖w - q.endCenter‖ ^ 2)⁻¹ + (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The weight of the plumbed sphere in the end chart of `q`, from below.** At every point
`φ'_q(ζ)` of the end `q`, the conformal scale `λ = 2π |w - c_q|` of the end chart and the
cylindrical weight `ρ_L` of the plumbed sphere satisfy `λ √ρ_L ≥ 2π`, since `ρ_L ≥ |w - c_q|⁻²`. -/
theorem two_mul_pi_le_positiveEndChartScale_mul_sqrt_movingEndsWeight (q : Puncture) (L : ℝ)
    (r : Puncture) (ζ : ℝ × ℝ) :
    2 * π ≤ positiveEndChartScale q ζ * √(movingEndsWeight
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] (positiveEndChart q ζ)) := by
  set ρ := movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] (positiveEndChart q ζ)
  have hρ : 0 < √ρ := Real.sqrt_pos.2 (movingEndsWeight_pos _ _)
  have h := inv_sqrt_movingEndsWeight_le_norm_sub (c := ![q.endCenter, q.plumbingMap L 1,
    r.endCenter]) 0 (z := positiveEndChart q ζ)
    (by simpa using equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)
  simp only [Matrix.cons_val_zero] at h
  have h1 : 1 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ * √ρ := by
    have := mul_le_mul_of_nonneg_right h hρ.le
    rwa [inv_mul_cancel₀ hρ.ne'] at this
  rw [positiveEndChartScale_apply, mul_assoc]
  nlinarith [Real.pi_pos]

/-- The distances on the part `0 ≤ s ≤ L` of the input end `q` of the plumbed sphere of neck
length `L`: the distance `d = |w - c_q| = e^{-2πs} / 2` is positive and at most `1 / 2`; the point
`ψ(1)` is at distance `|f| = e^{-2πL} / 4 ≤ d / 2` from `c_q`, hence at distance at least `d / 2`
from `w`; and `c_r`, at distance `1` from `c_q`, is at distance at least `1 / 2` from `w`. -/
private theorem pos_and_le_and_le_norm_sub_plumbingMap_and_le_norm_sub_endCenter (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) {L : ℝ} {ζ : ℝ × ℝ} (h₀ : 0 ≤ ζ.1) (hL : ζ.1 ≤ L) :
    0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ∧
      ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ≤ 1 / 2 ∧
      ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ / 2 ≤
        ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.plumbingMap L 1‖ ∧
      1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - r.endCenter‖ := by
  have hd : ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ =
      Real.exp (-(2 * π * ζ.1)) / 2 := by
    rw [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter_of_ne_inf hq, endRadius_def,
      norm_endScale hq]
    ring
  set w := Complex.equivRealProdCLM.symm (positiveEndChart q ζ)
  have hd₂ : ‖w - q.endCenter‖ ≤ 1 / 2 := by
    rw [hd]
    have : Real.exp (-(2 * π * ζ.1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  have hf : ‖q.plumbingFactor L‖ ≤ ‖w - q.endCenter‖ / 2 := by
    rw [norm_plumbingFactor_of_ne_inf hq, hd]
    have : Real.exp (-(2 * π * L)) ≤ Real.exp (-(2 * π * ζ.1)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith
  refine ⟨by rw [hd]; positivity, hd₂, ?_, by linarith [one_sub_norm_sub_endCenter_le hq hr hrq w]⟩
  have h := norm_sub_norm_le (w - q.endCenter) (q.plumbingMap L 1 - q.endCenter)
  rw [sub_sub_sub_cancel_right, plumbingMap_one_sub_endCenter] at h
  linarith

/-- **The weight of the plumbed sphere in the end chart of `q`, from above.** On the part
`0 ≤ s ≤ L` of the input end `q`, the cylindrical weight `ρ_L` of the plumbed sphere of neck length
`L` and the conformal scale `λ` of the end chart satisfy `ρ_L λ² ≤ 25π²`. There the distance
`d = |w - c_q| = e^{-2πs} / 2` is at most `1 / 2`, the point `ψ(1)` is at distance
`|f| = e^{-2πL} / 4 ≤ d / 2` from `c_q`, hence at distance at least `d / 2` from `w`, and `c_r` is
at distance at least `1 / 2` from `w`, so `ρ_L d² ≤ 1 + 4 + 1 + 1 / 4`. -/
theorem movingEndsWeight_positiveEndChart_mul_sq_positiveEndChartScale_le (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) {L : ℝ} {ζ : ℝ × ℝ} (h₀ : 0 ≤ ζ.1) (hL : ζ.1 ≤ L) :
    movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] (positiveEndChart q ζ) *
      positiveEndChartScale q ζ ^ 2 ≤ 25 * π ^ 2 := by
  obtain ⟨hd₀, hd₂, hψ, hr'⟩ :=
    pos_and_le_and_le_norm_sub_plumbingMap_and_le_norm_sub_endCenter hq hrq hr h₀ hL
  rw [movingEndsWeight_apply, Fin.sum_univ_three, positiveEndChartScale_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set w := Complex.equivRealProdCLM.symm (positiveEndChart q ζ)
  set d := ‖w - q.endCenter‖
  have t₁ : (d ^ 2)⁻¹ * d ^ 2 = 1 := inv_mul_cancel₀ (pow_pos hd₀ 2).ne'
  have t₂ : (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ * d ^ 2 ≤ 4 := by
    rw [inv_mul_le_iff₀ (pow_pos (by linarith) 2)]
    nlinarith
  have t₃ : (‖w - r.endCenter‖ ^ 2)⁻¹ * d ^ 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ (pow_pos (by linarith) 2)]
    nlinarith
  have t₄ : (1 + ‖w‖ ^ 2)⁻¹ * d ^ 2 ≤ 1 / 4 :=
    calc (1 + ‖w‖ ^ 2)⁻¹ * d ^ 2 ≤ 1 * d ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg w]))
            (sq_nonneg d)
      _ ≤ 1 / 4 := by nlinarith
  calc ((d ^ 2)⁻¹ + (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ + (‖w - r.endCenter‖ ^ 2)⁻¹ +
        (1 + ‖w‖ ^ 2)⁻¹) * (2 * π * d) ^ 2 =
        4 * π ^ 2 * ((d ^ 2)⁻¹ * d ^ 2 + (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ * d ^ 2 +
          (‖w - r.endCenter‖ ^ 2)⁻¹ * d ^ 2 + (1 + ‖w‖ ^ 2)⁻¹ * d ^ 2) := by ring
    _ ≤ 4 * π ^ 2 * (1 + 4 + 1 + 1 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 25 * π ^ 2 := by ring

/-- The distance of a point from the center of an input end `q`, in terms of its height `s` on that
end: `e^{-2πs} / 2`. -/
private theorem norm_equivRealProdCLM_symm_sub_endCenter_eq (hq : q ≠ inf) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ =
      Real.exp (-(2 * π * (positiveEndCoord q z).1)) / 2 := by
  have h := norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter_of_ne_inf hq
    (endBandCoord q z)
  rw [positiveEndChart_endBandCoord q hz, endBandCoord_apply, endRadius_def, norm_endScale hq] at h
  rw [h]
  ring

/-- **On the receiving pair of pants the weight of the plumbed sphere is comparable to that of the
pair of pants.** At a point of `ℂ ∖ {0, 1}` whose height on the input end `q` is at most the neck
length `L`, the cylindrical weight `ρ_L` of the plumbed sphere is at most `6` times that of
`ℂ ∖ {0, 1}`: the point `ψ(1)`, at distance `e^{-2πL} / 4` from `c_q`, is at least half as far from
the point as `c_q` is, and `(1 + |w|²)⁻¹ ≤ |w|⁻²`. The converse comparison is
`TauCeti.Floer.cylindricalWeight_le_movingEndsWeight_plumbingMap`. -/
theorem movingEndsWeight_plumbingMap_le_mul_cylindricalWeight (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {L : ℝ} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : (positiveEndCoord q z).1 ≤ L) :
    movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z ≤
      6 * cylindricalWeight z := by
  obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
  have hzq := ne_endCenter ⟨h₀, h₁⟩ q
  have hd := norm_equivRealProdCLM_symm_sub_endCenter_eq hq hzq
  rw [cylindricalWeight_apply, movingEndsWeight_apply, Fin.sum_univ_three,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set w := Complex.equivRealProdCLM.symm z
  have _ : 0 < ‖w‖ := norm_pos_iff.2 h₀
  have _ : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h₁)
  have hwq : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 hzq)
  -- The second input of the inserted pair of pants is close to `c_q`.
  have hψ : (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ ≤ 4 * (‖w - q.endCenter‖ ^ 2)⁻¹ := by
    have hf : ‖q.plumbingFactor L‖ ≤ ‖w - q.endCenter‖ / 2 := by
      rw [norm_plumbingFactor_of_ne_inf hq, hd]
      have := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos] :
        -(2 * π * L) ≤ -(2 * π * (positiveEndCoord q z).1))
      linarith
    have h := norm_sub_norm_le (w - q.endCenter) (q.plumbingMap L 1 - q.endCenter)
    rw [sub_sub_sub_cancel_right, plumbingMap_one_sub_endCenter] at h
    rw [← inv_inv (4 : ℝ), ← mul_inv]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have h₂ : (1 + ‖w‖ ^ 2)⁻¹ ≤ (‖w‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have h₃ : 0 < (‖w‖ ^ 2)⁻¹ := by positivity
  have h₄ : 0 < (‖w - 1‖ ^ 2)⁻¹ := by positivity
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [endCenter_zero, endCenter_one, sub_zero] at hψ ⊢ <;> linarith

/-- **On the inserted pair of pants the weight of the plumbed sphere is comparable to that of the
pair of pants.** At a point `z ≠ c_q` whose height on the input end `q` is nonnegative, the
cylindrical weight `ρ_L` of the plumbed sphere is at most `3 |f|⁻²` times the cylindrical weight of
`ℂ ∖ {0, 1}` at `ψ⁻¹(z)`, for the plumbing map `ψ(w) = c_q + f w` of neck length `L`: the terms of
`c_q` and `ψ(1)` agree, and the two others are bounded there while the term of `c_q` is at
least `4`. The converse comparison is
`TauCeti.Floer.cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight`. -/
theorem movingEndsWeight_le_mul_cylindricalWeight_realChart_sub_endCenter_div (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (L : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) (h : 0 ≤ (positiveEndCoord q z).1) :
    movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z ≤
      3 * ((‖q.plumbingFactor L‖ ^ 2)⁻¹ *
        cylindricalWeight (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z)) := by
  have hd := norm_equivRealProdCLM_symm_sub_endCenter_eq hq hz
  rw [cylindricalWeight_apply, equivRealProdCLM_symm_realChart, movingEndsWeight_apply,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set w := Complex.equivRealProdCLM.symm z
  set f := q.plumbingFactor L
  have hf : f ≠ 0 := q.plumbingFactor_ne_zero L
  -- The terms of `c_q` and `ψ(1)` are the two terms of the cylindrical weight at `ψ⁻¹(z)`.
  have h1 : (w - q.endCenter) / f - 1 = (w - q.plumbingMap L 1) / f := by
    rw [plumbingMap_apply, mul_one]
    field_simp
    ring
  have hf' : (‖f‖ ^ 2)⁻¹ * ‖f‖ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hcyl : (‖f‖ ^ 2)⁻¹ * ((Complex.normSq ((w - q.endCenter) / f))⁻¹ +
      (Complex.normSq ((w - q.endCenter) / f - 1))⁻¹) =
        (‖w - q.endCenter‖ ^ 2)⁻¹ + (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ := by
    rw [h1]
    simp only [Complex.normSq_eq_norm_sq, norm_div, div_pow, inv_div]
    linear_combination ((‖w - q.endCenter‖ ^ 2)⁻¹ + (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹) * hf'
  rw [hcyl]
  have hwq : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hd₂ : ‖w - q.endCenter‖ ≤ 1 / 2 := by
    rw [hd]
    linarith [Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos] :
      -(2 * π * (positiveEndCoord q z).1) ≤ 0)]
  have hr' : 1 / 2 ≤ ‖w - r.endCenter‖ := by linarith [one_sub_norm_sub_endCenter_le hq hr hrq w]
  have h₁ : 4 ≤ (‖w - q.endCenter‖ ^ 2)⁻¹ := by
    rw [← inv_inv (4 : ℝ)]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have h₂ : (‖w - r.endCenter‖ ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_inv (4 : ℝ)]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have h₃ : (1 + ‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg w])
  have h₄ : 0 ≤ (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ := by positivity
  linarith

/-! ### The `t`-derivative of the pre-glued composition -/

/-- Below the neck, `s_q < R - 1`, the pre-glued composition is `u` near the point, and the weight
of the plumbed sphere is at least that of `ℂ ∖ {0, 1}`; so its derivative in the metric of the
plumbed sphere is at most that of `u` in the metric of the pair of pants. -/
private theorem norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le_of_lt (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) {x : ℝ → V} {u u' : ℝ × ℝ → V} {B R : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i)
    (h : (q.endCoord (Complex.equivRealProdCLM.symm z)).re < R - 1) :
    ‖(√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
      fderiv ℝ (preglueComposition q x u u' R) z (0, 1)‖ ≤ B := by
  have hzS : z ∈ thricePuncturedSphereReal :=
    ((setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr (2 * R)).subset
      (by rwa [mem_ofPred_eq, Puncture.plumbedCenters_def])).1
  rw [(preglueComposition_eventuallyEq_of_lt (by simpa using hz 0)
    (by rwa [fst_positiveEndCoord, endSign_eq_one hq, one_mul])).fderiv_eq]
  have hinv := inv_anti₀ (Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z hzS))
    (Real.sqrt_le_sqrt (cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr (2 * R) z))
  have hB := huB z hzS
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at hB ⊢
  exact (mul_le_mul hinv ((le_opNorm _ _).trans_eq (by simp)) (norm_nonneg _)
    (inv_nonneg.2 (Real.sqrt_nonneg _))).trans hB

/-- Beyond the neck, `s_q > R + 1`, the pre-glued composition is `u' ∘ ψ⁻¹` near the point. The
derivative of `ψ⁻¹` is at most `|f|⁻¹ K`, for the plumbing factor `f` and the constant `K` of the
real coordinates, and the weight `ρ_R` of the plumbed sphere at `z` is at least `|f|⁻²` times the
weight `ρ` of `ℂ ∖ {0, 1}` at `ψ⁻¹(z)`; so the derivative of the pre-glued composition in the
metric of the plumbed sphere is at most `K` times that of `u'` in the metric of the pair of
pants. -/
private theorem norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le_of_add_one_lt (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) {x : ℝ → V} {u u' : ℝ × ℝ → V} {B R : ℝ} (hR : 0 ≤ R)
    (hu' : DifferentiableOn ℝ u' thricePuncturedSphereReal)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i)
    (h : R + 1 < (q.endCoord (Complex.equivRealProdCLM.symm z)).re) :
    ‖(√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
      fderiv ℝ (preglueComposition q x u u' R) z (0, 1)‖ ≤
      B * (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
        ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖) := by
  set K := ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
    ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖
  set ρ := movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z
  have hzq : Complex.equivRealProdCLM.symm z ≠ q.endCenter := by simpa using hz 0
  have hzS : z ∈ thricePuncturedSphereReal :=
    ((setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr (2 * R)).subset
      (by rwa [mem_ofPred_eq, Puncture.plumbedCenters_def])).1
  set f := q.plumbingFactor (2 * R)
  set w' := realChart (fun w ↦ (w - q.endCenter) / f) z
  -- The point `w' = ψ⁻¹(z)` of the inserted pair of pants, at the height `s_q - 2R` of its end `∞`.
  have hw'S : w' ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
    exact sub_endCenter_div_plumbingFactor_ne_zero_and_ne_one q _
      ⟨mem_thricePuncturedSphereReal_iff.1 hzS, by simpa using hz 1⟩
  have hws : (inf.endCoord (Complex.equivRealProdCLM.symm w')).re =
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re - 2 * R := by
    rw [equivRealProdCLM_symm_realChart, re_endCoord_inf_sub_endCenter_div q _ hzq]
  have heq := preglueComposition_eventuallyEq_comp_realChart (x := x) (u := u) (u' := u') hq hR
    (mem_thricePuncturedSphereReal_iff.1 hw'S).1 (by rw [hws]; linarith)
  rw [rightInverse_realChart_plumbingMap q _ z] at heq
  have hu'd : DifferentiableAt ℝ u' w' :=
    hu'.differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hw'S)
  rw [heq.fderiv_eq, fderiv_comp z hu'd (TauCeti.Complex.hasFDerivAt_realChart
    (((hasDerivAt_id' _).sub_const q.endCenter).div_const f)).differentiableAt]
  have hf₀ : 0 < ‖f‖ := norm_pos_iff.2 (q.plumbingFactor_ne_zero _)
  have hcyl₀ : 0 < cylindricalWeight w' := isWeight_cylindricalWeight.pos w' hw'S
  -- `ρ(w') ≤ |f|² ρ_R(z)`, so `ρ_R(z)^(-1/2) ≤ |f| ρ(w')^(-1/2)`.
  have hle : √(cylindricalWeight w') ≤ ‖f‖ * √ρ :=
    calc √(cylindricalWeight w') ≤ √(‖f‖ ^ 2 * ρ) := Real.sqrt_le_sqrt
          (cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight q (2 * R) r z)
      _ = ‖f‖ * √ρ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hf₀.le]
  have hρ₀ : √ρ ≠ 0 := (Real.sqrt_pos.2 (movingEndsWeight_pos _ z)).ne'
  have hρf : (√ρ)⁻¹ ≤ ‖f‖ * (√(cylindricalWeight w'))⁻¹ :=
    calc (√ρ)⁻¹ = ‖f‖ * (‖f‖ * √ρ)⁻¹ := by field_simp
      _ ≤ ‖f‖ * (√(cylindricalWeight w'))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.2 hcyl₀) hle) hf₀.le
  have hL : ‖((fderiv ℝ u' w').comp (fderiv ℝ (realChart fun w ↦ (w - q.endCenter) / f) z))
      (0, 1)‖ ≤ ‖fderiv ℝ u' w'‖ * (‖f‖⁻¹ * K) :=
    ((le_opNorm _ _).trans_eq (by simp)).trans ((opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left
        (TauCeti.Complex.norm_fderiv_realChart_sub_div_le q.endCenter f z) (norm_nonneg _)))
  have hB := hu'B w' hw'S
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at hB ⊢
  calc (√ρ)⁻¹ * ‖((fderiv ℝ u' w').comp
        (fderiv ℝ (realChart fun w ↦ (w - q.endCenter) / f) z)) (0, 1)‖ ≤
        (‖f‖ * (√(cylindricalWeight w'))⁻¹) * (‖fderiv ℝ u' w'‖ * (‖f‖⁻¹ * K)) :=
        mul_le_mul hρf hL (norm_nonneg _) (by positivity)
    _ = ((√(cylindricalWeight w'))⁻¹ * ‖fderiv ℝ u' w'‖) * K * (‖f‖ * ‖f‖⁻¹) := by ring
    _ = ((√(cylindricalWeight w'))⁻¹ * ‖fderiv ℝ u' w'‖) * K := by
        rw [mul_inv_cancel₀ hf₀.ne', mul_one]
    _ ≤ B * K := mul_le_mul_of_nonneg_right hB (by positivity)

/-- On the end `q`, the `t`-derivative of any map `w` at a point `z ≠ c_q`, measured in the metric
of the plumbed sphere, is at most `1 / 2π` times the derivative of `w ∘ φ'_q` at the band
coordinates of `z`, since `λ √ρ_R ≥ 2π`. -/
private theorem norm_inv_sqrt_movingEndsWeight_smul_fderiv_apply_le_of_ne_endCenter
    (w : ℝ × ℝ → V) {L : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ‖(√(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z))⁻¹ •
        fderiv ℝ w z (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ positiveEndChart q) (endBandCoord q z)‖ / (2 * π) := by
  have hφ : positiveEndChart q (endBandCoord q z) = z := positiveEndChart_endBandCoord q hz
  have hw := (positiveEndBandChart q).norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div
    w (endBandCoord q z) (Real.sqrt_nonneg
      (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z))
  rw [positiveEndBandChart_chart, positiveEndBandChart_scale, hφ] at hw
  have hlow := two_mul_pi_le_positiveEndChartScale_mul_sqrt_movingEndsWeight q L r
    (endBandCoord q z)
  rw [hφ] at hlow
  exact hw.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hlow)

/-- On the neck `R - 1 ≤ s ≤ R + 1` of the end `q`, read in the end chart, the pre-glued
composition is the pre-glued map of the ends `u ∘ φ'_q` and `u' ∘ φ_∞`. Its derivative at `ζ` is
bounded by the bounds `D` on the derivative of the loop, `Bu` on that of `u ∘ φ'_q` at `ζ`, `Bc` on
that of the cutoff, and the distances `c` of `u ∘ φ'_q` at `ζ` and of `u' ∘ φ_∞` at
`(ζ.1 - 2R, ζ.2)` to the loop, and of the derivative of `u' ∘ φ_∞` there to that of the loop. -/
private theorem norm_fderiv_preglueComposition_comp_positiveEndChart_le {x X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u u' : ℝ × ℝ → V}
    (hu' : DifferentiableOn ℝ u' thricePuncturedSphereReal) {R D Bu Bc c : ℝ} (hR : 1 ≤ R)
    (hBc : ∀ s, |deriv pregluingCutoff s| ≤ Bc) {ζ : ℝ × ℝ} (hζ : ζ.1 < 2 * R)
    (hD : ‖(snd ℝ ℝ ℝ).smulRight (X ζ.2)‖ ≤ D)
    (hud : DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ)
    (hBu : ‖fderiv ℝ (u ∘ positiveEndChart q) ζ‖ ≤ Bu)
    (hu₀ : ‖u (positiveEndChart q ζ) - x ζ.2‖ ≤ c)
    (hv₀ : ‖u' (endChart inf (ζ.1 - 2 * R, ζ.2)) - x ζ.2‖ ≤ c)
    (hdv₀ : ‖fderiv ℝ (u' ∘ endChart inf) (ζ.1 - 2 * R, ζ.2) - (snd ℝ ℝ ℝ).smulRight (X ζ.2)‖ ≤
      c) :
    ‖fderiv ℝ (preglueComposition q x u u' R ∘ positiveEndChart q) ζ‖ ≤
      D + (Bc * c + (Bu + D)) + (Bc * c + (D + c + D)) := by
  rw [preglueComposition_comp_positiveEndChart hxp hR, fderiv_comp_sub]
  set z' := ζ - ((R, 0) : ℝ × ℝ)
  have hz'u : z' + (R, 0) = ζ := sub_add_cancel _ _
  have hz'v : z' - (R, 0) = (ζ.1 - 2 * R, ζ.2) := by
    ext
    · simp only [z', Prod.fst_sub]
      ring
    · simp [z']
  have hz'2 : z'.2 = ζ.2 := by simp [z']
  have hvS : endChart inf (ζ.1 - 2 * R, ζ.2) ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (by rw [endSign_inf]; dsimp only; linarith)
  refine norm_fderiv_preglue_le (hx z'.2) (by rw [hz'u]; exact hud)
    (by
      rw [hz'v]
      exact (hu'.differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hvS)).comp _
        ((contDiff_endChart inf 1).differentiable one_ne_zero _))
    (by rw [hz'2]; exact hD) (by rw [hz'u]; exact hBu) ?_ ?_ ?_
  · rw [hz'v]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hD hdv₀)
  · rw [hz'u, hz'2]
    exact mul_le_mul (hBc _) (by simpa only [Function.comp_apply] using hu₀) (norm_nonneg _)
      ((abs_nonneg _).trans (hBc 0))
  · rw [hz'v, hz'2]
    exact mul_le_mul (hBc _) (by simpa only [Function.comp_apply] using hv₀) (norm_nonneg _)
      ((abs_nonneg _).trans (hBc 0))

/-- **The `t`-derivative of the pre-glued composition is bounded uniformly in the gluing
parameter.** Let `q` and `r` be the two inputs of a pair of pants. Let `u` and `u'` be
differentiable on `S = ℂ ∖ {0, 1}` with derivatives at most `B` in the cylindrical metric
`ρ (ds² + dt²)` of `S`, and let `x` be a loop of period one with derivative `X`. Suppose that
`u ∘ φ'_q` converges to `x` in `C¹` as `s → ∞`, and the output end `u' ∘ φ_∞` as `s → -∞`, at an
exponential rate, uniformly for `t ∈ [0, 1]`. Then the `t`-derivative of the pre-glued composition
`w_R = preglueComposition q x u u' R`, measured in the cylindrical metric `ρ_R (ds² + dt²)` of the
plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R` (`TauCeti.Floer.movingEndsWeight`), is
bounded there by a constant independent of every large `R`. This is the bound on
`ρ_R^(-1/2) ∂t w_R` that the Newton iteration
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`) takes. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t)
    (hxp : Periodic x 1) {u u' : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u thricePuncturedSphereReal)
    (hu' : DifferentiableOn ℝ u' thricePuncturedSphereReal) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * Real.exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
      (∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i) →
      ‖(√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
        fderiv ℝ (preglueComposition q x u u' R) z (0, 1)‖ ≤ B' := by
  obtain ⟨Bc, hBc⟩ := exists_abs_deriv_pregluingCutoff_le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hux.and (hdux.and (eventually_ge_atTop 1)))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hu'x.and hdu'x)
  -- The exponential bounds are at most `|C|` where their exponent is nonpositive.
  have hCe {a : ℝ} (ha : a ≤ 0) : C * Real.exp a ≤ |C| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos a).le).trans
      (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ha))
  -- Beyond the height `0` of the end `q`, `u ∘ φ'_q` is differentiable with derivative at most
  -- `10π B`.
  have huφ (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) : DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ ∧
      ‖fderiv ℝ (u ∘ positiveEndChart q) ζ‖ ≤ 10 * π * B := by
    have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
    have hud := hu.differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)
    exact ⟨hud.comp ζ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ),
      norm_fderiv_comp_positiveEndChart_le q hζ.le hud (huB _ hS)⟩
  -- The derivative `X` of the loop is at most `D` on `[0, 1]`, by the convergence of `u` at the
  -- height `s₁`.
  set D := 10 * π * B + |C|
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ D :=
    (norm_le_norm_add_norm_sub _ _).trans (add_le_add (huφ (s₁, t)
      (by dsimp only; linarith [(hs₁ s₁ le_rfl).2.2])).2
        (((hs₁ s₁ le_rfl).2.1 t ht).trans (hCe (by nlinarith [(hs₁ s₁ le_rfl).2.2]))))
  set Bc' := max Bc 0
  refine ⟨max B (max (B * (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
    ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖))
      ((D + (Bc' * |C| + (10 * π * B + D)) + (Bc' * |C| + (D + |C| + D))) / (2 * π))), ?_⟩
  filter_upwards [eventually_ge_atTop (s₁ + 1), eventually_ge_atTop (1 - s₂),
    eventually_ge_atTop 1] with R hRs₁ hRs₂ hR₁ z hz
  set s := (q.endCoord (Complex.equivRealProdCLM.symm z)).re
  rcases lt_or_ge s (R - 1) with h₁ | h₁
  · exact le_max_of_le_left
      (norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le_of_lt hq hrq hr huB hz h₁)
  rcases le_or_gt s (R + 1) with h₂ | h₂
  swap
  · exact le_max_of_le_right (le_max_of_le_left
      (norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le_of_add_one_lt hq hrq hr
        (by linarith) hu' hu'B hz h₂))
  -- On the neck, read in the end chart, the pre-glued composition is the pre-glued map of the
  -- ends `u ∘ φ'_q` and `u' ∘ φ_∞`, whose derivative is bounded.
  refine le_max_of_le_right (le_max_of_le_right
    ((norm_inv_sqrt_movingEndsWeight_smul_fderiv_apply_le_of_ne_endCenter _
      (by simpa using hz 0)).trans (div_le_div_of_nonneg_right ?_ (by positivity))))
  set ζ := endBandCoord q z with hζ
  have hζ₁ : ζ.1 = s := by
    rw [hζ, endBandCoord_apply, fst_positiveEndCoord, endSign_eq_one hq, one_mul]
  have hζ₂ : ζ.2 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (endBandCoord_mem q z).2
  have hζ₀ : 0 < ζ.1 := by linarith [(hs₁ s₁ le_rfl).2.2]
  obtain ⟨hv₀, hdv₀⟩ := hs₂ (ζ.1 - 2 * R) (by linarith)
  obtain ⟨hu₀, -, -⟩ := hs₁ ζ.1 (by linarith)
  exact norm_fderiv_preglueComposition_comp_positiveEndChart_le hx hxp hu' hR₁
    (fun s ↦ (hBc s).trans (le_max_left _ _)) (by linarith [(hs₁ s₁ le_rfl).2.2]) (hX ζ.2 hζ₂)
    (huφ ζ hζ₀).1 (huφ ζ hζ₀).2 ((hu₀ ζ.2 hζ₂).trans (hCe (by nlinarith)))
    ((hv₀ ζ.2 hζ₂).trans (hCe (by nlinarith))) ((hdv₀ ζ.2 hζ₂).trans (hCe (by nlinarith)))

end Floer

/-! ### The pre-gluing error in the metric of the plumbed sphere -/

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V] {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V}

/-- **The pre-gluing error of the pre-glued composition in the metric of the plumbed sphere.**
Under the hypotheses of `exists_eventually_memLp_and_eLpNorm_floerOperator_preglueComposition_le`,
let `r` be the other input of the receiving pair of pants. Then for every exponent `p` and every
large `R`, the Floer operator `F_R(w_R)` of the plumbed perturbation of neck length `2R` and the
structures `J_R`, applied to the pre-glued composition `w_R = preglueComposition q x u u' R` and
divided by the square root of the cylindrical weight `ρ_R` of the plumbed sphere
`ℂ ∖ {c_q, ψ(1), c_r}` (`TauCeti.Floer.movingEndsWeight`), lies in `Lᵖ(ρ_R ds dt)` there and has
norm at most `C' e^{-κ R}`. This is the small defect that the Newton iteration
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`) takes. -/
theorem exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueComposition_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHas : ∀ p, ContDiff ℝ 1 (uncurry (Ha p)))
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦
          (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
                Complex.I) (preglueComposition q x u u' R) z) p
        (ConformalSobolev.areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) ∧
      (eLpNorm (fun z ↦
          (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
                Complex.I) (preglueComposition q x u u' R) z) p
        (ConformalSobolev.areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]))).toReal ≤
        C' * Real.exp (-(κ * R)) := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le (by norm_num)) hx
  obtain ⟨C', hC'⟩ :=
    ω.exists_eventually_continuousOn_and_norm_scaledEndError_preglueComposition_le hq hab
      (hHa inf) hHs hJe hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x
  refine ⟨(2 * (25 * π ^ 2)) ^ p.toReal⁻¹ * C' / (2 * π), ?_⟩
  filter_upwards [hC', eventually_ge_atTop (max T 2 + 2)] with R ⟨hc, hR⟩ hRT
  set c : Fin 3 → ℂ := ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]
  have hU : ∀ᵐ z : ℝ × ℝ, z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    Complex.ae_forall_equivRealProdCLM_symm_ne c
  -- The end chart of `q` is a band chart of the plumbed sphere, which has full measure.
  set Φ := (positiveEndBandChart q).ofAeMem hU
  have hvol : volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} =
      volume.restrict thricePuncturedSphereReal := by
    rw [Measure.restrict_eq_self_of_ae_mem hU,
      Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
  have hg := floerOperator_preglueComposition_ae_eq_inv_smul_indicator ω hq hab hHa hHas hHs
    (hJb R) (hJa R) hJbe hx₁ hxp hu hu' huF hu'F hRT
  rw [← hvol] at hg
  -- On the neck `ρ_R` satisfies `2π ≤ λ √ρ_R` and `ρ_R λ² ≤ 25π²`.
  have h := Φ.memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck
    (measurable_movingEndsWeight c).aemeasurable (R := R) (a := 2 * π) (b := 25 * π ^ 2)
    (by positivity)
    (fun ζ _ ↦ by
      simpa only [Φ, ConformalBandChart.ofAeMem_scale, ConformalBandChart.ofAeMem_chart,
        positiveEndBandChart_scale, positiveEndBandChart_chart] using
        two_mul_pi_le_positiveEndChartScale_mul_sqrt_movingEndsWeight q (2 * R) r ζ)
    (fun ζ hζ ↦ by
      simpa only [Φ, ConformalBandChart.ofAeMem_scale, ConformalBandChart.ofAeMem_chart,
        positiveEndBandChart_scale, positiveEndBandChart_chart] using
        movingEndsWeight_positiveEndChart_mul_sq_positiveEndChartScale_le hq hrq hr
          (by linarith [hζ.1.1, le_max_right T 2]) (by linarith [hζ.1.2, le_max_right T 2]))
    (hc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) hR
    (by simpa only [Φ, ConformalBandChart.ofAeMem_scale, ConformalBandChart.ofAeMem_bandCoord,
      positiveEndBandChart_scale, positiveEndBandChart_bandCoord] using hg) p
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

end SymplecticForm

end TauCeti
