/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Operator
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The linearized operator of a pair of pants along an end chart and its end model

Let `u` be a map of the pair of pants `S = ℂ ∖ {0, 1}` into a finite-dimensional symplectic vector
space `(V, ω)` which, far out on the end `q`, solves the Floer equation for the pair-of-pants
perturbation of period-one Hamiltonians `H_q` and structures `J(φ'_q(s, t), ·) = J_q(t)`, where
`φ'_q` is the positive end chart. Its linearized operator `D_u` acts on `W^{1,2}_0(S, V)` through
the coefficient field `M` on the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of the cylindrical weight `ρ`
(`TauCeti.SymplecticForm.floerConformalJetCoeff`). Transferring sections of the cylinder to `S`
along `φ'_q` with a cutoff `β` (`TauCeti.ConformalBandChart.transfer`) turns `D_u` into the
first-order operator on the strip whose coefficient field at `ζ` is `M(φ'_q(ζ))` composed with the
jet coefficient of the transfer `(TauCeti.Floer.positiveEndBandChart q).transferCoeff ρ β ζ`
(`TauCeti.ConformalBandChart.jetOperator_transfer`). This file identifies that coefficient field on
the end and shows that it converges to that of a model operator: the stationary cylinder operator at
the asymptotic orbit followed by a pointwise rotation. It then shows that this end model is
translation invariant and, at a nondegenerate orbit, invertible on `W^{1,2}`. This is what the ends
contribute to a parametrix of `D_u` spliced from inverses of its end models.

* **The operator along the end chart.** Where `β = 1` and `dβ = 0`, at a point `ζ = (s, t)` with
  `s ≥ 2`, the coefficient field on the strip is
  `r⁻¹ (a + b J(φ'_q(ζ), u(φ'_q(ζ)))) ∘ M_end(ζ)`
  (`TauCeti.SymplecticForm.floerConformalJetCoeff_positiveEndChart_comp_transferCoeff`). Here
  `M_end` is the coefficient field on jets of the linearized operator along `u ∘ φ'_q` of the end
  datum `H'_q(t) dt` with the structures `J(φ'_q(·), ·)`, `(a, b) = dφ'_q (1, 0)` and
  `r = 2π |φ'_q(ζ) - c_q|` is the conformal scale of the chart. Since `φ'_q` is holomorphic,
  `D_end (ξ ∘ φ'_q) = (a - b J) (D_u ξ) ∘ φ'_q`, and `(a - b J)⁻¹ = (a + b J) / r²`; the factor `r`
  of the `L²` isometry `TauCeti.ConformalBandChart.lpEquiv` leaves `(a + b J) / r`, a rotation by
  the structure `J`. Where `u` does not solve the Floer equation, the two sides differ by at most
  `(1 + ‖J‖)² ‖dJ‖` times the Floer operator of the end datum along `u ∘ φ'_q`
  (`SymplecticForm.norm_floerConformalJetCoeff_positiveEndChart_comp_transferCoeff_sub_le`).
  Where `J(φ'_q(ζ), ·) = J_q(t)`, such an estimate reads with the rotation of the end chart and the
  structures `J_q(t)`, for any cylinder Hamiltonian
  (`SymplecticForm.norm_sub_endModelRotation_comp_floerJetCoeff_le_of_chart`).
  The jet coefficient of the transfer with the cutoff `1` is invertible, with an inverse of norm at
  most `2` (`TauCeti.Floer.norm_le_two_mul_norm_comp_transferCoeff_one`).
* **The end model.** For loops `J_t` and `S_t`, the end model `TauCeti.Floer.endModelCoeff` is the
  coefficient field `r⁻¹ (a + b J_t) ∘ M(t)` of the stationary cylinder operator
  `∂s + J_t (∂t - S_t)` followed by the rotation `TauCeti.Floer.endModelRotation`. If the loops of
  `u ∘ φ'_q` converge uniformly to a one-periodic orbit `x_q` of `H'_q` and the slice defect
  `∂t (u ∘ φ'_q) - X_{H'_q}(u ∘ φ'_q)` tends uniformly to zero, then far out on the end the
  coefficient field of `D_u` is uniformly close to the end model of `J_t = J_q(t, x_q(t))` and
  `S_t = dX_{H'_q(t)}(x_q(t))`
  (`eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt`, in the namespace
  `TauCeti.SymplecticForm`).
  The end Floer data enter only through the end model of the cylinder,
  `TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_sub_stationaryJetCoeff_lt`.
* **Translation invariance.** Translating `ζ` along the end multiplies both `dφ'_q(ζ)` and `r` by
  the same positive factor (`TauCeti.Floer.fderiv_positiveEndChart_add_fst`,
  `TauCeti.Floer.positiveEndChartScale_add_fst`), so the unit tangent
  `TauCeti.Floer.endUnitTangent` of the chart and the rotation depend only on `t`
  (`TauCeti.Floer.endModelRotation_eq_of_snd_eq`), and so does the end model
  (`TauCeti.Floer.endModelCoeff_eq_of_snd_eq`). For loops of period one, both are therefore
  uniformly continuous in `exp (2π i t)`
  (`TauCeti.Floer.exists_pos_forall_norm_endModelCoeff_sub_lt`).
* **Invertibility.** Since `a² + b² = r²` and `J_t² = -1`, the rotation is invertible with inverse
  `r⁻¹ (a - b J_t)`, the rotation of `-J_t` (`TauCeti.Floer.isInvertible_endModelRotation`,
  `TauCeti.Floer.endModelRotation_comp_endModelRotation_neg`,
  `TauCeti.Floer.endModelRotation_neg_comp_endModelRotation`; it has norm at most `1 + ‖J_t‖`
  and depends `1`-Lipschitz on `J_t`, `TauCeti.Floer.norm_endModelRotation_le`,
  `TauCeti.Floer.norm_endModelRotation_sub_le`, and so do its composites with maps,
  `TauCeti.Floer.norm_endModelRotation_comp_sub_comp_le`; from
  `TauCeti.AlmostComplexStructure.isInvertible_smul_id_add_smul`), and for continuous loops it
  depends continuously on `t` alone. Multiplication by it is therefore an isomorphism of
  `L²(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.isInvertible_operatorMultiplication_comp_snd`), and
  rotating a Fredholm first-order operator by it keeps it Fredholm of the same index
  (`TauCeti.Floer.isFredholm_and_index_jetOperator_endModelRotation_comp`). The
  realization `TauCeti.Floer.endModelSobolevOperator` of the end model on `W^{1,2}(ℝ × S¹, V)` is
  this multiplication after the stationary cylinder operator
  (`TauCeti.Floer.endModelSobolevOperator_eq_comp`), so it is an isomorphism exactly when the
  stationary cylinder operator is (`TauCeti.Floer.isInvertible_endModelSobolevOperator_iff`). In
  particular it is an isomorphism at a nondegenerate orbit whose structures have a unitary frame
  (`isInvertible_endModelSobolevOperator_of_isNondegenerateFixedPt_of_frame`, in the namespace
  `TauCeti.SymplecticForm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on real Cauchy–Riemann operators on surfaces with cylindrical ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the asymptotic operators at the ends.
-/

public section

noncomputable section

open Set Function Filter Real MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

open CylinderSobolev
open StripSobolev (stripMeasure)
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The end model and its rotation -/

/-- The **unit tangent of the end chart** `φ'_q` at `ζ`: the image `(a', b') = r⁻¹ dφ'_q(ζ) (1, 0)`
of the unit longitudinal vector under the rotation part of the chart, for the conformal scale `r`
of the chart at `ζ`. It satisfies `a'² + b'² = 1`
(`TauCeti.Floer.fst_endUnitTangent_sq_add_snd_sq`). -/
def endUnitTangent (q : Puncture) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  ((positiveEndChartScale q ζ)⁻¹ • fderiv ℝ (positiveEndChart q) ζ) (1, 0)

theorem endUnitTangent_def (q : Puncture) (ζ : ℝ × ℝ) :
    endUnitTangent q ζ = ((positiveEndChartScale q ζ)⁻¹ • fderiv ℝ (positiveEndChart q) ζ) (1, 0) :=
  (rfl)

/-- The unit tangent of the end chart depends only on the angular coordinate. -/
theorem endUnitTangent_eq_of_snd_eq (q : Puncture) {ζ ζ' : ℝ × ℝ} (h : ζ.2 = ζ'.2) :
    endUnitTangent q ζ = endUnitTangent q ζ' := by
  rw [endUnitTangent, endUnitTangent,
    positiveEndChartScale_inv_smul_fderiv_positiveEndChart_eq_of_snd_eq q h]

/-- The unit tangent of the end chart is continuous. -/
theorem continuous_endUnitTangent (q : Puncture) : Continuous (endUnitTangent q) := by
  have hd : Continuous fun ζ ↦ fderiv ℝ (positiveEndChart q) ζ :=
    (contDiff_positiveEndChart q 1).continuous_fderiv one_ne_zero
  exact (((continuous_positiveEndChartScale q).inv₀
    fun ζ ↦ (positiveEndChartScale_pos q ζ).ne').smul hd).clm_apply continuous_const

/-- **The unit tangent of the end chart is a unit vector**: `a'² + b'² = 1`, since
`a² + b² = r²` for `(a, b) = dφ'_q (1, 0)`. -/
theorem fst_endUnitTangent_sq_add_snd_sq (q : Puncture) (ζ : ℝ × ℝ) :
    (endUnitTangent q ζ).1 ^ 2 + (endUnitTangent q ζ).2 ^ 2 = 1 := by
  have hr : positiveEndChartScale q ζ ≠ 0 := (positiveEndChartScale_pos q ζ).ne'
  simp only [endUnitTangent, smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow,
    ← mul_add, ← sq_positiveEndChartScale_eq_sq_add_sq, inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 2 hr)

/-- The first component of the unit tangent of the end chart is at most one in absolute value. -/
theorem abs_fst_endUnitTangent_le_one (q : Puncture) (ζ : ℝ × ℝ) :
    |(endUnitTangent q ζ).1| ≤ 1 :=
  sq_le_one_iff_abs_le_one _ |>.1 <| by
    linarith [fst_endUnitTangent_sq_add_snd_sq q ζ, sq_nonneg (endUnitTangent q ζ).2]

/-- The second component of the unit tangent of the end chart is at most one in absolute value. -/
theorem abs_snd_endUnitTangent_le_one (q : Puncture) (ζ : ℝ × ℝ) :
    |(endUnitTangent q ζ).2| ≤ 1 :=
  sq_le_one_iff_abs_le_one _ |>.1 <| by
    linarith [fst_endUnitTangent_sq_add_snd_sq q ζ, sq_nonneg (endUnitTangent q ζ).1]

/-- The unit tangent of the end chart has period one in the angular coordinate. -/
theorem endUnitTangent_add_one (q : Puncture) (s t : ℝ) :
    endUnitTangent q (s, t + 1) = endUnitTangent q (s, t) := by
  have hφ : (fun ζ ↦ positiveEndChart q (ζ + (0, 1))) = positiveEndChart q := by
    funext ζ
    rw [show ζ + (0, 1) = (ζ.1, ζ.2 + 1) by simp [Prod.ext_iff]]
    exact positiveEndChart_add_one q ζ.1 ζ.2
  have hd : fderiv ℝ (positiveEndChart q) ((s, t) + (0, 1)) =
      fderiv ℝ (positiveEndChart q) (s, t) := by
    rw [← fderiv_comp_add_right, hφ]
  have hs : positiveEndChartScale q ((s, t) + (0, 1)) = positiveEndChartScale q (s, t) := by
    rw [positiveEndChartScale_apply, positiveEndChartScale_apply, congrFun hφ (s, t)]
  have h : (s, t + 1) = (s, t) + (0, 1) := by simp
  rw [h, endUnitTangent_def, endUnitTangent_def, hd, hs]

omit [FiniteDimensional ℝ V] in
/-- The jet coefficients of the transfer along an end chart with the cutoff `1` at two points
differ by at most the difference of their weighted conformal scales `r √ρ` plus twice the
difference of the unit tangents of the chart. -/
theorem norm_transferCoeff_one_sub_le (q : Puncture) (ζ ζ' : ℝ × ℝ) :
    ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ -
        (positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ'‖ ≤
      |positiveEndChartScale q ζ * √(cylindricalWeight (positiveEndChart q ζ)) -
          positiveEndChartScale q ζ' * √(cylindricalWeight (positiveEndChart q ζ'))| +
        2 * ‖endUnitTangent q ζ - endUnitTangent q ζ'‖ := by
  set d := ‖endUnitTangent q ζ - endUnitTangent q ζ'‖
  have h1 : |(endUnitTangent q ζ).1 - (endUnitTangent q ζ').1| ≤ d := by
    simpa using norm_fst_le (endUnitTangent q ζ - endUnitTangent q ζ')
  have h2 : |(endUnitTangent q ζ).2 - (endUnitTangent q ζ').2| ≤ d := by
    simpa using norm_snd_le (endUnitTangent q ζ - endUnitTangent q ζ')
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hv3 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  simp only [sub_apply, ConformalBandChart.transferCoeff_apply, positiveEndBandChart_chart,
    positiveEndBandChart_scale, fderiv_const_apply, zero_apply, mul_zero, zero_smul, zero_add,
    mul_one, one_mul]
  have hu (ζ : ℝ × ℝ) : endUnitTangent q ζ =
      ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 / positiveEndChartScale q ζ,
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 / positiveEndChartScale q ζ) := by
    rw [endUnitTangent_def, smul_apply]
    ext <;> simp [div_eq_inv_mul]
  rw [hu ζ, hu ζ'] at h1 h2
  dsimp only at h1 h2
  set X := |positiveEndChartScale q ζ * √(cylindricalWeight (positiveEndChart q ζ)) -
    positiveEndChartScale q ζ' * √(cylindricalWeight (positiveEndChart q ζ'))|
  have hX : 0 ≤ X := abs_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  -- Each rotation component differs by at most `2 d ‖v‖`.
  have key (a a' b b' : ℝ) (x y : V) (ha : |a - a'| ≤ d) (hb : |b - b'| ≤ d) (hx : ‖x‖ ≤ ‖v‖)
      (hy : ‖y‖ ≤ ‖v‖) (σ : ℝ) (hσ : |σ| = 1) :
      ‖(a • x + (σ * b) • y) - (a' • x + (σ * b') • y)‖ ≤ (X + 2 * d) * ‖v‖ := by
    have he : (a • x + (σ * b) • y) - (a' • x + (σ * b') • y) =
        (a - a') • x + (σ * (b - b')) • y := by module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hσ, one_mul]
    nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b'), norm_nonneg x, norm_nonneg y]
  refine (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
  · rw [Prod.fst_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg v, norm_nonneg v.1]
  · have := key _ _ _ _ v.2.1 v.2.2 h1 h2 hv2 hv3 (-1) (by norm_num)
    simp only [neg_one_mul, neg_smul, ← sub_eq_add_neg] at this
    simpa only [Prod.fst_sub, Prod.snd_sub] using this
  · have := key _ _ _ _ v.2.2 v.2.1 h1 h2 hv3 hv2 1 (by norm_num)
    simp only [one_mul] at this
    simpa only [Prod.fst_sub, Prod.snd_sub, add_comm] using this

omit [FiniteDimensional ℝ V] in
/-- The jet coefficient of the transfer along an end chart with the cutoff `1` is invertible, with
an inverse of norm at most `2`: an operator on jets has at most twice the norm of its composite with
the transfer. The value component is scaled by `r √ρ ≥ 2π`, and the two derivative components are
rotated by the unit tangent of the chart. -/
theorem norm_le_two_mul_norm_comp_transferCoeff_one {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (q : Puncture) (ζ : ℝ × ℝ) (A : V × V × V →L[ℝ] W) :
    ‖A‖ ≤
      2 * ‖A.comp ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ := by
  set r := positiveEndChartScale q ζ
  set ρ := √(cylindricalWeight (positiveEndChart q ζ))
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  set d := ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hdet : r ^ 2 = a ^ 2 + b ^ 2 := sq_positiveEndChartScale_eq_sq_add_sq q ζ
  have ha : |a| ≤ r := abs_fst_fderiv_positiveEndChart_le q ζ
  have hb : |b| ≤ r := abs_snd_fderiv_positiveEndChart_le q ζ
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  -- `r √ρ ≥ 2π ≥ 1`, since `√ρ ≥ 1 / |w - c_q|` and `r = 2π |w - c_q|`.
  have hρd : d⁻¹ ≤ ρ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 hd.le), inv_pow]
    exact Real.sqrt_le_sqrt (inv_norm_sub_endCenter_sq_le_cylindricalWeight q _)
  have hrρ : 1 ≤ r * ρ := by
    have hrd : r = 2 * π * d := positiveEndChartScale_apply q ζ
    calc (1 : ℝ) ≤ 2 * π * d * d⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]; linarith [Real.two_le_pi]
      _ ≤ r * ρ := by rw [hrd]; gcongr
  have hab : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hdet, div_self (pow_ne_zero 2 hr.ne')]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set v' : V × V × V := ((r * ρ)⁻¹ • v.1, (a / r) • v.2.1 + (b / r) • v.2.2,
    (a / r) • v.2.2 - (b / r) • v.2.1)
  have hT : (positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ v' = v := by
    simp only [ConformalBandChart.transferCoeff_apply, positiveEndBandChart_chart,
      positiveEndBandChart_scale, fderiv_const_apply, zero_apply, mul_zero, zero_smul, zero_add,
      mul_one, one_mul, v']
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    · linear_combination (norm := module) hab • v.2.1
    · linear_combination (norm := module) hab • v.2.2
  have hv' : ‖v'‖ ≤ 2 * ‖v‖ := by
    have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have hv2 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
    have hv3 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
    have har : |a / r| ≤ 1 := by rw [abs_div, abs_of_pos hr]; exact (div_le_one hr).2 ha
    have hbr : |b / r| ≤ 1 := by rw [abs_div, abs_of_pos hr]; exact (div_le_one hr).2 hb
    have key (x y : V) (c c' : ℝ) (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) (hx : ‖x‖ ≤ ‖v‖)
        (hy : ‖y‖ ≤ ‖v‖) : ‖c • x + c' • y‖ ≤ 2 * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg c, abs_nonneg c', norm_nonneg x, norm_nonneg y]
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨key _ _ _ _ har hbr hv2 hv3, ?_⟩⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
      calc (r * ρ)⁻¹ * ‖v.1‖ ≤ 1 * ‖v‖ := by
            gcongr
            exact inv_le_one_of_one_le₀ hrρ
        _ ≤ 2 * ‖v‖ := by linarith [norm_nonneg v]
    · have h3 : v'.2.2 = (a / r) • v.2.2 + (-(b / r)) • v.2.1 := by
        simp only [v', neg_smul, sub_eq_add_neg]
      rw [h3]
      exact key _ _ _ _ har (by rwa [abs_neg]) hv3 hv2
  set C := A.comp ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) with hC
  calc ‖A v‖ = ‖C v'‖ := by
        rw [hC, ContinuousLinearMap.comp_apply, hT]
    _ ≤ ‖C‖ * ‖v'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖C‖ * (2 * ‖v‖) := by gcongr
    _ = 2 * ‖C‖ * ‖v‖ := by ring

/-- The **rotation of the end model** of the end `q` at `ζ = (s, t)`, for a loop `J_t` of almost
complex structures: `r⁻¹ (a + b J_t)`, where `(a, b) = dφ'_q (1, 0)` is the image of the unit
longitudinal vector under the positive end chart `φ'_q` and `r` is the conformal scale of the chart
at `ζ`: the rotation of the end chart as a band chart along the field `(s, t) ↦ J_t`
(`TauCeti.Floer.endModelRotation_eq_rotation`). Since `a² + b² = r²`, it is invertible, with
inverse `r⁻¹ (a - b J_t)` (`TauCeti.Floer.isInvertible_endModelRotation`), and it depends only on
`t` (`TauCeti.Floer.endModelRotation_eq_of_snd_eq`). -/
def endModelRotation (q : Puncture) (J : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    V →L[ℝ] V :=
  (positiveEndChartScale q ζ)⁻¹ •
    ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
      (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J ζ.2).toLinearMap.toContinuousLinearMap)

theorem endModelRotation_def (q : Puncture) (J : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    endModelRotation q J ζ = (positiveEndChartScale q ζ)⁻¹ •
      ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J ζ.2).toLinearMap.toContinuousLinearMap) :=
  (rfl)

/-- The rotation of the end model is the rotation (`TauCeti.ConformalBandChart.rotation`) of the
positive end chart as a band chart along the field `(s, t) ↦ J_t`. -/
theorem endModelRotation_eq_rotation (q : Puncture) (J : ℝ → AlmostComplexStructure V)
    (ζ : ℝ × ℝ) : endModelRotation q J ζ = (positiveEndBandChart q).rotation (fun ζ ↦ J ζ.2) ζ := by
  rw [endModelRotation_def, ConformalBandChart.rotation_def, positiveEndBandChart_scale,
    positiveEndBandChart_chart]

/-- The rotation of the end model is `a' + b' J_t`, where `(a', b')` is the unit tangent
`r⁻¹ dφ'_q (1, 0)` of the end chart (`TauCeti.Floer.endUnitTangent`). -/
theorem endModelRotation_eq (q : Puncture) (J : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    endModelRotation q J ζ = (endUnitTangent q ζ).1 • ContinuousLinearMap.id ℝ V +
      (endUnitTangent q ζ).2 • (J ζ.2).toLinearMap.toContinuousLinearMap := by
  simp [endModelRotation_def, endUnitTangent, smul_add, smul_smul]

theorem endModelRotation_apply (q : Puncture) (J : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ)
    (v : V) :
    endModelRotation q J ζ v = (endUnitTangent q ζ).1 • v + (endUnitTangent q ζ).2 • J ζ.2 v := by
  simp [endModelRotation_eq]

/-- **The rotation of the end model is translation invariant**: it depends only on the angular
coordinate, since the rotation part `r⁻¹ dφ'_q` of the chart does. -/
theorem endModelRotation_eq_of_snd_eq (q : Puncture) (J : ℝ → AlmostComplexStructure V)
    {ζ ζ' : ℝ × ℝ} (h : ζ.2 = ζ'.2) : endModelRotation q J ζ = endModelRotation q J ζ' := by
  rw [endModelRotation_eq, endModelRotation_eq, endUnitTangent_eq_of_snd_eq q h, h]

/-- The rotation of the end model is invertible: it is `a' + b' J_t` with `a'² + b'² = 1`, since
`a² + b² = r²` for `(a, b) = dφ'_q (1, 0)`. -/
theorem isInvertible_endModelRotation (q : Puncture) (J : ℝ → AlmostComplexStructure V)
    (ζ : ℝ × ℝ) : (endModelRotation q J ζ).IsInvertible := by
  rw [endModelRotation_eq]
  exact (J ζ.2).isInvertible_smul_id_add_smul <| fst_endUnitTangent_sq_add_snd_sq q ζ ▸ one_ne_zero

/-- For a continuous loop `J_t`, the rotation of the end model is continuous. -/
theorem continuous_endModelRotation (q : Puncture) {J : ℝ → AlmostComplexStructure V}
    (hJ : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap) :
    Continuous (endModelRotation q J) := by
  have hd : Continuous fun ζ ↦ fderiv ℝ (positiveEndChart q) ζ (1, 0) :=
    ((contDiff_positiveEndChart q 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((continuous_positiveEndChartScale q).inv₀ fun ζ ↦ (positiveEndChartScale_pos q ζ).ne').smul
    ((hd.fst.smul continuous_const).add (hd.snd.smul (hJ.comp continuous_snd)))

/-- For a continuous loop `J_t`, the rotation of the end model is essentially bounded on the
strip. -/
theorem memLp_endModelRotation (q : Puncture) {J : ℝ → AlmostComplexStructure V}
    (hJ : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap) :
    MemLp (endModelRotation q J) ∞ stripMeasure :=
  memLp_top_of_eq_comp_snd ((continuous_endModelRotation q hJ).comp
    (continuous_const.prodMk continuous_id)) fun _ ↦ endModelRotation_eq_of_snd_eq q J rfl

/-- The rotation of the end model has norm at most `1 + ‖J_t‖`. -/
theorem norm_endModelRotation_le (q : Puncture) (J : ℝ → AlmostComplexStructure V)
    (ζ : ℝ × ℝ) :
    ‖endModelRotation q J ζ‖ ≤ 1 + ‖(J ζ.2).toLinearMap.toContinuousLinearMap‖ := by
  rw [endModelRotation_eq_rotation]
  exact (positiveEndBandChart q).norm_rotation_le _ ζ

/-- The rotations of the end model of two loops `J_t`, `J'_t` differ by at most `‖J_t - J'_t‖`. -/
theorem norm_endModelRotation_sub_le (q : Puncture) (J J' : ℝ → AlmostComplexStructure V)
    (ζ : ℝ × ℝ) :
    ‖endModelRotation q J ζ - endModelRotation q J' ζ‖ ≤
      ‖(J ζ.2).toLinearMap.toContinuousLinearMap -
        (J' ζ.2).toLinearMap.toContinuousLinearMap‖ := by
  rw [endModelRotation_eq, endModelRotation_eq, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_snd_endUnitTangent_le_one q ζ)

/-- **Comparing rotated maps.** The composites of the rotations of the end model of two loops
`J_t`, `J'_t` with maps `F`, `F'` differ by at most `(1 + ‖J_t‖) ‖F - F'‖ + ‖J_t - J'_t‖ ‖F'‖`. -/
theorem norm_endModelRotation_comp_sub_comp_le {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (q : Puncture) (J J' : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ)
    (F F' : W →L[ℝ] V) :
    ‖(endModelRotation q J ζ).comp F - (endModelRotation q J' ζ).comp F'‖ ≤
      (1 + ‖(J ζ.2).toLinearMap.toContinuousLinearMap‖) * ‖F - F'‖ +
        ‖(J ζ.2).toLinearMap.toContinuousLinearMap -
          (J' ζ.2).toLinearMap.toContinuousLinearMap‖ * ‖F'‖ := by
  rw [show (endModelRotation q J ζ).comp F - (endModelRotation q J' ζ).comp F' =
      (endModelRotation q J ζ).comp (F - F') +
        (endModelRotation q J ζ - endModelRotation q J' ζ).comp F' by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)) <;>
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  · exact norm_endModelRotation_le q J ζ
  · exact norm_endModelRotation_sub_le q J J' ζ

/-- The rotation `a' + b' J_t` of the end model has the right inverse `a' - b' J_t`, the rotation of
the end model of the opposite loop `-J_t`, for the unit tangent `(a', b')` of the end chart
(`TauCeti.Floer.endUnitTangent`). -/
@[simp]
theorem endModelRotation_comp_endModelRotation_neg (q : Puncture)
    (J : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    (endModelRotation q J ζ).comp (endModelRotation q (fun t ↦ -J t) ζ) =
      ContinuousLinearMap.id ℝ V := by
  rw [endModelRotation_eq_rotation, endModelRotation_eq_rotation]
  exact (positiveEndBandChart q).rotation_comp_rotation_neg _ ζ

/-- The rotation `a' + b' J_t` of the end model has the left inverse `a' - b' J_t`, the rotation of
the end model of the opposite loop `-J_t`, for the unit tangent `(a', b')` of the end chart
(`TauCeti.Floer.endUnitTangent`). -/
@[simp]
theorem endModelRotation_neg_comp_endModelRotation (q : Puncture)
    (J : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    (endModelRotation q (fun t ↦ -J t) ζ).comp (endModelRotation q J ζ) =
      ContinuousLinearMap.id ℝ V := by
  rw [endModelRotation_eq_rotation, endModelRotation_eq_rotation]
  exact (positiveEndBandChart q).rotation_neg_comp_rotation _ ζ

/-- **Rotating a first-order operator by the end model.** If the operator of an essentially bounded
coefficient field `N` on a space of jets mapped in by `ι` is Fredholm, then so is the operator of
`N` followed by the rotation `a' + b' L_ζ(t)` of the end model, for a field `L_ζ` of loops of
almost complex structures whose rotations and those of `-L_ζ` are essentially bounded, and the two
operators have the same index: the rotation is invertible on both sides. -/
theorem isFredholm_and_index_jetOperator_endModelRotation_comp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure (ℝ × ℝ)} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (q : Puncture)
    {L : ℝ × ℝ → ℝ → AlmostComplexStructure V} {N : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hL : MemLp (fun ζ ↦ endModelRotation q (L ζ) ζ) ∞ μ)
    (hL' : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -L ζ t) ζ) ∞ μ) (hN : MemLp N ∞ μ)
    {ι : X →L[ℝ] Lp (V × V × V) p μ} (h : ((jetOperator p μ N).comp ι).IsFredholm) :
    ((jetOperator p μ fun ζ ↦ (endModelRotation q (L ζ) ζ).comp (N ζ)).comp ι).IsFredholm ∧
      ((jetOperator p μ fun ζ ↦ (endModelRotation q (L ζ) ζ).comp (N ζ)).comp ι).index =
        ((jetOperator p μ N).comp ι).index :=
  ⟨isFredholm_jetOperator_comp_comp hL hL' hN
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
      (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ) h,
    index_jetOperator_comp_comp hL hL' hN
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
      (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ) ι⟩

/-- The **coefficient field of the end model** of the end `q`, for loops `J_t` of almost complex
structures and `S_t` of endomorphisms: at `ζ = (s, t)`, the coefficient field of the stationary
cylinder operator `∂s + J_t (∂t - S_t)` followed by the rotation `r⁻¹ (a + b J_t)` of
`TauCeti.Floer.endModelRotation`. Far out on an end of a Floer pair of pants, the linearized
operator read in the positive end chart converges to it
(`SymplecticForm.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt`). -/
def endModelCoeff (q : Puncture) (J : ℝ → AlmostComplexStructure V) (S : ℝ → V →L[ℝ] V)
    (ζ : ℝ × ℝ) : V × V × V →L[ℝ] V :=
  (endModelRotation q J ζ).comp (stationaryJetCoeff J S ζ)

theorem endModelCoeff_def (q : Puncture) (J : ℝ → AlmostComplexStructure V)
    (S : ℝ → V →L[ℝ] V) (ζ : ℝ × ℝ) :
    endModelCoeff q J S ζ = (endModelRotation q J ζ).comp (stationaryJetCoeff J S ζ) :=
  (rfl)

/-- **The end model is translation invariant**: its coefficient field depends only on the
angular coordinate. -/
theorem endModelCoeff_eq_of_snd_eq (q : Puncture) (J : ℝ → AlmostComplexStructure V)
    (S : ℝ → V →L[ℝ] V) {ζ ζ' : ℝ × ℝ} (h : ζ.2 = ζ'.2) :
    endModelCoeff q J S ζ = endModelCoeff q J S ζ' := by
  rw [endModelCoeff_def, endModelCoeff_def, endModelRotation_eq_of_snd_eq q J h,
    stationaryJetCoeff_eq_of_snd_eq h]

/-- For continuous loops `J_t` and `S_t`, the coefficient field of the end model is essentially
bounded on the strip. -/
theorem memLp_endModelCoeff (q : Puncture) {J : ℝ → AlmostComplexStructure V}
    {S : ℝ → V →L[ℝ] V} (hJ : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : Continuous S) : MemLp (endModelCoeff q J S) ∞ stripMeasure :=
  memLp_top_of_eq_comp_snd (((continuous_endModelRotation q hJ).clm_comp
    (continuous_stationaryJetCoeff hJ hS)).comp (continuous_const.prodMk continuous_id))
    fun _ ↦ endModelCoeff_eq_of_snd_eq q J S rfl

/-- **The end model is uniformly continuous in the angle.** For continuous loops `L_t` and `S_t` of
period one and every `η > 0`, two points of the strip whose angular coordinates `t`, `t'` have
images `exp (2π i t)`, `exp (2π i t')` within `δ` on the circle have unit tangents of the end chart,
and end models, within `η`. -/
theorem exists_pos_forall_norm_endModelCoeff_sub_lt (q : Puncture)
    {L : ℝ → AlmostComplexStructure V}
    {S : ℝ → V →L[ℝ] V} (hL : Continuous fun t ↦ (L t).toLinearMap.toContinuousLinearMap)
    (hS : Continuous S) (hLp : Periodic L 1) (hSp : Periodic S 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ζ ζ' : ℝ × ℝ,
      ‖(Circle.exp (2 * π * ζ.2) : ℂ) - Circle.exp (2 * π * ζ'.2)‖ < δ →
        ‖endUnitTangent q ζ - endUnitTangent q ζ'‖ < η ∧
          ‖endModelCoeff q L S ζ - endModelCoeff q L S ζ'‖ < η := by
  -- Both depend only on `t`, through a continuous function of period one.
  set P : ℝ → (ℝ × ℝ) × (V × V × V →L[ℝ] V) :=
    fun t ↦ (endUnitTangent q (0, t), endModelCoeff q L S (0, t))
  have hGeq : endModelCoeff q L S =
      fun ζ ↦ (endModelRotation q L ζ).comp (stationaryJetCoeff L S ζ) :=
    funext fun ζ ↦ endModelCoeff_def q L S ζ
  have hPc : Continuous P := by
    refine ((continuous_endUnitTangent q).comp (continuous_const.prodMk continuous_id)).prodMk ?_
    rw [hGeq]
    exact ((continuous_endModelRotation q hL).clm_comp
      (continuous_stationaryJetCoeff hL hS)).comp (continuous_const.prodMk continuous_id)
  have hPp : Periodic P 1 := fun t ↦ by
    simp only [P, endUnitTangent_add_one, hGeq, endModelRotation_eq, hLp t]
    congr 2
    exact ContinuousLinearMap.ext fun v ↦ by simp only [stationaryJetCoeff_apply, hLp t, hSp t]
  obtain ⟨G, hGu, hGg⟩ := hPp.exists_uniformContinuous_eq_comp_circleExp one_ne_zero hPc
  simp only [div_one] at hGg
  obtain ⟨δ, hδ, hG⟩ := Metric.uniformContinuous_iff.1 hGu η hη
  refine ⟨δ, hδ, fun ζ ζ' h ↦ ?_⟩
  -- The metric of `Circle` is the subspace metric of `ℂ`.
  rw [← Circle.dist_eq_norm_coe_sub] at h
  have hd := hG h
  rw [← hGg, ← hGg, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hd
  rwa [endUnitTangent_eq_of_snd_eq q (ζ := ζ) (ζ' := (0, ζ.2)) rfl,
    endUnitTangent_eq_of_snd_eq q (ζ := ζ') (ζ' := (0, ζ'.2)) rfl,
    endModelCoeff_eq_of_snd_eq q L S (ζ := ζ) (ζ' := (0, ζ.2)) rfl,
    endModelCoeff_eq_of_snd_eq q L S (ζ := ζ') (ζ' := (0, ζ'.2)) rfl]

variable (q : Puncture) (J : ℝ → AlmostComplexStructure V) (S : ℝ → V →L[ℝ] V) in
/-- The **end model operator** of the end `q`: the first-order operator of
`TauCeti.Floer.endModelCoeff` on the cylinder, realized from `W^{1,2}(ℝ × S¹, V)` to
`L²(ℝ × S¹, V)`. -/
def endModelSobolevOperator : H1 V →L[ℝ] Lp V 2 stripMeasure :=
  (jetOperator 2 stripMeasure (endModelCoeff q J S)).comp (H1 V).subtypeL

variable (q : Puncture) (J : ℝ → AlmostComplexStructure V) (S : ℝ → V →L[ℝ] V) in
theorem endModelSobolevOperator_def :
    endModelSobolevOperator q J S =
      (jetOperator 2 stripMeasure (endModelCoeff q J S)).comp (H1 V).subtypeL :=
  (rfl)

/-- For continuous loops `J_t` and `S_t`, the end model operator acts pointwise on an `L²` jet
`x ∈ H1` by the coefficient field of the end model. -/
theorem coeFn_endModelSobolevOperator (q : Puncture) {J : ℝ → AlmostComplexStructure V}
    {S : ℝ → V →L[ℝ] V} (hJ : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : Continuous S) (x : H1 V) :
    endModelSobolevOperator q J S x =ᵐ[stripMeasure]
      fun z ↦ endModelCoeff q J S z ((x : Lp (V × V × V) 2 stripMeasure) z) :=
  coeFn_jetOperator (p := 2) (memLp_endModelCoeff q hJ hS) x

/-- **The end model is the stationary cylinder operator followed by a rotation.** For continuous
loops `J_t` and `S_t`, the end model operator is the realization of `∂s + J_t (∂t - S_t)` on
`W^{1,2}` followed by multiplication by the rotation `r⁻¹ (a + b J_t)` on `L²`. -/
theorem endModelSobolevOperator_eq_comp (q : Puncture) {J : ℝ → AlmostComplexStructure V}
    {S : ℝ → V →L[ℝ] V} (hJ : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : Continuous S) :
    endModelSobolevOperator q J S =
      Lp.operatorMultiplication 2 ((memLp_endModelRotation q hJ).toLp _) ∘L
        stationarySobolevOperator J S := by
  refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
  filter_upwards [coeFn_endModelSobolevOperator q hJ hS x,
    Lp.operatorMultiplication_ae ((memLp_endModelRotation q hJ).toLp _)
      (stationarySobolevOperator J S x),
    (memLp_endModelRotation q hJ).coeFn_toLp, coeFn_stationarySobolevOperator hJ hS x]
    with z h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, h₄, endModelCoeff_def,
    ContinuousLinearMap.comp_apply]

/-- **The end model is invertible exactly when the stationary cylinder operator is.** For
continuous loops `J_t` and `S_t`, the end model operator
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` is an isomorphism if and only if the realization of the
stationary cylinder operator `∂s + J_t (∂t - S_t)` is, since multiplication by the rotation
`r⁻¹ (a + b J_t)`, which depends continuously on `t` alone, is an isomorphism of `L²`. -/
theorem isInvertible_endModelSobolevOperator_iff (q : Puncture)
    {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}
    (hJ : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap) (hS : Continuous S) :
    (endModelSobolevOperator q J S).IsInvertible ↔
      (stationarySobolevOperator J S).IsInvertible := by
  have hR : Continuous fun t ↦ endModelRotation q J (0, t) :=
    (continuous_endModelRotation q hJ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨e, he⟩ := isInvertible_operatorMultiplication_comp_snd (p := 2) hR
    fun t ↦ isInvertible_endModelRotation q J (0, t)
  rw [endModelSobolevOperator_eq_comp q hJ hS,
    toLp_eq_toLp_comp_snd hR fun _ ↦ endModelRotation_eq_of_snd_eq q J rfl, ← he,
    ContinuousLinearMap.isInvertible_equiv_comp]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ}

/-- Along a continuous loop `x`, the derivatives `dX_{H'_q(t)}(x(t))` of the Hamiltonian vector
fields of a jointly `C²` end Hamiltonian form a continuous loop of endomorphisms. -/
theorem continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian (ω : SymplecticForm V)
    {q : Puncture} (hHs : ContDiff ℝ 2 (uncurry (H q))) {x : ℝ → V} (hxc : Continuous x) :
    Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t) :=
  (continuous_fderiv_slice_right
    (f := fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1)
      (contDiff_uncurry_positiveEndHamiltonian hHs))).comp (continuous_id.prodMk hxc)

/-- **The linearized operator of a pair of pants along an end chart.** Let `u` solve the Floer
equation for the pair-of-pants perturbation of period-one `C²` Hamiltonians `H_q` at the point
`w = φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, and let the cutoff `β` be `1` with
vanishing derivative at `w`. Then the coefficient field on conformal jets at `w`, composed with the
jet coefficient of the transfer along `φ'_q`, is `r⁻¹ (a + b J)` composed with the coefficient field
on jets at `ζ` of the linearized operator along `u ∘ φ'_q` of the end datum `H'_q(t) dt`, where
`J = J(w, u w)`, `(a, b) = dφ'_q (1, 0)` and `r` is the conformal scale of the chart. -/
theorem floerConformalJetCoeff_positiveEndChart_comp_transferCoeff (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) {q : Puncture} (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hβ : β (positiveEndChart q ζ) = 1) (hdβ : fderiv ℝ β (positiveEndChart q ζ) = 0) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight β ζ) =
      ((positiveEndChartScale q ζ)⁻¹ •
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
            (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J (positiveEndChart q ζ)
              (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap)).comp
        (ω.floerJetCoeff
          (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q) ζ) := by
  have hr := positiveEndChartScale_pos q ζ
  have hρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
  -- The Jacobian of the chart is `a² + b² = r²`.
  have hdet := sq_positiveEndChartScale_eq_sq_add_sq q ζ
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, floerConformalJetCoeff_apply,
    ConformalBandChart.transferCoeff_apply, positiveEndBandChart_chart, positiveEndBandChart_scale,
    floerJetCoeff_apply, Function.comp_apply, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, hβ, hdβ, zero_apply, mul_zero, zero_smul, zero_add, one_mul,
    ω.floerLinearizationCoeff_comp_positiveEndChart_apply hH hHs hζ hu hfl v.1, map_smul,
    LinearMap.coe_toContinuousLinearMap', smul_smul]
  set L := J (positiveEndChart q ζ) (u (positiveEndChart q ζ))
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  set r := positiveEndChartScale q ζ
  set ρ := √(cylindricalWeight (positiveEndChart q ζ))
  -- The zeroth-order term is `(a + b J) (a - b J) c = (a² + b²) c = r² c`.
  rw [map_add L.toLinearMap _ (a • _ - b • L.toLinearMap _), smul_add a, smul_add b,
    add_add_add_comm, L.smul_add_smul_apply_smul_sub_smul, ← hdet]
  -- The weight factor cancels, and `r⁻¹ r² = r`.
  rw [show ρ⁻¹ * (r * (ρ * 1)) = r by field_simp, sq, mul_smul, smul_add r⁻¹,
    inv_smul_smul₀ hr.ne']
  congr 1
  simp only [map_add, map_smul, L.apply_apply]
  module

/-- **The linearized operator of a pair of pants along an end chart, off solutions.** Let `u` be
differentiable at the point `w = φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, where the
perturbation is the pair-of-pants perturbation of period-one `C²` Hamiltonians `H_q`, and let the
cutoff `β` be `1` with vanishing derivative at `w`. The coefficient field on conformal jets at
`w`, composed with the jet coefficient of the transfer along `φ'_q`, differs from
`r⁻¹ (a + b J)` composed with the coefficient field on jets at `ζ` of the linearized operator
along `u ∘ φ'_q` of the end datum `H'_q(t) dt` by at most `(1 + ‖J‖)² ‖dJ‖ ‖F_end‖`, where
`J = J(w, u w)`, `dJ` is the target derivative of `J(w, ·)` at `u w`, `F_end` is the Floer
operator of the end datum along `u ∘ φ'_q` at `ζ`, `(a, b) = dφ'_q (1, 0)` and `r` is the
conformal scale of the chart. Where `u` solves the Floer equation the two agree
(`TauCeti.SymplecticForm.floerConformalJetCoeff_positiveEndChart_comp_transferCoeff`). -/
theorem norm_floerConformalJetCoeff_positiveEndChart_comp_transferCoeff_sub_le
    (ω : SymplecticForm V) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hβ : β (positiveEndChart q ζ) = 1) (hdβ : fderiv ℝ β (positiveEndChart q ζ) = 0) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight β ζ) -
        ((positiveEndChartScale q ζ)⁻¹ •
            ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
              (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J (positiveEndChart q ζ)
                (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap)).comp
          (ω.floerJetCoeff
            (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q)
            ζ)‖ ≤
      (1 + ‖(J (positiveEndChart q ζ)
          (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
          (u (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator
          (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q)
          ζ‖ := by
  have hr := positiveEndChartScale_pos q ζ
  have hρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
  have hdet := sq_positiveEndChartScale_eq_sq_add_sq q ζ
  have ha := abs_fst_fderiv_positiveEndChart_le q ζ
  have hb := abs_snd_fderiv_positiveEndChart_le q ζ
  have hCe := ω.floerLinearizationCoeff_comp_positiveEndChart_eq_sub (J := J) hH hHs hζ hu
  rw [stdComplexLineReal] at hCe
  set L := J (positiveEndChart q ζ) (u (positiveEndChart q ζ)) with hL_def
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 with ha_def
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 with hb_def
  set r := positiveEndChartScale q ζ with hr_def
  set ρ := √(cylindricalWeight (positiveEndChart q ζ)) with hρ_def
  set C := ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
    (positiveEndChart q ζ)
  set F := ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
    (positiveEndChart q ζ)
  set Fe := ω.floerOperator
    (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q) ζ
  set dJ := fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
    (u (positiveEndChart q ζ))
  set ℓ := ‖L.toLinearMap.toContinuousLinearMap‖
  -- Off solutions the difference is `r⁻¹ b (a + b J) (dJ(·) F)`, since `(a + b J) (a - b J) = r²`.
  have hD (v : V × V × V) :
      ((ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight β ζ) -
        (r⁻¹ • (a • ContinuousLinearMap.id ℝ V + b • L.toLinearMap.toContinuousLinearMap)).comp
          (ω.floerJetCoeff
            (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q)
            ζ)) v = (r⁻¹ * b) • (a • dJ v.1 F + b • L (dJ v.1 F)) := by
    have hCv := congrArg (fun A : V →L[ℝ] V ↦ A v.1) hCe
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap'] at hCv
    simp only [sub_apply, ContinuousLinearMap.comp_apply, floerConformalJetCoeff_apply,
      ConformalBandChart.transferCoeff_apply, positiveEndBandChart_chart,
      positiveEndBandChart_scale, floerJetCoeff_apply, hβ, hdβ, Function.comp_apply, smul_apply,
      add_apply, ContinuousLinearMap.id_apply, zero_apply, mul_zero, zero_smul, zero_add,
      one_mul, mul_one, LinearMap.coe_toContinuousLinearMap', hCv, map_add, map_sub, map_smul]
    simp only [← hL_def, ← ha_def, ← hb_def, ← hr_def, ← hρ_def, L.apply_apply, smul_smul]
    -- The weight factor cancels, and `r⁻¹ (a² + b²) = r`.
    rw [show ρ⁻¹ * (r * ρ) = r⁻¹ * (a ^ 2 + b ^ 2) by rw [← hdet]; field_simp]
    module
  -- The Floer operator in the coordinate of `ℂ` is `r⁻² (a + b J) F_end`.
  have hF : r * ‖F‖ ≤ (1 + ℓ) * ‖Fe‖ :=
    ω.positiveEndChartScale_mul_norm_floerOperator_le hH hHs hζ hu
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hD]
  have hX : ‖dJ v.1 F‖ ≤ ‖dJ‖ * ‖F‖ * ‖v‖ := by
    calc ‖dJ v.1 F‖ ≤ ‖dJ v.1‖ * ‖F‖ := (dJ v.1).le_opNorm F
      _ ≤ ‖dJ‖ * ‖v.1‖ * ‖F‖ := by gcongr; exact dJ.le_opNorm v.1
      _ ≤ ‖dJ‖ * ‖v‖ * ‖F‖ := by gcongr; exact norm_fst_le v
      _ = ‖dJ‖ * ‖F‖ * ‖v‖ := by ring
  have hLX : ‖L (dJ v.1 F)‖ ≤ ℓ * ‖dJ v.1 F‖ :=
    L.toLinearMap.toContinuousLinearMap.le_opNorm _
  calc ‖(r⁻¹ * b) • (a • dJ v.1 F + b • L (dJ v.1 F))‖
      ≤ (r⁻¹ * |b|) * (|a| * ‖dJ v.1 F‖ + |b| * (ℓ * ‖dJ v.1 F‖)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr]
        gcongr
        refine (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs]) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
    _ ≤ (r⁻¹ * r) * (r * ‖dJ v.1 F‖ + r * (ℓ * ‖dJ v.1 F‖)) := by gcongr
    _ = (1 + ℓ) * (r * ‖dJ v.1 F‖) := by field_simp
    _ ≤ (1 + ℓ) * (‖dJ‖ * (r * ‖F‖) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc r * ‖dJ v.1 F‖ ≤ r * (‖dJ‖ * ‖F‖ * ‖v‖) := by gcongr
          _ = ‖dJ‖ * (r * ‖F‖) * ‖v‖ := by ring
    _ ≤ (1 + ℓ) * (‖dJ‖ * ((1 + ℓ) * ‖Fe‖) * ‖v‖) := by gcongr
    _ = (1 + ℓ) ^ 2 * ‖dJ‖ * ‖Fe‖ * ‖v‖ := by ring

/-- **Reading a chart estimate with the structures of the end datum.** Let `X` be a jet
coefficient at the point `φ'_q(ζ)` of the end `q`, where the structures `J` are `J_q(t)`, and let
`H_{(s, t)}` be a cylinder Hamiltonian. If `X` differs from `r⁻¹ (a + b J)` composed with the
coefficient field on jets at `ζ` of the datum `(J ∘ φ'_q, 0, H)` along `f ∘ φ'_q` by at most
`(1 + ‖J‖)² ‖dJ‖` times the Floer operator of that datum, as the chart estimates of the
pair-of-pants perturbations give, then the same holds with the rotation `a' + b' J_t(f ∘ φ'_q)` of
the end chart and the datum `(J_t, 0, H)`. Both data only matter at `ζ`. -/
theorem norm_sub_endModelRotation_comp_floerJetCoeff_le_of_chart (ω : SymplecticForm V)
    {q : Puncture} {Jq : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Hv : ℝ × ℝ → V → ℝ} {ζ : ℝ × ℝ}
    (hJ : J (positiveEndChart q ζ) = Jq ζ.2) {f : ℝ × ℝ → V} {X : V × V × V →L[ℝ] V}
    (h : ‖X - ((positiveEndChartScale q ζ)⁻¹ •
            ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
              (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J (positiveEndChart q ζ)
                (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap)).comp
          (ω.floerJetCoeff
            (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ)‖ ≤
      (1 + ‖(J (positiveEndChart q ζ)
          (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
          (f (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator
          (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ‖) :
    ‖X - (endModelRotation q (fun t ↦ Jq t (f (positiveEndChart q (ζ.1, t)))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ)‖ ≤
      (1 + ‖(Jq ζ.2 (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Jq ζ.2 y).toLinearMap.toContinuousLinearMap)
          (f (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ‖ := by
  rw [hJ] at h
  have e₁ : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ =
      ω.floerJetCoeff
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ :=
    ω.floerJetCoeff_congr_data _ (by simp only [hJ]) rfl rfl
  have e₂ : ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ =
      ω.floerOperator
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv (f ∘ positiveEndChart q) ζ :=
    ω.floerOperator_congr_data _ (by simp only [hJ]) rfl rfl
  rw [e₁, e₂, endModelRotation_def]
  simpa only [Prod.mk.eta] using h

/-- **Pointwise comparison with an end model.** Let the Floer data at the point `w = φ'_q(ζ)` of the
end `q`, with `ζ = (s, t)` and `s ≥ 2`, be the structures `J_q(t)` and the pair-of-pants
perturbation of period-one `C²` Hamiltonians `H_q`, let `u` be differentiable and solve the Floer
equation at `w`, and let the cutoff `β` be `1` with vanishing derivative at `w`. For a loop `x` and
a loop `S_t` of endomorphisms, the coefficient field on conformal jets at `w`, composed with the jet
coefficient of the transfer along `φ'_q`, differs from the end model
`TauCeti.Floer.endModelCoeff`, `r⁻¹ (a + b J_q(t, x(t)))` composed with the coefficient field `M` of
the stationary cylinder operator `∂s + J_q(t, x(t)) (∂t - S_t)`, by at most
`(1 + ‖J_q(t, u w)‖) ‖F - M‖ + ‖J_q(t, u w) - J_q(t, x(t))‖ ‖M‖`, where `F` is the coefficient field
on jets at `ζ` of the linearized operator along `u ∘ φ'_q` of the end datum `H'_q(t) dt`,
`(a, b) = dφ'_q (1, 0)` and `r` is the conformal scale of the chart. -/
theorem norm_floerConformalJetCoeff_comp_transferCoeff_sub_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) {q : Puncture} (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJz : J (positiveEndChart q ζ) = Jq ζ.2)
    (hKs : Ks (positiveEndChart q ζ) = fun x ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x 1)
    (hKt : Kt (positiveEndChart q ζ) = fun x ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x Complex.I)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hβ : β (positiveEndChart q ζ) = 1) (hdβ : fderiv ℝ β (positiveEndChart q ζ) = 0)
    (x : ℝ → V) (S : ℝ → V →L[ℝ] V) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight β ζ) -
        endModelCoeff q (fun t ↦ Jq t (x t)) S ζ‖ ≤
      (1 + ‖(Jq ζ.2 (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) *
          ‖ω.floerJetCoeff (fun w y ↦ (Jq w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) ζ -
            Floer.stationaryJetCoeff (fun t ↦ Jq t (x t)) S ζ‖ +
        ‖(Jq ζ.2 (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap -
            (Jq ζ.2 (x ζ.2)).toLinearMap.toContinuousLinearMap‖ *
          ‖Floer.stationaryJetCoeff (fun t ↦ Jq t (x t)) S ζ‖ := by
  rw [ω.perturbedFDeriv_congr u
    (Ks' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    hKs hKt] at hfl
  rw [ω.floerConformalJetCoeff_congr_data _ u rfl
    (Ks' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    hKs hKt,
    ω.floerConformalJetCoeff_positiveEndChart_comp_transferCoeff hH hHs hζ hu hfl hβ hdβ,
    ω.floerJetCoeff_congr_data (u ∘ positiveEndChart q)
      (J' := fun w y ↦ (Jq w.2 y).toLinearMap.toContinuousLinearMap) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ positiveEndHamiltonian H q w.2) (by simp only [hJz]) rfl rfl, hJz,
    endModelCoeff_def, endModelRotation_def]
  -- Split the difference into the change of operator and the change of rotation.
  exact norm_endModelRotation_comp_sub_comp_le q (fun _ ↦ Jq ζ.2 (u (positiveEndChart q ζ)))
    (fun t ↦ Jq t (x t)) ζ _ _

/-- **The end model of the linearized operator of a pair of pants.** Let `(J, K_s, K_t)` be Floer
data on the pair of pants which beyond a height `T` of the end `q`, read in the positive end chart
`φ'_q`, are the structures `J_q(t)` of a `C¹` family and the pair-of-pants perturbation of
period-one Hamiltonians `H_q` with `H_q` jointly `C²`, and let `u` be differentiable and solve the
Floer equation there. Let the loops of `u ∘ φ'_q` converge uniformly to a continuous loop `x`,
with slice defect `∂t (u ∘ φ'_q) - X_{H'_q}(u ∘ φ'_q)` tending
uniformly to zero, and let the cutoff `β` be `1` with vanishing derivative beyond the height `T`.
Then for every `ε > 0` and every sufficiently large `s`, at every `t ∈ [0, 1]`, the coefficient
field on conformal jets at `φ'_q(s, t)`, composed with the jet coefficient of the transfer along
`φ'_q`, is within `ε` of the end model `TauCeti.Floer.endModelCoeff`: `r⁻¹ (a + b J_q(t, x(t)))`
composed with the coefficient field of the stationary cylinder operator
`∂s + J_q(t, x(t)) (∂t - dX_{H'_q(t)}(x(t)))`, where
`(a, b) = dφ'_q (1, 0)` and `r` is the conformal scale of the chart at `(s, t)`. -/
theorem eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ} {T : ℝ}
    (hJend : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    (hKend : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x 1) ∧
      Kt (positiveEndChart q ζ) = fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x Complex.I)
    (hu : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hβ : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 →
      β (positiveEndChart q ζ) = 1 ∧ fderiv ℝ β (positiveEndChart q ζ) = 0)
    {x : ℝ → V} (hxc : Continuous x)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart q (s, t))).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight β (s, t)) -
        endModelCoeff q (fun t ↦ Jq t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (s, t)‖ < ε := by
  set Jc : ℝ × V → V →L[ℝ] V := fun p ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap
  set S : ℝ → V →L[ℝ] V :=
    fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t)
  have hJx : Continuous fun t ↦ Jc (t, x t) := hJq.continuous.comp (continuous_id.prodMk hxc)
  have hS : Continuous S :=
    ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian hHs hxc
  -- The model and the structure along the orbit are bounded over a period.
  obtain ⟨BM, hBM⟩ := (isCompact_singleton.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1)
    (Floer.continuous_stationaryJetCoeff hJx hS).continuousOn
  obtain ⟨BJ, hBJ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hJx.continuousOn
  set B := |BJ| + |BM| + 2
  have hB : 0 < B := by positivity
  -- Far out, the structures along `u ∘ φ'_q` are uniformly close to those along the orbit, and
  -- the operator of the end datum is uniformly close to the stationary model.
  have hJu := Metric.tendstoUniformlyOn_iff.1 ((isCompact_Icc.image
    (continuous_id.prodMk hxc)).comp_tendstoUniformlyOn (g := Jc)
    (fun _ _ ↦ hJq.continuous.continuousAt) hux.graph) (min 1 (ε / (2 * B))) (by positivity)
  have hFM := ω.eventually_forall_norm_floerJetCoeff_sub_stationaryJetCoeff_lt hJq
    (contDiff_uncurry_positiveEndHamiltonian hHs) isCompact_Icc hxc.continuousOn hux hδ
    (by positivity : 0 < ε / (2 * B))
  filter_upwards [eventually_ge_atTop (max T 2), hJu, hFM] with s hs hsJ hsF t ht
  have hsT : T ≤ (s, t).1 := (le_max_left _ _).trans hs
  obtain ⟨hKsq, hKtq⟩ := hKend (s, t) hsT
  obtain ⟨hβ₁, hβ₂⟩ := hβ (s, t) hsT
  refine (ω.norm_floerConformalJetCoeff_comp_transferCoeff_sub_le hH
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) ((le_max_right _ _).trans hs)
    (hJend (s, t) hsT) hKsq hKtq (hu (s, t) hsT) (hfl (s, t) hsT) hβ₁ hβ₂ x S).trans_lt ?_
  have hJ' : ‖Jc (t, u (positiveEndChart q (s, t))) - Jc (t, x t)‖ < min 1 (ε / (2 * B)) := by
    simpa only [dist_eq_norm, norm_sub_rev, id_eq] using hsJ t ht
  -- The model at `(s, t)` is the model at `(0, t)`.
  have hM : ‖Floer.stationaryJetCoeff (fun t ↦ Jq t (x t)) S (s, t)‖ ≤ B := by
    rw [Floer.stationaryJetCoeff_eq_of_snd_eq (z := (s, t)) (z' := (0, t)) rfl]
    linarith [hBM (0, t) ⟨rfl, ht⟩, le_abs_self BM, abs_nonneg BJ]
  have hJu : 1 + ‖Jc (t, u (positiveEndChart q (s, t)))‖ ≤ B := by
    linarith [norm_le_norm_add_norm_sub' (Jc (t, u (positiveEndChart q (s, t)))) (Jc (t, x t)),
      hBJ t ht, (lt_min_iff.1 hJ').1, le_abs_self BJ, abs_nonneg BM]
  calc _ ≤ B * ‖_ - _‖ + ε / (2 * B) * B := by
        gcongr
        exact (lt_min_iff.1 hJ').2.le
    _ < B * (ε / (2 * B)) + ε / (2 * B) * B := by
        gcongr
        exact hsF t ht
    _ = ε := by field_simp; ring

section Nondegenerate

open scoped NNReal Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The end model at a nondegenerate orbit is invertible.** Let `x` be a one-periodic orbit of a
one-periodic, jointly `C³` time-dependent Hamiltonian `H` whose suspended vector field is globally
Lipschitz, with `x(0)` a nondegenerate fixed point of the time-one map, and let the structures
`J_t(x(t))` have a unitary frame: a `C²` one-periodic family of invertible maps `Φ_t : F → V` from
a finite-dimensional complex inner product space, carrying `Im ⟪·, ·⟫` to `ω` and `i` to
`J_t(x(t))`. Then for every end `q`, the end model operator of the loops `J_t(x(t))` and
`S_t = dX_{H_t}(x(t))` is an isomorphism `W^{1,2}(ℝ × S¹, V) ≃ L²(ℝ × S¹, V)`. -/
theorem isInvertible_endModelSobolevOperator_of_isNondegenerateFixedPt_of_frame
    (ω : SymplecticForm V) (q : Puncture) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Periodic H 1) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    {J : ℝ → V → AlmostComplexStructure V} {Φ : ℝ → F →L[ℝ] V} (hΦ : ContDiff ℝ 2 Φ)
    (hΦp : Periodic Φ 1) (hΦi : ∀ t, (Φ t).IsInvertible)
    (hΦω : ∀ t v w, ω (Φ t v) (Φ t w) = (inner ℂ v w).im)
    (hΦJ : ∀ t v, J t (x t) (Φ t v) = Φ t (Complex.I • v))
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (Floer.endModelSobolevOperator q (fun t ↦ J t (x t))
      fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)).IsInvertible := by
  have hst := ω.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame hX hH hHp hx
    hxp hΦ hΦp hΦi hΦω hΦJ (p := 2) le_rfl ENNReal.ofNat_ne_top hnd
  rw [floerSobolevOperator_def, floerJetCoeff_eq_stationaryJetCoeff ω J H hx,
    ← Floer.stationarySobolevOperator_def] at hst
  exact (Floer.isInvertible_endModelSobolevOperator_iff q
    (continuous_toContinuousLinearMap_of_frame hΦ hΦi hΦJ)
    (ω.continuous_fderiv_hamiltonianVectorField_comp (hH.of_le (by norm_num))
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt))).2 hst

end Nondegenerate

end TauCeti.SymplecticForm
