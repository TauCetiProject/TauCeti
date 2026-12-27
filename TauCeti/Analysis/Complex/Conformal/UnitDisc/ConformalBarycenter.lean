/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Boundary
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Conformal barycenters of measures on the circle

The conformal barycenter of a probability measure with null singletons on `Circle` is the unique
point `w` in the open unit disc satisfying
`∫ ζ : Circle, ((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ)) ∂μ = 0`.
In particular, singular measures and measures without full support are allowed.

Pushing a circle measure forward by a disc automorphism transports the interior zeros of its
field (`MeasureTheory.Measure.circleBarycenterField_map_smul_eq_zero_iff`).
Pushing the measure forward by circle inversion and conjugating `w` conjugates the field value
for every complex parameter `w` (`MeasureTheory.Measure.circleBarycenterField_map_inv`).

The integrand has norm at most one everywhere. Dominated convergence gives a continuous field,
whose boundary value is `-w` for probability measures. Since the boundary values point inward,
Brouwer's fixed-point theorem yields an interior zero via
`ContinuousOn.exists_mem_ball_eq_zero_of_not_sameRay`.
Uniqueness uses the native disc automorphism action and the identity
`‖x - y‖² = 2 * Re (conj c * (x - y))` when `y = (x - c) / (1 - conj c * x)` on the circle.
The comparison of equal boundary means is
`Complex.UnitDisc.ae_unitDiscAutEquivProd_symm_mul_smul_eq_of_integral_eq`.
For an infinite measure with null singletons, the totalized Bochner field is identically zero
because its integrand is not integrable. Existence holds for every measure with null singletons,
including zero and infinite measures under this convention. Uniqueness concerns nonzero finite
measures, for which the integrands are integrable.

## Source notes

Adrien Douady and Clifford J. Earle, *Conformally natural extension of homeomorphisms of the
circle*, Acta Mathematica 157 (1986), 23–48,
[DOI 10.1007/BF02392590](https://doi.org/10.1007/BF02392590), §2, equation (2.3), Proposition 1
and Definition. The paper's vector field `ξ_μ(w)` is `1 - ‖w‖²` times the integral used here,
so its zeros in the open unit disc coincide with those of
`MeasureTheory.Measure.circleBarycenterField`.

Related Lean statements appear in
[DouadyEarle/Basic.lean, lines 2205, 2804 and 2930](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/Basic.lean#L2205)
and [Extension.lean, line 207](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/Extension.lean#L207).
Those results concern angular density families or circle-homeomorphism pushforwards of Poisson
measure; they do not state the arbitrary-measure result proved here.

The recorded source is Wu Xiaobin's public
[Li-Zhong-QC-formalization archive](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2),
copyright 2026 Wu Xiaobin, distributed under its
[complete root Apache-2.0 license](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LICENSE).
The public adaptation retains its
[source-chain notice](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/PROVENANCE_EXTENSION.md#L57),
[DouadyEarle provenance](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/UPSTREAM_PROVENANCE.md)
and [complete archive license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/LICENSE).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace MeasureTheory.Measure

/-- The conformal-barycenter field of a measure on the unit circle, defined by its complex
Bochner integral. -/
noncomputable def circleBarycenterField (μ : Measure Circle) (w : ℂ) : ℂ :=
  ∫ ζ : Circle, ((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ)) ∂μ

/-- The defining integral formula for the conformal-barycenter field at a complex parameter. -/
theorem circleBarycenterField_def (μ : Measure Circle) (w : ℂ) :
    μ.circleBarycenterField w =
      ∫ ζ : Circle, ((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ)) ∂μ := by
  rfl

/-- Circle inversion conjugates the conformal-barycenter field at conjugate parameters. -/
theorem circleBarycenterField_map_inv (μ : Measure Circle) (w : ℂ) :
    (μ.map Inv.inv).circleBarycenterField (conj w) = conj (μ.circleBarycenterField w) := by
  rw [circleBarycenterField_def, circleBarycenterField_def, measurableEmbedding_inv.integral_map,
    ← integral_conj]
  simp only [Circle.coe_inv_eq_conj, map_div₀, map_sub, map_one, map_mul]

end MeasureTheory.Measure

namespace Complex

/-- Away from the point `w = ζ`, the conformal-barycenter integrand has norm one. -/
theorem norm_circleBarycenter_integrand (w : ℂ) {ζ : Circle} (hζ : (ζ : ℂ) ≠ w) :
    ‖((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ))‖ = 1 := by
  rw [norm_div, Complex.norm_one_sub_conj_mul_comm,
    Complex.norm_one_sub_conj_mul ζ.norm_coe, norm_sub_rev]
  exact div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hζ.symm))

/-- The conformal-barycenter integrand has norm at most one at every complex parameter. -/
theorem norm_circleBarycenter_integrand_le_one (w : ℂ) (ζ : Circle) :
    ‖((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ))‖ ≤ 1 := by
  by_cases hζ : (ζ : ℂ) = w
  · simp only [hζ, sub_self, zero_div, norm_zero, zero_le_one]
  · exact (w.norm_circleBarycenter_integrand hζ).le

private theorem measurable_circleBarycenter_integrand (w : ℂ) :
    Measurable (fun ζ : Circle ↦ ((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ))) :=
  (Circle.measurable_coe.sub measurable_const).div
    (measurable_const.sub (measurable_const.mul Circle.measurable_coe))

end Complex

namespace MeasureTheory.Measure

/-- The conformal-barycenter integrand is integrable against every finite circle measure. -/
theorem integrable_circleBarycenter_integrand (μ : Measure Circle) [IsFiniteMeasure μ] (w : ℂ) :
    Integrable (fun ζ : Circle ↦ ((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ))) μ := by
  apply Integrable.of_bound (measurable_circleBarycenter_integrand w).aestronglyMeasurable 1
  exact ae_of_all _ w.norm_circleBarycenter_integrand_le_one

/-- The conformal-barycenter field of a circle measure with null singletons is continuous on
the complex plane. -/
theorem continuous_circleBarycenterField (μ : Measure Circle) [NullSingletonClass μ] :
    Continuous μ.circleBarycenterField := by
  unfold circleBarycenterField
  have hnorm (w : ℂ) :
      ∀ᵐ ζ : Circle ∂μ, ‖((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ))‖ = 1 := by
    have hne : ∀ᵐ ζ : Circle ∂μ, (ζ : ℂ) ≠ w := by
      by_cases hw : ‖w‖ = 1
      · filter_upwards [μ.ae_ne (⟨w, mem_sphere_zero_iff_norm.2 hw⟩ : Circle)] with ζ hζ
        exact Subtype.coe_injective.ne hζ
      · exact ae_of_all _ fun ζ h ↦ hw (h ▸ ζ.norm_coe)
    exact hne.mono fun _ hζ ↦ w.norm_circleBarycenter_integrand hζ
  by_cases hμ : IsFiniteMeasure μ
  · have : IsFiniteMeasure μ := hμ
    refine continuous_iff_continuousAt.2 fun w ↦ continuousAt_of_dominated
      (bound := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun z ↦ (measurable_circleBarycenter_integrand z).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ae_of_all _ z.norm_circleBarycenter_integrand_le_one)
      (integrable_const _) ?_
    filter_upwards [hnorm w] with ζ hζ
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    intro hd
    simp only [hd, div_zero, norm_zero] at hζ
    exact zero_ne_one hζ
  · have hzero (w : ℂ) :
        ∫ ζ : Circle, ((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ)) ∂μ = 0 := by
      apply integral_undef
      intro hi
      exact hμ ((integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1
        (hi.norm.congr (hnorm w)))
    simpa only [hzero] using (continuous_const : Continuous (fun _ : ℂ ↦ (0 : ℂ)))

/-- At a boundary point of zero mass, the conformal-barycenter field is minus the total mass
times that boundary point. -/
theorem circleBarycenterField_coe (μ : Measure Circle) (ζ : Circle) (hμ : μ {ζ} = 0) :
    μ.circleBarycenterField (ζ : ℂ) = μ.real univ • (-(ζ : ℂ)) := by
  unfold circleBarycenterField
  trans ∫ _ : Circle, -(ζ : ℂ) ∂μ
  · apply integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with ξ hξ
    have hd : 1 - conj (ζ : ℂ) * (ξ : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, Complex.norm_one_sub_conj_mul ζ.norm_coe, norm_ne_zero_iff]
      exact sub_ne_zero.2 (Subtype.coe_injective.ne hξ)
    rw [← TauCeti.blaschkeFactor_eq_div ζ.norm_coe.le hd,
      TauCeti.blaschkeFactor_of_norm_eq_one ζ.norm_coe]
  · exact integral_const _

end MeasureTheory.Measure

namespace TauCeti

/-- A disc automorphism fixing almost every boundary point of a nonzero circle measure with
null singletons is the identity. -/
theorem eq_one_of_ae_unitDiscAut_smul_circle_eq (e : unitDiscAut) (μ : Measure Circle)
    [NeZero μ] [NullSingletonClass μ] (he : ∀ᵐ ζ : Circle ∂μ, e • ζ = ζ) : e = 1 := by
  have hB : 2 < {ζ : Circle | e • ζ = ζ}.encard := by
    by_contra! h
    have hf := finite_of_encard_le_coe h
    obtain ⟨ζ, hζ, hζ'⟩ := (he.and (hf.countable.ae_notMem μ)).exists
    exact hζ' hζ
  have heB : e ∈ fixingSubgroup unitDiscAut {ζ : Circle | e • ζ = ζ} :=
    (mem_fixingSubgroup_iff _).2 fun _ hζ ↦ hζ
  rw [fixingSubgroup_unitDiscAut_circle_eq_bot_of_two_lt_encard hB] at heB
  exact Subgroup.mem_bot.1 heB

/-- The integral of the boundary action of a disc automorphism is its rotation parameter
times the conformal-barycenter field evaluated at its centre parameter. -/
theorem integral_unitDiscAut_smul_circle (e : unitDiscAut) (μ : Measure Circle) :
    ∫ ζ : Circle, ((e • ζ : Circle) : ℂ) ∂μ =
      ((unitDiscAutEquivProd e).1 : ℂ) *
        μ.circleBarycenterField ((unitDiscAutEquivProd e).2 : ℂ) := by
  simp only [unitDiscAut_smul_circle_def, coe_unitDiscStandardAutomorphismBoundary,
    integral_const_mul, Measure.circleBarycenterField]

/-- If a disc automorphism sends `w` to the origin, its boundary mean against `μ` vanishes
exactly when the conformal-barycenter field of `μ` vanishes at `w`. -/
theorem integral_unitDiscAut_smul_circle_eq_zero_iff (e : unitDiscAut) (μ : Measure Circle)
    {w : Complex.UnitDisc} (he : e • w = 0) :
    (∫ ζ : Circle, ((e • ζ : Circle) : ℂ) ∂μ) = 0 ↔ μ.circleBarycenterField (w : ℂ) = 0 := by
  rw [integral_unitDiscAut_smul_circle,
    (unitDiscAutEquivProd_snd_eq_iff_smul_eq_zero e w).2 he]
  simp only [mul_eq_zero, Circle.coe_ne_zero, false_or]

/-- After pushforward by the disc automorphism `g`, the conformal-barycenter field vanishes
at `g • w` exactly when the original field vanishes at `w`. -/
theorem _root_.MeasureTheory.Measure.circleBarycenterField_map_smul_eq_zero_iff
    (μ : Measure Circle) (g : unitDiscAut) (w : UnitDisc) :
    (μ.map (g • ·)).circleBarycenterField ((g • w : UnitDisc) : ℂ) = 0 ↔
      μ.circleBarycenterField (w : ℂ) = 0 := by
  let f := unitDiscAutEquivProd.symm (1, g • w)
  have hf : f • (g • w) = 0 := unitDiscAutEquivProd_symm_smul_snd (1, g • w)
  have hfg : (f * g) • w = 0 := by simpa only [mul_smul] using hf
  rw [← integral_unitDiscAut_smul_circle_eq_zero_iff f _ hf,
    (measurableEmbedding_const_smul g).integral_map]
  simpa only [mul_smul] using integral_unitDiscAut_smul_circle_eq_zero_iff (f * g) μ hfg

/-- The boundary action of a disc automorphism is integrable against every finite circle
measure. -/
theorem integrable_unitDiscAut_smul_circle (e : unitDiscAut) (μ : Measure Circle)
    [IsFiniteMeasure μ] : Integrable (fun ζ : Circle ↦ ((e • ζ : Circle) : ℂ)) μ := by
  simpa only [unitDiscAut_smul_circle_def, coe_unitDiscStandardAutomorphismBoundary] using
    (μ.integrable_circleBarycenter_integrand ((unitDiscAutEquivProd e).2 : ℂ)).const_mul
      ((unitDiscAutEquivProd e).1 : ℂ)

/-- If the composite `unitDiscAutEquivProd.symm (1, c) * e` and `e` have the same boundary
mean for a finite circle measure, their boundary actions agree almost everywhere. -/
theorem _root_.Complex.UnitDisc.ae_unitDiscAutEquivProd_symm_mul_smul_eq_of_integral_eq
    (c : Complex.UnitDisc) (e : unitDiscAut) (μ : Measure Circle) [IsFiniteMeasure μ]
    (hmean : ∫ ζ : Circle, (((unitDiscAutEquivProd.symm (1, c) * e) • ζ : Circle) : ℂ) ∂μ =
      ∫ ζ : Circle, ((e • ζ : Circle) : ℂ) ∂μ) :
    ∀ᵐ ζ : Circle ∂μ, (unitDiscAutEquivProd.symm (1, c) * e) • ζ = e • ζ := by
  let f := unitDiscAutEquivProd.symm (1, c)
  let d (ζ : Circle) : ℂ := ((e • ζ : Circle) : ℂ) - (((f * e) • ζ : Circle) : ℂ)
  have hdint : Integrable d μ :=
    (integrable_unitDiscAut_smul_circle e μ).sub (integrable_unitDiscAut_smul_circle (f * e) μ)
  have hd : ∫ ζ, d ζ ∂μ = 0 := by
    dsimp only [d]
    rw [integral_sub (integrable_unitDiscAut_smul_circle e μ)
      (integrable_unitDiscAut_smul_circle (f * e) μ)]
    exact sub_eq_zero.2 hmean.symm
  have hid (ζ : Circle) : ‖d ζ‖ ^ 2 = 2 * (conj (c : ℂ) * d ζ).re := by
    simpa only [d, mul_smul, f, unitDiscAutEquivProd_symm_smul_circle] using
      c.norm_sub_unitDiscStandardAutomorphismBoundary_sq (e • ζ)
  have hisq : Integrable (fun ζ ↦ ‖d ζ‖ ^ 2) μ :=
    ((hdint.const_mul (conj (c : ℂ))).re.const_mul 2).congr
      (ae_of_all _ fun ζ ↦ (hid ζ).symm)
  have hsq : ∫ ζ, ‖d ζ‖ ^ 2 ∂μ = 0 := by
    calc
      _ = ∫ ζ, 2 * (conj (c : ℂ) * d ζ).re ∂μ := integral_congr_ae (ae_of_all _ hid)
      _ = 2 * (conj (c : ℂ) * ∫ ζ, d ζ ∂μ).re := by
        have hre : ∫ ζ, (conj (c : ℂ) * d ζ).re ∂μ =
            (∫ ζ, conj (c : ℂ) * d ζ ∂μ).re := by
          simpa only [RCLike.re_to_complex] using integral_re (hdint.const_mul (conj (c : ℂ)))
        rw [integral_const_mul, hre, integral_const_mul]
      _ = 0 := by rw [hd, mul_zero, Complex.zero_re, mul_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hisq).1 hsq] with ζ hζ
  have heq := (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hζ))).symm
  exact Circle.coe_injective heq

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- Two interior zeros of the conformal-barycenter field of a nonzero finite circle measure
with null singletons coincide. -/
theorem circleBarycenterField_eq_zero_unique (μ : Measure Circle) [IsFiniteMeasure μ]
    [NeZero μ] [NullSingletonClass μ] {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hza : μ.circleBarycenterField a = 0) (hzb : μ.circleBarycenterField b = 0) : a = b := by
  let a' := Complex.UnitDisc.mk a ha
  let b' := Complex.UnitDisc.mk b hb
  let e := unitDiscAutEquivProd.symm (1, a')
  let c : Complex.UnitDisc := e • b'
  let f := unitDiscAutEquivProd.symm (1, c)
  have he0 : e • a' = 0 := unitDiscAutEquivProd_symm_smul_snd (1, a')
  have he : ∫ ζ : Circle, ((e • ζ : Circle) : ℂ) ∂μ = 0 :=
    (integral_unitDiscAut_smul_circle_eq_zero_iff e μ he0).2 hza
  have hcomp0 : (f * e) • b' = 0 := by
    rw [mul_smul]
    exact unitDiscAutEquivProd_symm_smul_snd (1, c)
  have hfe : ∫ ζ : Circle, (((f * e) • ζ : Circle) : ℂ) ∂μ = 0 :=
    (integral_unitDiscAut_smul_circle_eq_zero_iff (f * e) μ hcomp0).2 hzb
  have heq : ∀ᵐ ζ : Circle ∂μ, (f * e) • ζ = e • ζ :=
    c.ae_unitDiscAutEquivProd_symm_mul_smul_eq_of_integral_eq e μ (hfe.trans he.symm)
  have hconj : e⁻¹ * f * e = 1 :=
    eq_one_of_ae_unitDiscAut_smul_circle_eq (e⁻¹ * f * e) μ (heq.mono fun ζ hζ ↦ by
      rw [mul_assoc, mul_smul, hζ, inv_smul_smul])
  have hf : f = 1 := by
    simpa only [mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one] using
      congrArg (fun g : unitDiscAut ↦ e * g * e⁻¹) hconj
  have hc : c = 0 := by
    have h : f • c = 0 := unitDiscAutEquivProd_symm_smul_snd (1, c)
    simpa only [hf, one_smul] using h
  have hab : a' = b' := by
    apply (MulAction.injective e)
    exact he0.trans hc.symm
  simpa only [a', b', Complex.UnitDisc.coe_mk] using
    congrArg ((↑) : Complex.UnitDisc → ℂ) hab

/-- Every circle measure with null singletons has an interior zero of its totalized
conformal-barycenter field. -/
theorem exists_circleBarycenterField_eq_zero (μ : Measure Circle) [NullSingletonClass μ] :
    ∃ w : ℂ, ‖w‖ < 1 ∧ μ.circleBarycenterField w = 0 := by
  by_cases hzero : μ.circleBarycenterField 0 = 0
  · exact ⟨0, by simp only [norm_zero, zero_lt_one], hzero⟩
  have hmass : 0 < μ.real univ :=
    (norm_pos_iff.mpr hzero).trans_le <| calc
      ‖μ.circleBarycenterField 0‖ = ‖∫ ζ : Circle, (ζ : ℂ) ∂μ‖ := by
        simp only [circleBarycenterField_def, map_zero, zero_mul, sub_zero, div_one]
      _ ≤ ∫ ζ : Circle, ‖(ζ : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
      _ = μ.real univ := by
        simp only [Circle.norm_coe, integral_const, smul_eq_mul, mul_one]
  -- State the boundary value in ℂ, independently of the proof used to lift `w` to `Circle`.
  have hboundary (w : ℂ) (hw : ‖w‖ = 1) :
      μ.circleBarycenterField w = μ.real univ • (-w) :=
    μ.circleBarycenterField_coe ⟨w, mem_sphere_zero_iff_norm.2 hw⟩ (measure_singleton _)
  have hbd (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) :
      ¬ SameRay ℝ (w - 0) (μ.circleBarycenterField w) := by
    rw [sub_zero, hboundary w (mem_sphere_zero_iff_norm.1 hw), smul_neg, ← neg_smul,
      sameRay_smul_right_iff]
    exact not_or.2 ⟨not_le.2 (neg_lt_zero.2 hmass), Metric.ne_of_mem_sphere hw one_ne_zero⟩
  obtain ⟨w, hw, hzero⟩ := μ.continuous_circleBarycenterField.continuousOn
    |>.exists_mem_ball_eq_zero_of_not_sameRay zero_le_one hbd
  exact ⟨w, mem_ball_zero_iff.1 hw, hzero⟩

/-- Every nonzero finite circle measure with null singletons has exactly one interior zero
of its conformal-barycenter field. -/
theorem existsUnique_circleBarycenterField_eq_zero (μ : Measure Circle) [IsFiniteMeasure μ]
    [NeZero μ] [NullSingletonClass μ] :
    ∃! w : ℂ, ‖w‖ < 1 ∧ μ.circleBarycenterField w = 0 := by
  obtain ⟨w, hw, hzero⟩ := μ.exists_circleBarycenterField_eq_zero
  exact ⟨w, ⟨hw, hzero⟩, fun z hz ↦
    μ.circleBarycenterField_eq_zero_unique hz.1 hw hz.2 hzero⟩

/-- Every atomless Borel probability measure on the unit circle has a unique interior zero
of its conformal-barycenter integral. -/
theorem existsUnique_circle_conformalBarycenter (μ : Measure Circle) [IsProbabilityMeasure μ]
    [NoAtoms μ] :
    ∃! w : ℂ, ‖w‖ < 1 ∧
      ∫ ζ : Circle, ((ζ : ℂ) - w) / (1 - conj w * (ζ : ℂ)) ∂μ = 0 := by
  let : NullSingletonClass μ := NoAtoms.nullSingletonClass
  simpa only [circleBarycenterField_def] using μ.existsUnique_circleBarycenterField_eq_zero

end MeasureTheory.Measure
