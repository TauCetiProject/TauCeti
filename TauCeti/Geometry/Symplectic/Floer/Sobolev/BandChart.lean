/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Equiv
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The linearized Floer operator on a punctured plane, read on the cylinder

Let `Φ` be a conformal band chart of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`), with
chart `φ`, conformal scale `r` and `(a, b) = dφ(ζ)(1, 0)`, which covers `U` up to its center and
leaves every compact subset of `U` at both ends of the cylinder, and let `ρ` be a weight on `U` with
`r √ρ ≥ c > 0` along the chart: a plane with one puncture, such as the capped surface `ℂ ∖ {1}`,
read through the cylinder coordinates of its puncture. Then `W^{1,2}_0(U, V)` is
`W^{1,2}(ℝ × S¹, V)` transferred along the chart (`TauCeti.ConformalBandChart.h1Equiv`). This file
shows that the linearized Floer operator on `U` is, through this identification, the linearized
Floer operator on the cylinder of the data read through the chart: the structures
`J(φ(ζ), ·)`, the pulled-back perturbation `φ^*K` (`TauCeti.Floer.perturbationPullback`) and the
map `u ∘ φ`.

* **Complex-linearity of the chart.** The derivative of the chart is a rotation followed by a
  dilation, so it is complex linear
  (`TauCeti.ConformalBandChart.isComplexLinearMap_fderiv_chart`): `φ` is holomorphic, and the
  laws of `TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback` apply to it.
* **The coefficient fields.** At a point `ζ` where `u` solves the Floer equation, the coefficient
  field of the conformal realization on `U` at `φ(ζ)`, composed with the jet coefficient of the
  transfer with the cutoff `1`, is `r⁻¹ (a + b J)` composed with the coefficient field of the
  linearized operator on the cylinder of the read data at `ζ`
  (`TauCeti.SymplecticForm.floerConformalJetCoeff_comp_transferCoeff`), where
  `J = J(φ(ζ), u(φ(ζ)))`. Since `φ` is holomorphic, the linearized operator of the read data is
  `(a - b J)` times the operator on `U` at `φ(ζ)`
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_perturbationPullback`), and
  `(a + b J)(a - b J) = r²`.
* **Fredholm property and index.** Multiplication by `r⁻¹ (a + b J)` is invertible, with inverse
  multiplication by `r⁻¹ (a - b J)`, both bounded when `J` is bounded along `u`. So if `u` solves
  the Floer equation on all of `U`, the realization
  `D_u : W^{1,2}_0(U, V) → L²(U, V)` (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) is
  Fredholm exactly when the realization `W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the read data
  (`TauCeti.SymplecticForm.floerSobolevOperator`) is
  (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_conformalBandChart`),
  and then the two have the same index
  (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_conformalBandChart`).

So the Fredholm theory of Floer problems on a plane with one puncture is that of Floer problems on
the cylinder, with the data read through the chart.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on the linearized operator and its behaviour under reparametrizations of the
  domain.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of Floer cylinders.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-- **The chart of a conformal band chart is holomorphic**: its derivative is complex linear for the
standard complex structure of `ℝ × ℝ`, since it is a rotation followed by a dilation. -/
theorem isComplexLinearMap_fderiv_chart (ζ : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ Φ.chart ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  rw [isComplexLinearMap_stdComplexLine_iff, ContinuousLinearMap.coe_coe, stdComplexLineImag_eq,
    stdComplexLineReal_eq, Φ.fderiv_chart_zero_one ζ]
  rfl

end ConformalBandChart

namespace SymplecticForm

open ConformalBandChart Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- **The linearized Floer operator on a domain read along a conformal band chart.** Let `u`
solve the Floer equation at the point `w = φ(ζ)` of the chart, with Hamiltonians differentiable
near `u(w)` and Hamiltonian vector fields differentiable at `u(w)`, and let `ρ(w) > 0`. Then the
coefficient field on conformal jets at `w`, composed with the jet coefficient of the transfer with
the cutoff `1`, is `r⁻¹ (a + b J)` composed with the coefficient field on jets at `ζ` of the
linearized operator along `u ∘ φ` of the data read through the chart: the structures
`J(φ(·), ·)` and the pulled-back perturbation `φ^*K`. Here `J = J(w, u(w))`,
`(a, b) = dφ(ζ)(1, 0)` and `r` is the conformal scale of the chart. -/
theorem floerConformalJetCoeff_comp_transferCoeff {ζ : ℝ × ℝ}
    (hρ : 0 < ρ (Φ.chart ζ)) (hu : DifferentiableAt ℝ u (Φ.chart ζ))
    (hKs : ∀ᶠ y in 𝓝 (u (Φ.chart ζ)), DifferentiableAt ℝ (Ks (Φ.chart ζ)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (Φ.chart ζ)), DifferentiableAt ℝ (Kt (Φ.chart ζ)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (Φ.chart ζ))) (u (Φ.chart ζ)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (Φ.chart ζ))) (u (Φ.chart ζ)))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
      (Φ.chart ζ) = 0) :
    (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) =
      ((Φ.scale ζ)⁻¹ •
          ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
            (fderiv ℝ Φ.chart ζ (1, 0)).2 •
              (J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap)).comp
        (ω.floerJetCoeff (fun ζ' y ↦ (J (Φ.chart ζ') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart) ζ) := by
  have hr := Φ.scale_pos ζ
  have hs : 0 < √(ρ (Φ.chart ζ)) := Real.sqrt_pos.2 hρ
  -- The Jacobian of the chart is `a² + b² = r²`.
  have hdet := Φ.sq_scale ζ
  -- The zeroth-order part of the read operator is `(a - b J) C`.
  have hC := ω.floerLinearizationCoeff_perturbationPullback (J := J)
    (Φ.differentiable_chart ζ) (Φ.isComplexLinearMap_fderiv_chart ζ) hu hKs hKt hXs hXt hF
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, floerJetCoeff_apply, hC]
  simp only [stdComplexLineReal_eq, floerConformalJetCoeff_apply, transferCoeff_apply,
    Function.comp_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
    fderiv_const_apply, zero_apply, mul_zero, zero_smul, zero_add, mul_one, map_smul,
    LinearMap.coe_toContinuousLinearMap', smul_smul, one_mul]
  set L := J (Φ.chart ζ) (u (Φ.chart ζ))
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  set r := Φ.scale ζ
  -- The zeroth-order term is `(a + b J) (a - b J) C = (a² + b²) C = r² C`.
  rw [map_add L.toLinearMap _ (a • _ - b • L.toLinearMap _), smul_add a, smul_add b,
    add_add_add_comm, L.smul_add_smul_apply_smul_sub_smul, ← hdet]
  -- The weight factor cancels, and `r⁻¹ r² = r`.
  rw [show (√(ρ (Φ.chart ζ)))⁻¹ * (r * √(ρ (Φ.chart ζ))) = r by
      rw [mul_comm r, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul], sq, mul_smul,
    smul_add r⁻¹, inv_smul_smul₀ hr.ne']
  congr 1
  simp only [map_add, map_smul, L.apply_apply]
  module

variable {c : ℝ}

/-- **The rotation of a conformal band chart along a map**: the field
`r⁻¹ (a + σ b J(φ(ζ), u(φ(ζ))))` on the cylinder, for `|σ| ≤ 1`, with `(a, b) = dφ(ζ)(1, 0)` and
conformal scale `r`. If `J` is bounded along `u ∘ φ` and the structures read along the chart are
almost everywhere strongly measurable, it is essentially bounded. -/
private theorem memLp_rotation (hJm : AEStronglyMeasurable
      (fun ζ ↦ (J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap)
      StripSobolev.stripMeasure)
    {B : ℝ} (hJB : ∀ ζ, ‖(J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (σ : ℝ) (hσ : |σ| ≤ 1) :
    MemLp (fun ζ ↦ (Φ.scale ζ)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
        (σ * (fderiv ℝ Φ.chart ζ (1, 0)).2) •
          (J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap)) ∞
      StripSobolev.stripMeasure := by
  have hdφ : Continuous fun ζ ↦ fderiv ℝ Φ.chart ζ (1, 0) :=
    (Φ.contDiff_chart.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hr : Continuous fun ζ ↦ (Φ.scale ζ)⁻¹ :=
    Φ.continuous_scale.inv₀ fun ζ ↦ (Φ.scale_pos ζ).ne'
  refine memLp_top_of_bound (hr.aestronglyMeasurable.smul
    ((hdφ.fst.aestronglyMeasurable.smul aestronglyMeasurable_const).add
      ((continuous_const.mul hdφ.snd).aestronglyMeasurable.smul hJm))) (1 + B)
    (ae_of_all _ fun ζ ↦ ?_)
  have hr0 := Φ.scale_pos ζ
  have ha := Φ.abs_fst_fderiv_chart_le ζ
  have hb := Φ.abs_snd_fderiv_chart_le ζ
  have hσb : |σ * (fderiv ℝ Φ.chart ζ (1, 0)).2| ≤ Φ.scale ζ := by
    rw [abs_mul]
    nlinarith [abs_nonneg σ, abs_nonneg (fderiv ℝ Φ.chart ζ (1, 0)).2]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hid : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [abs_nonneg (fderiv ℝ Φ.chart ζ (1, 0)).1, norm_nonneg (ContinuousLinearMap.id ℝ V),
    abs_nonneg (σ * (fderiv ℝ Φ.chart ζ (1, 0)).2), hJB ζ,
    norm_nonneg (J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap]

/-- The rotations `r⁻¹ (a + σ b J)` and `r⁻¹ (a - σ b J)` of a conformal band chart, for `σ² = 1`,
are inverse to each other, since `a² + b² = r²` and `J² = -1`. -/
private theorem rotation_comp_rotation (ζ : ℝ × ℝ) (L : AlmostComplexStructure V) {σ τ : ℝ}
    (hσ : σ ^ 2 = 1) (hτ : τ = -σ) :
    ((Φ.scale ζ)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
        (σ * (fderiv ℝ Φ.chart ζ (1, 0)).2) • L.toLinearMap.toContinuousLinearMap)).comp
      ((Φ.scale ζ)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
        (τ * (fderiv ℝ Φ.chart ζ (1, 0)).2) • L.toLinearMap.toContinuousLinearMap)) =
      ContinuousLinearMap.id ℝ V := by
  subst hτ
  have hr := (Φ.scale_pos ζ).ne'
  have hdet := Φ.sq_scale ζ
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', map_add, map_smul, L.apply_apply]
  match_scalars
  · field_simp
    linear_combination -hdet + (fderiv ℝ Φ.chart ζ (1, 0)).2 ^ 2 * hσ
  · ring

variable
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hU : ∀ z, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ, c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hM : MemLp (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      Ks Kt u) ∞ (volume.restrict U))
    (hJm : AEStronglyMeasurable
      (fun ζ ↦ (J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap)
      StripSobolev.stripMeasure)
    {B : ℝ} (hJB : ∀ ζ, ‖(J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (hKs : ∀ z, ContDiff ℝ 2 (Ks z)) (hKt : ∀ z, ContDiff ℝ 2 (Kt z))
    (hu : ∀ ζ, DifferentiableAt ℝ u (Φ.chart ζ))
    (hF : ∀ ζ, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
      (Φ.chart ζ) = 0)

include hc hrc hKs hKt hu hF in
/-- Along a solution of the Floer equation, the coefficient field of the conformal realization
read along the chart is the rotation `r⁻¹ (a + b J)` applied after the coefficient field of the
read data, at every point of the cylinder. -/
private theorem floerConformalJetCoeff_comp_transferCoeff_eq :
    (fun ζ ↦ (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
        Kt u (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)) =
      fun ζ ↦ ((Φ.scale ζ)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
          (1 * (fderiv ℝ Φ.chart ζ (1, 0)).2) •
            (J (Φ.chart ζ) (u (Φ.chart ζ))).toLinearMap.toContinuousLinearMap)).comp
        (ω.floerJetCoeff (fun ζ' y ↦ (J (Φ.chart ζ') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart) ζ) := by
  refine funext fun ζ ↦ ?_
  have hs : 0 < √(ρ (Φ.chart ζ)) :=
    pos_of_mul_pos_right (hc.trans_le (hrc ζ)) (Φ.scale_pos ζ).le
  rw [one_mul]
  exact ω.floerConformalJetCoeff_comp_transferCoeff Φ (Real.sqrt_pos.1 hs) (hu ζ)
    (.of_forall fun y ↦ ((hKs _).differentiable two_ne_zero) y)
    (.of_forall fun y ↦ ((hKt _).differentiable two_ne_zero) y)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hKs _)).differentiable one_ne_zero _)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hKt _)).differentiable one_ne_zero _) (hF ζ)

include hN hc hrc hM hJm hJB hKs hKt hu hF in
/-- Along a solution of the Floer equation, the coefficient field of the linearized operator of
the data read along the chart is essentially bounded on the cylinder. -/
private theorem memLp_floerJetCoeff_comp_chart :
    MemLp (ω.floerJetCoeff (fun ζ' y ↦ (J (Φ.chart ζ') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)) ∞
      StripSobolev.stripMeasure := by
  -- The read coefficient field is the inverse rotation applied after the read conformal one.
  have h := (memLp_rotation Φ hJm hJB (-1) (by norm_num)).clm_comp ∞
    ((hM.comp_quasiMeasurePreserving_top Φ.quasiMeasurePreserving_chart).clm_comp ∞ hN)
  convert h using 1
  refine funext fun ζ ↦ ?_
  have hMN := congrFun (floerConformalJetCoeff_comp_transferCoeff_eq ω Φ hc hrc hKs hKt hu hF) ζ
  simp only [Function.comp_apply] at hMN ⊢
  rw [hMN, ← ContinuousLinearMap.comp_assoc,
    rotation_comp_rotation Φ ζ _ (σ := -1) (τ := 1) (by norm_num) (by norm_num),
    ContinuousLinearMap.id_comp]

include hψ hU hN hρ hφ hend hc hrc hM hJm hJB hKs hKt hu hF in
/-- **The linearized Floer operator on a punctured plane is Fredholm exactly when the operator of
the data read on the cylinder is.** Let `Φ` be a conformal band chart of `U` satisfying the
hypotheses of `TauCeti.ConformalBandChart.h1Equiv` for the weight `ρ`, so that `U` is a plane with
one puncture read through the cylinder coordinates of the puncture. Let `u` solve the Floer
equation at every point of the chart, for structures `J` bounded along `u` and `C²` Hamiltonians,
with an essentially bounded coefficient field on conformal jets. Then the realization
`D_u : W^{1,2}_0(U, V) → L²(U, V)` is Fredholm exactly when the realization
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator along `u ∘ φ` of the data read
through the chart, the structures `J(φ(·), ·)` and the pulled-back perturbation `φ^*K`, is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_conformalBandChart :
    (ω.floerConformalSobolevOperator U ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
        Kt u).IsFredholm ↔
      (ω.floerSobolevOperator 2 (fun ζ y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)).IsFredholm := by
  have hG := memLp_rotation Φ hJm hJB 1 (by norm_num)
  have hG' := memLp_rotation Φ hJm hJB (-1) (by norm_num)
  have hNr := memLp_floerJetCoeff_comp_chart ω Φ hN hc hrc hM hJm hJB hKs hKt hu hF
  have hGG' := ae_of_all StripSobolev.stripMeasure fun ζ ↦
    rotation_comp_rotation Φ ζ (J (Φ.chart ζ) (u (Φ.chart ζ))) (σ := 1) (τ := -1) (by norm_num)
      (by norm_num)
  have hG'G := ae_of_all StripSobolev.stripMeasure fun ζ ↦
    rotation_comp_rotation Φ ζ (J (Φ.chart ζ) (u (Φ.chart ζ))) (σ := -1) (τ := 1) (by norm_num)
      (by norm_num)
  rw [floerConformalSobolevOperator_def,
    ConformalBandChart.isFredholm_jetOperator_comp_subtypeL_iff hψ hU hN hρ hφ hend hc hrc hM,
    floerConformalJetCoeff_comp_transferCoeff_eq ω Φ hc hrc hKs hKt hu hF,
    floerSobolevOperator_def]
  refine ⟨fun h ↦ ?_, isFredholm_jetOperator_comp_comp hG hG' hNr hGG' hG'G⟩
  -- The inverse rotation undoes the rotation.
  convert isFredholm_jetOperator_comp_comp hG' hG (hG.clm_comp ∞ hNr) hG'G hGG' h using 3
  refine funext fun ζ ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc,
    rotation_comp_rotation Φ ζ _ (σ := -1) (τ := 1) (by norm_num) (by norm_num),
    ContinuousLinearMap.id_comp]

include hψ hU hN hρ hφ hend hc hrc hM hJm hJB hKs hKt hu hF in
/-- **The index of the linearized Floer operator on a punctured plane is the index of the operator
of the data read on the cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_conformalBandChart`, the
realization `D_u : W^{1,2}_0(U, V) → L²(U, V)` has the index of the realization
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator along `u ∘ φ` of the data read
through the chart. -/
theorem index_floerConformalSobolevOperator_eq_of_conformalBandChart :
    (ω.floerConformalSobolevOperator U ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
        Kt u).index =
      (ω.floerSobolevOperator 2 (fun ζ y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)).index := by
  rw [floerConformalSobolevOperator_def,
    ConformalBandChart.index_jetOperator_comp_subtypeL_eq hψ hU hN hρ hφ hend hc hrc hM,
    floerConformalJetCoeff_comp_transferCoeff_eq ω Φ hc hrc hKs hKt hu hF,
    index_jetOperator_comp_comp (memLp_rotation Φ hJm hJB 1 (by norm_num))
      (memLp_rotation Φ hJm hJB (-1) (by norm_num))
      (memLp_floerJetCoeff_comp_chart ω Φ hN hc hrc hM hJm hJB hKs hKt hu hF)
      (ae_of_all _ fun ζ ↦
        rotation_comp_rotation Φ ζ _ (σ := 1) (τ := -1) (by norm_num) (by norm_num))
      (ae_of_all _ fun ζ ↦
        rotation_comp_rotation Φ ζ _ (σ := -1) (τ := 1) (by norm_num) (by norm_num)),
    floerSobolevOperator_def]

end SymplecticForm

end TauCeti
