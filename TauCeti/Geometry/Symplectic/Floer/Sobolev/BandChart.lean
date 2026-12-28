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
  `(a + b J)(a - b J) = r²`. The computation applies to every operator `∂s + J ∂t + C`
  (`TauCeti.ConformalBandChart.firstOrderJetCoeff_comp_transferCoeff`).
* **Fredholm property and index.** Multiplication by the rotation `r⁻¹ (a + b J)` of the chart
  (`TauCeti.ConformalBandChart.rotation`) is invertible, with inverse multiplication by the rotation
  `r⁻¹ (a - b J)` of `-J`, both bounded when `J` is bounded along `u`, so it changes neither the
  Fredholm property nor the index
  (`TauCeti.ConformalBandChart.isFredholm_and_index_jetOperator_rotation_comp`). So if `u` solves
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
    stdComplexLineReal_eq, Φ.fderiv_chart_zero_one ζ, AlmostComplexStructure.product_apply]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **rotation of a conformal band chart** along a field `L` of almost complex structures on
the cylinder: at `ζ`, the map `r⁻¹ (a + b L(ζ))`, where `(a, b) = dφ(ζ)(1, 0)` and `r` is the
conformal scale of the chart. Since `a² + b² = r²`, it has norm at most `1 + ‖L(ζ)‖`
(`TauCeti.ConformalBandChart.norm_rotation_le`) and is invertible with inverse the rotation of `-L`
(`TauCeti.ConformalBandChart.rotation_comp_rotation_neg`,
`TauCeti.ConformalBandChart.rotation_neg_comp_rotation`). -/
def rotation (L : ℝ × ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) : V →L[ℝ] V :=
  (Φ.scale ζ)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
    (fderiv ℝ Φ.chart ζ (1, 0)).2 • (L ζ).toLinearMap.toContinuousLinearMap)

theorem rotation_def (L : ℝ × ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    Φ.rotation L ζ = (Φ.scale ζ)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
      (fderiv ℝ Φ.chart ζ (1, 0)).2 • (L ζ).toLinearMap.toContinuousLinearMap) :=
  (rfl)

theorem rotation_apply (L : ℝ × ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) (v : V) :
    Φ.rotation L ζ v =
      (Φ.scale ζ)⁻¹ •
        ((fderiv ℝ Φ.chart ζ (1, 0)).1 • v + (fderiv ℝ Φ.chart ζ (1, 0)).2 • L ζ v) := by
  simp [rotation_def]

/-- The rotation of a conformal band chart along `L` has norm at most `1 + ‖L(ζ)‖`, since
`|a|, |b| ≤ r`. -/
theorem norm_rotation_le (L : ℝ × ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    ‖Φ.rotation L ζ‖ ≤ 1 + ‖(L ζ).toLinearMap.toContinuousLinearMap‖ := by
  have hr := Φ.scale_pos ζ
  rw [rotation_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have ha := mul_le_mul (Φ.abs_fst_fderiv_chart_le ζ) ContinuousLinearMap.norm_id_le
    (norm_nonneg (ContinuousLinearMap.id ℝ V)) hr.le
  have hb := mul_le_mul_of_nonneg_right (Φ.abs_snd_fderiv_chart_le ζ)
    (norm_nonneg (L ζ).toLinearMap.toContinuousLinearMap)
  linarith

/-- The rotation `r⁻¹ (a + b L)` of a conformal band chart has the right inverse `r⁻¹ (a - b L)`,
the rotation of `-L`, since `a² + b² = r²` and `L² = -1`. -/
@[simp]
theorem rotation_comp_rotation_neg (L : ℝ × ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    (Φ.rotation L ζ).comp (Φ.rotation (fun ζ ↦ -L ζ) ζ) = ContinuousLinearMap.id ℝ V := by
  have hr := (Φ.scale_pos ζ).ne'
  have hdet := Φ.sq_scale ζ
  ext v
  simp only [ContinuousLinearMap.comp_apply, rotation_apply, AlmostComplexStructure.neg_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, map_neg, (L ζ).apply_apply]
  match_scalars
  · field_simp
    linear_combination -hdet
  · ring

/-- The rotation `r⁻¹ (a + b L)` of a conformal band chart has the left inverse `r⁻¹ (a - b L)`,
the rotation of `-L`, since `a² + b² = r²` and `L² = -1`. -/
@[simp]
theorem rotation_neg_comp_rotation (L : ℝ × ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) :
    (Φ.rotation (fun ζ ↦ -L ζ) ζ).comp (Φ.rotation L ζ) = ContinuousLinearMap.id ℝ V := by
  have hr := (Φ.scale_pos ζ).ne'
  have hdet := Φ.sq_scale ζ
  ext v
  simp only [ContinuousLinearMap.comp_apply, rotation_apply, AlmostComplexStructure.neg_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, (L ζ).apply_apply]
  match_scalars
  · field_simp
    linear_combination -hdet
  · ring

/-- If the field `L` is almost everywhere strongly measurable and bounded, the rotation of a
conformal band chart along `L` is essentially bounded. -/
theorem memLp_rotation {μ : Measure (ℝ × ℝ)} {L : ℝ × ℝ → AlmostComplexStructure V}
    (hL : AEStronglyMeasurable (fun ζ ↦ (L ζ).toLinearMap.toContinuousLinearMap) μ) {B : ℝ}
    (hB : ∀ ζ, ‖(L ζ).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    MemLp (Φ.rotation L) ∞ μ := by
  have hdφ : Continuous fun ζ ↦ fderiv ℝ Φ.chart ζ (1, 0) :=
    (Φ.contDiff_chart.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hr : Continuous fun ζ ↦ (Φ.scale ζ)⁻¹ :=
    Φ.continuous_scale.inv₀ fun ζ ↦ (Φ.scale_pos ζ).ne'
  exact memLp_top_of_bound (hr.aestronglyMeasurable.smul
    ((hdφ.fst.aestronglyMeasurable.smul aestronglyMeasurable_const).add
      (hdφ.snd.aestronglyMeasurable.smul hL))) (1 + B)
    (ae_of_all _ fun ζ ↦ (Φ.norm_rotation_le L ζ).trans (by linarith [hB ζ]))

/-- **Rotating by a conformal band chart keeps a jet operator Fredholm of the same index.** For a
field `L` of almost complex structures on the cylinder, the rotation `r⁻¹ (a + b L(ζ))` of the chart
is invertible, with inverse the rotation of `-L(ζ)`. So if both rotations are essentially bounded,
composing an essentially bounded coefficient field `N` with the rotation changes neither the
Fredholm property nor the index of its operator on a space of jets mapped in by `ι`. -/
theorem isFredholm_and_index_jetOperator_rotation_comp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure (ℝ × ℝ)} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : ℝ × ℝ → AlmostComplexStructure V} {N : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hL : MemLp (Φ.rotation L) ∞ μ) (hL' : MemLp (Φ.rotation fun ζ ↦ -L ζ) ∞ μ)
    (hN : MemLp N ∞ μ) {ι : X →L[ℝ] Lp (V × V × V) p μ}
    (h : ((jetOperator p μ N).comp ι).IsFredholm) :
    ((jetOperator p μ fun ζ ↦ (Φ.rotation L ζ).comp (N ζ)).comp ι).IsFredholm ∧
      ((jetOperator p μ fun ζ ↦ (Φ.rotation L ζ).comp (N ζ)).comp ι).index =
        ((jetOperator p μ N).comp ι).index := by
  have h₁ := ae_of_all μ (Φ.rotation_comp_rotation_neg L)
  have h₂ := ae_of_all μ (Φ.rotation_neg_comp_rotation L)
  exact ⟨isFredholm_jetOperator_comp_comp hL hL' hN h₁ h₂ h,
    index_jetOperator_comp_comp hL hL' hN h₁ h₂ ι⟩

/-- **A first-order operator read along a conformal band chart.** The coefficient field on conformal
jets of an operator `∂s + L ∂t + C` whose leading coefficient is the almost complex structure
`L = L(ζ)`, at the point `w = φ(ζ)` where the weight `ρ` is positive, composed with the jet
coefficient of the transfer with the cutoff `1`, is the rotation `r⁻¹ (a + b L)` of the chart
composed with the coefficient field on jets of `∂s + L ∂t + (a - b L) C`. Here
`(a, b) = dφ(ζ)(1, 0)` and `r` is the conformal scale of the chart. -/
theorem firstOrderJetCoeff_comp_transferCoeff {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hρ : 0 < ρ (Φ.chart ζ)) (L : ℝ × ℝ → AlmostComplexStructure V) (C : V →L[ℝ] V) :
    (firstOrderJetCoeff (L ζ).toLinearMap.toContinuousLinearMap ((√(ρ (Φ.chart ζ)))⁻¹ • C)).comp
        (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) =
      (Φ.rotation L ζ).comp (firstOrderJetCoeff (L ζ).toLinearMap.toContinuousLinearMap
        ((fderiv ℝ Φ.chart ζ (1, 0)).1 • C - (fderiv ℝ Φ.chart ζ (1, 0)).2 •
          (L ζ).toLinearMap.toContinuousLinearMap.comp C)) := by
  have hr := Φ.scale_pos ζ
  have hs : 0 < √(ρ (Φ.chart ζ)) := Real.sqrt_pos.2 hρ
  -- The Jacobian of the chart is `a² + b² = r²`.
  have hdet := Φ.sq_scale ζ
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, rotation_apply, firstOrderJetCoeff_apply,
    transferCoeff_apply, smul_apply, sub_apply, fderiv_const_apply, zero_apply, mul_zero,
    zero_smul, zero_add, mul_one, map_smul, LinearMap.coe_toContinuousLinearMap', smul_smul,
    one_mul]
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  set r := Φ.scale ζ
  -- With `L² = -1`, the zeroth-order term is `(a + b L) (a - b L) C = (a² + b²) C = r² C`, the
  -- weight factor cancels, and `r⁻¹ r² = r`.
  simp only [map_add, map_sub, map_smul, (L ζ).apply_apply]
  match_scalars <;> field_simp [hs.ne']
  · linear_combination hdet
  · ring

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
the cutoff `1`, is the rotation `r⁻¹ (a + b J)` of the chart
(`TauCeti.ConformalBandChart.rotation`) composed with the coefficient field on jets at `ζ` of the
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
      (Φ.rotation (fun ζ' ↦ J (Φ.chart ζ') (u (Φ.chart ζ'))) ζ).comp
        (ω.floerJetCoeff (fun ζ' y ↦ (J (Φ.chart ζ') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart) ζ) := by
  -- The zeroth-order part of the read operator is `(a - b J) C`.
  have hC := ω.floerLinearizationCoeff_perturbationPullback (J := J)
    (Φ.differentiable_chart ζ) (Φ.isComplexLinearMap_fderiv_chart ζ) hu hKs hKt hXs hXt hF
  rw [floerConformalJetCoeff_def, floerJetCoeff_def, hC, stdComplexLineReal_eq]
  exact Φ.firstOrderJetCoeff_comp_transferCoeff hρ
    (fun ζ' ↦ J (Φ.chart ζ') (u (Φ.chart ζ'))) _

/-- **Read along a conformal band chart, the coefficient field does not depend on the weight.**
The weight `ρ` enters the coefficient field on conformal jets only through the factor
`ρ^(-1/2)` of its zeroth-order part, and the jet coefficient of the transfer only through the
factor `√ρ` of the value of a jet. So at a point `φ(ζ)` of the chart where two weights are
positive, the coefficient fields of any Floer data for the two weights, composed with the jet
coefficients of the transfer for the same weights and the same cutoff, agree. -/
theorem floerConformalJetCoeff_comp_transferCoeff_eq_of_pos {ρ₁ ρ₂ : ℝ × ℝ → ℝ}
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (β : ℝ × ℝ → ℝ)
    {ζ : ℝ × ℝ} (h₁ : 0 < ρ₁ (Φ.chart ζ)) (h₂ : 0 < ρ₂ (Φ.chart ζ)) :
    (ω.floerConformalJetCoeff ρ₁ J Ks Kt u (Φ.chart ζ)).comp (Φ.transferCoeff ρ₁ β ζ) =
      (ω.floerConformalJetCoeff ρ₂ J Ks Kt u (Φ.chart ζ)).comp (Φ.transferCoeff ρ₂ β ζ) := by
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def]
  refine Φ.firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq _ _ ?_
  rw [inv_mul_cancel₀ (Real.sqrt_pos.2 h₁).ne', inv_mul_cancel₀ (Real.sqrt_pos.2 h₂).ne']

variable {c : ℝ}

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
    (hKs : ∀ ζ, ContDiff ℝ 2 (Ks (Φ.chart ζ))) (hKt : ∀ ζ, ContDiff ℝ 2 (Kt (Φ.chart ζ)))
    (hu : ∀ ζ, DifferentiableAt ℝ u (Φ.chart ζ))
    (hF : ∀ ζ, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
      (Φ.chart ζ) = 0)

include hc hrc hKs hKt hu hF in
/-- Along a solution of the Floer equation, the coefficient field of the conformal realization
read along the chart is the rotation `r⁻¹ (a + b J)` of the chart applied after the coefficient
field of the read data, at every point of the cylinder. -/
private theorem floerConformalJetCoeff_comp_transferCoeff_eq :
    (fun ζ ↦ (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
        Kt u (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)) =
      fun ζ ↦ (Φ.rotation (fun ζ' ↦ J (Φ.chart ζ') (u (Φ.chart ζ'))) ζ).comp
        (ω.floerJetCoeff (fun ζ' y ↦ (J (Φ.chart ζ') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart) ζ) := by
  refine funext fun ζ ↦ ?_
  have hs : 0 < √(ρ (Φ.chart ζ)) :=
    pos_of_mul_pos_right (hc.trans_le (hrc ζ)) (Φ.scale_pos ζ).le
  exact ω.floerConformalJetCoeff_comp_transferCoeff Φ (Real.sqrt_pos.1 hs) (hu ζ)
    (.of_forall fun y ↦ ((hKs _).differentiable two_ne_zero) y)
    (.of_forall fun y ↦ ((hKt _).differentiable two_ne_zero) y)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hKs _)).differentiable one_ne_zero _)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hKt _)).differentiable one_ne_zero _) (hF ζ)

include hJm hJB in
/-- If `J` is bounded along `u ∘ φ`, the inverse rotation `r⁻¹ (a - b J)` of the chart is
essentially bounded on the cylinder. -/
private theorem memLp_rotation_neg :
    MemLp (Φ.rotation fun ζ ↦ -J (Φ.chart ζ) (u (Φ.chart ζ))) ∞ StripSobolev.stripMeasure :=
  Φ.memLp_rotation (B := B)
    (by simp only [AlmostComplexStructure.neg_toLinearMap, map_neg]; exact hJm.neg)
    fun ζ ↦ by simpa only [AlmostComplexStructure.neg_toLinearMap, map_neg, norm_neg] using hJB ζ

include hN hc hrc hM hJm hJB hKs hKt hu hF in
/-- Along a solution of the Floer equation, the coefficient field of the linearized operator of
the data read along the chart is essentially bounded on the cylinder. -/
private theorem memLp_floerJetCoeff_comp_chart :
    MemLp (ω.floerJetCoeff (fun ζ' y ↦ (J (Φ.chart ζ') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)) ∞
      StripSobolev.stripMeasure := by
  -- The read coefficient field is the inverse rotation applied after the read conformal one.
  have h := (memLp_rotation_neg Φ hJm hJB).clm_comp ∞
    ((hM.comp_quasiMeasurePreserving_top Φ.quasiMeasurePreserving_chart).clm_comp ∞ hN)
  convert h using 1
  refine funext fun ζ ↦ ?_
  have hMN := congrFun (floerConformalJetCoeff_comp_transferCoeff_eq ω Φ hc hrc hKs hKt hu hF) ζ
  simp only [Function.comp_apply] at hMN ⊢
  rw [hMN, ← ContinuousLinearMap.comp_assoc, rotation_neg_comp_rotation,
    ContinuousLinearMap.id_comp]

include hψ hU hN hρ hφ hend hc hrc hM hJm hJB hKs hKt hu hF in
/-- The Fredholm property and the index of the linearized Floer operator on a punctured plane are
those of the operator of the data read on the cylinder: the conformal realization is conjugate,
through the isomorphism of the chart, to the cylinder realization of the read data followed by the
invertible rotation `r⁻¹ (a + b J)` of the chart. -/
private theorem isFredholm_iff_and_index_eq :
    ((ω.floerConformalSobolevOperator U ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
        Kt u).IsFredholm ↔
      (ω.floerSobolevOperator 2 (fun ζ y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)).IsFredholm) ∧
      (ω.floerConformalSobolevOperator U ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
          Kt u).index =
        (ω.floerSobolevOperator 2 (fun ζ y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
          (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)).index := by
  have hG := Φ.memLp_rotation (L := fun ζ ↦ J (Φ.chart ζ) (u (Φ.chart ζ))) hJm hJB
  have hG' := memLp_rotation_neg Φ hJm hJB
  have hNr := memLp_floerJetCoeff_comp_chart ω Φ hN hc hrc hM hJm hJB hKs hKt hu hF
  have hGG' := ae_of_all StripSobolev.stripMeasure
    (Φ.rotation_comp_rotation_neg fun ζ ↦ J (Φ.chart ζ) (u (Φ.chart ζ)))
  have hG'G := ae_of_all StripSobolev.stripMeasure
    (Φ.rotation_neg_comp_rotation fun ζ ↦ J (Φ.chart ζ) (u (Φ.chart ζ)))
  rw [floerConformalSobolevOperator_def,
    ConformalBandChart.isFredholm_jetOperator_comp_subtypeL_iff hψ hU hN hρ hφ hend hc hrc hM,
    ConformalBandChart.index_jetOperator_comp_subtypeL_eq hψ hU hN hρ hφ hend hc hrc hM,
    floerConformalJetCoeff_comp_transferCoeff_eq ω Φ hc hrc hKs hKt hu hF,
    floerSobolevOperator_def, index_jetOperator_comp_comp hG hG' hNr hGG' hG'G]
  refine ⟨⟨fun h ↦ ?_, isFredholm_jetOperator_comp_comp hG hG' hNr hGG' hG'G⟩, rfl⟩
  -- The inverse rotation undoes the rotation.
  convert isFredholm_jetOperator_comp_comp hG' hG (hG.clm_comp ∞ hNr) hG'G hGG' h using 3
  refine funext fun ζ ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc, rotation_neg_comp_rotation, ContinuousLinearMap.id_comp]

include hψ hU hN hρ hφ hend hc hrc hM hJm hJB hKs hKt hu hF in
/-- **The linearized Floer operator on a punctured plane is Fredholm exactly when the operator of
the data read on the cylinder is.** Let `Φ` be a conformal band chart of `U` satisfying the
hypotheses of `TauCeti.ConformalBandChart.h1Equiv` for the weight `ρ`, so that `U` is a plane with
one puncture read through the cylinder coordinates of the puncture. Let `u` solve the Floer
equation at every point of the chart, for structures `J` bounded along `u` and Hamiltonians `C²` in
the target point at every point of the chart, with an essentially bounded coefficient field on
conformal jets. Then the realization
`D_u : W^{1,2}_0(U, V) → L²(U, V)` is Fredholm exactly when the realization
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator along `u ∘ φ` of the data read
through the chart, the structures `J(φ(·), ·)` and the pulled-back perturbation `φ^*K`, is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_conformalBandChart :
    (ω.floerConformalSobolevOperator U ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks
        Kt u).IsFredholm ↔
      (ω.floerSobolevOperator 2 (fun ζ y ↦ (J (Φ.chart ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineReal)
        (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)).IsFredholm :=
  (isFredholm_iff_and_index_eq ω Φ hψ hU hN hρ hφ hend hc hrc hM hJm hJB hKs hKt hu hF).1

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
        (perturbationPullback Φ.chart Ks Kt stdComplexLineImag) (u ∘ Φ.chart)).index :=
  (isFredholm_iff_and_index_eq ω Φ hψ hU hN hρ hφ hend hc hrc hM hJm hJB hKs hKt hu hF).2

end SymplecticForm

end TauCeti
