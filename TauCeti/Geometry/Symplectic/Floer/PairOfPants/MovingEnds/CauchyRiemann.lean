/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.LocalEstimate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Height
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The linearized operator on spheres with moving input ends is a Cauchy–Riemann operator

On a sphere with moving input ends, the plane minus centers `c i`, the linearized Floer operator
`D_u` is realized on the Sobolev spaces of the cylindrical metric `ρ |dw|²`,
`ρ = TauCeti.Floer.movingEndsWeight c`: from `W^{1,2}_0` to `L²`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`) and from `W^{1,p}_0` to `Lᵖ`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`). This file proves that the second is Fredholm
with the index of the first, for `2 ≤ p < ∞`.

* **Gradients on the ends.** The conformal factor of the chart of every end, read against `ρ`, is at
  least `π`, so the gradient of a map in the metric is at most the derivative of its reading in the
  chart
  (`TauCeti.Floer.norm_fderiv_le_norm_fderiv_comp_movingEndChart_mul_sqrt_movingEndsWeight`).
  Hence a map which is `C¹` off the centers and bounded in `C¹` in the charts far out on every end
  is bounded with bounded gradient in the metric
  (`TauCeti.Floer.exists_forall_norm_le_and_norm_fderiv_le_mul_sqrt_movingEndsWeight`).
* **The Cauchy–Riemann field.** Let the data `(J, K_s, K_t)` be cylindrical far out on the ends, and
  let `u` solve the Floer equation there, with loops converging uniformly and slice defects tending
  uniformly to zero. The equation bounds `∂s (u ∘ ψ_e)` by the slice defect, so the structures
  `J_e(t)` along `u ∘ ψ_e` are bounded in `C¹`. So the coefficient field of `D_u` is a
  Cauchy–Riemann field of the structures `z ↦ J(z, u z)`
  (`TauCeti.SymplecticForm.isCauchyRiemannField_floerConformalJetCoeff_of_movingEnds`).
* **The index.** The metric has bounded geometry
  (`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`) and a height function
  (`TauCeti.Floer.isHeight_movingEndsHeight`), so the Fredholm property and the index pass from
  `W^{1,2}` to `W^{1,p}`
  (`TauCeti.SymplecticForm.isFredholm_floerConformalW1pOperator_and_index_eq_of_movingEnds`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on the Fredholm index of real linear Cauchy–Riemann operators on `W^{1,p}`.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the operators of punctured spheres.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology
open TauCeti.Complex (realChart)

namespace TauCeti.Floer

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-- **The gradient in the metric of a sphere with moving input ends, read in an end chart.** At a
point `ψ_e(ζ)` of the end `e`, beyond the height `0`, the gradient of a map `w` is at most `√ρ`
times the derivative of `w ∘ ψ_e` at `ζ`, for the cylindrical weight `ρ`. -/
theorem norm_fderiv_le_norm_fderiv_comp_movingEndChart_mul_sqrt_movingEndsWeight
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (ha : ∀ i, a i ≠ 0) (e : Option ι)
    {w : ℝ × ℝ → W} {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    ‖fderiv ℝ w (movingEndChart c a e ζ)‖ ≤
      ‖fderiv ℝ (w ∘ movingEndChart c a e) ζ‖ * √(movingEndsWeight c (movingEndChart c a e ζ)) := by
  -- Where `w` is not differentiable its derivative is `0`.
  by_cases hw : DifferentiableAt ℝ w (movingEndChart c a e ζ)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hw, norm_zero]
    positivity
  -- The chart is that of a conformal band chart whose conformal factor `r √ρ` is at least `π`.
  obtain ⟨Φ, hΦ, hπ⟩ : ∃ Φ : ConformalBandChart {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ c i}, Φ.chart = movingEndChart c a e ∧
      π ≤ Φ.scale ζ * √(movingEndsWeight c (Φ.chart ζ)) := by
    cases e with
    | none => exact ⟨movingEndsOutputBandChart c, by simp,
        pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight hζ⟩
    | some i => exact ⟨movingEndsInputBandChart c a i (ha i), by simp, le_trans
        (by linarith [pi_pos])
        (two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight (ha i) ζ)⟩
  rw [← hΦ] at hw ⊢
  have hρ := Real.sqrt_pos.2 (movingEndsWeight_pos c (Φ.chart ζ))
  have h := Φ.norm_inv_smul_fderiv_le_two_mul_norm_fderiv_comp_chart_div hw hρ.le
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, mul_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hρ.le)
  rw [div_le_iff₀ (pi_pos.trans_le hπ)]
  nlinarith [norm_nonneg (fderiv ℝ (w ∘ Φ.chart) ζ), two_le_pi]

/-- **Maps bounded in `C¹` on the ends are bounded in `C¹` for the cylindrical metric.** Let `w` be
`C¹` on a sphere with moving input ends, the plane minus the centers. If far out in the chart of
every end `w` and its derivative are bounded over the band `t ∈ [0, 1]`, then `w` is bounded, and
so is its gradient in the metric `ρ |dw|²` of the cylindrical weight. -/
theorem exists_forall_norm_le_and_norm_fderiv_le_mul_sqrt_movingEndsWeight {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ha : ∀ i, a i ≠ 0) {w : ℝ × ℝ → W}
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hend : ∀ e, ∃ B, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w (movingEndChart c a e (s, t))‖ ≤ B ∧
        ‖fderiv ℝ (w ∘ movingEndChart c a e) (s, t)‖ ≤ B) :
    ∃ B, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ‖w z‖ ≤ B ∧ ‖fderiv ℝ w z‖ ≤ B * √(movingEndsWeight c z) := by
  have hρ := isWeight_movingEndsWeight c
  choose B hB using hend
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all.2 hB).and (eventually_ge_atTop 0))
  obtain ⟨B', hB'⟩ := (finite_range B).bddAbove
  -- On the compact truncation `Σ_T` both quantities are continuous.
  have hK := isCompact_preimage_puncturedSphereTruncation c a T
  have hKU := preimage_puncturedSphereTruncation_subset (c := c) ha T
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn (hw.continuousOn.mono hKU)
  obtain ⟨A₁, hA₁⟩ := hK.exists_bound_of_continuousOn
    (((hρ.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz)).ne').smul
      (hw.continuousOn_fderiv_of_isOpen hρ.isOpen le_rfl)).mono hKU)
  refine ⟨max (max A₀ A₁) B', fun z hz ↦ ?_⟩
  have hρz := Real.sqrt_pos.2 (movingEndsWeight_pos c z)
  -- On the ends they are read in the end charts.
  have hchart (e : Option ι) (ζ : ℝ × ℝ) (hζ : ζ ∈ Ioi T ×ˢ Ico (0 : ℝ) 1)
      (hzζ : movingEndChart c a e ζ = z) :
      ‖w z‖ ≤ B' ∧ ‖fderiv ℝ w z‖ ≤ B' * √(movingEndsWeight c z) := by
    subst hzζ
    obtain ⟨h₀, h₁⟩ := (hT ζ.1 hζ.1.le).1 e ζ.2 (Ico_subset_Icc_self hζ.2)
    have hBe : B e ≤ B' := hB' ⟨e, rfl⟩
    refine ⟨h₀.trans hBe,
      (norm_fderiv_le_norm_fderiv_comp_movingEndChart_mul_sqrt_movingEndsWeight ha e
        ((hT T le_rfl).2.trans hζ.1.le)).trans ?_⟩
    gcongr
    exact h₁.trans hBe
  have hmax (h : ‖w z‖ ≤ B' ∧ ‖fderiv ℝ w z‖ ≤ B' * √(movingEndsWeight c z)) :
      ‖w z‖ ≤ max (max A₀ A₁) B' ∧
        ‖fderiv ℝ w z‖ ≤ max (max A₀ A₁) B' * √(movingEndsWeight c z) :=
    ⟨h.1.trans (le_max_right _ _), h.2.trans (by gcongr; exact le_max_right _ _)⟩
  rcases subset_preimage_puncturedSphereTruncation_union ha T hz with hzT | hzT | hzT
  · have h := hA₁ z hzT
    rw [Pi.smul_apply', Pi.inv_apply, norm_smul, norm_inv, Real.norm_of_nonneg hρz.le,
      inv_mul_le_iff₀ hρz, mul_comm] at h
    exact ⟨(hA₀ z hzT).trans ((le_max_left _ _).trans (le_max_left _ _)), h.trans (by
      gcongr
      exact (le_max_right _ _).trans (le_max_left _ _))⟩
  · obtain ⟨i, ζ, hζ, hzζ⟩ := mem_iUnion.1 hzT
    exact hmax (hchart (some i) ζ hζ (by rwa [movingEndChart_some]))
  · obtain ⟨ζ, hζ, hzζ⟩ := hzT
    exact hmax (hchart none ζ hζ (by rwa [movingEndChart_none]))

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

section MovingEnds

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}
  {R₁ : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- A solution of the Floer equation on an input end of a sphere with moving input ends, read in the
chart of the end, solves the equation of the cylindrical end data beyond the height `2`. -/
private theorem differentiableAt_and_floerOperator_comp_realChart_eq_zero (ω : SymplecticForm V)
    {i : ι} (hH : Periodic (H i) 1) (hHs : ContDiff ℝ 2 (uncurry (H i))) (ha : a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {Je : ℝ → V → AlmostComplexStructure V}
    {ζ : ℝ × ℝ} (hζ : 2 < ζ.1)
    (hJeq : J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je ζ.2)
    (hK : Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    DifferentiableAt ℝ (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ ∧
      ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H i p.2) (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ = 0 := by
  obtain ⟨r, hr, hψ, hψJ, hdet, -, hKs₀, hKtH, -⟩ :=
    exists_det_fderiv_eq_sq_and_perturbationPullback_realChart_of_two_le (Hout := Hout)
      hH hHs ha hsep hout hζ.le
  have hud := (hu _ (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep ha
    (two_pos.trans hζ))).differentiableAt one_ne_zero
  have hψ₀ : fderiv ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ ≠ 0 := fun h ↦
    (pow_pos hr 2).ne' (by rw [← hdet, h]; simp [ContinuousLinearMap.det])
  rw [ω.perturbedFDeriv_congr
    (Ks' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
      Complex.I) u hK.1 hK.2] at hF
  refine ⟨hud.comp ζ hψ, ?_⟩
  rw [ω.floerOperator_comp_of_chart hHs hψ hψJ hψ₀ hJeq hKs₀ hKtH hud,
    (ω.floerOperator_eq_zero_iff J _ _ u _).2 hF, smul_zero, map_zero, smul_zero, sub_zero]

/-- A solution of the Floer equation on the output end of a sphere with moving input ends, read in
the positive end chart, solves the equation of the cylindrical end data beyond the height `2`. -/
private theorem differentiableAt_and_floerOperator_comp_positiveEndChart_inf_eq_zero
    (ω : SymplecticForm V) (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout))
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {Je : ℝ → V → AlmostComplexStructure V}
    {ζ : ℝ × ℝ} (hζ : 2 < ζ.1) (hJeq : J (positiveEndChart inf ζ) = Je ζ.2)
    (hK : Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    DifferentiableAt ℝ (u ∘ positiveEndChart inf) ζ ∧
      ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) (u ∘ positiveEndChart inf) ζ = 0 := by
  obtain ⟨-, -, hψ, hψJ, -, -, hKs₀, hKtH, -⟩ :=
    exists_det_fderiv_eq_sq_and_perturbationPullback_positiveEndChart_inf (H := H) hHout hHouts
      hout hζ.le
  have hud := (hu _ (equivRealProdCLM_symm_positiveEndChart_inf_ne
    (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i))
    (one_lt_two.trans hζ))).differentiableAt one_ne_zero
  rw [ω.perturbedFDeriv_congr
    (Ks' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
      Complex.I) u hK.1 hK.2] at hF
  refine ⟨hud.comp ζ hψ, ?_⟩
  rw [ω.floerOperator_comp_of_chart hHouts.uncurry_neg_comp_neg hψ hψJ
    (fderiv_positiveEndChart_ne_zero inf ζ) hJeq hKs₀ hKtH hud,
    (ω.floerOperator_eq_zero_iff J _ _ u _).2 hF, smul_zero, map_zero, smul_zero, sub_zero]

/-- **The linearized operator on a sphere with moving input ends is a Cauchy–Riemann operator.**
Let the ends, the Hamiltonians, the data `(J, K_s, K_t)` and the map `u` be as in
`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_movingEnds`: beyond a height `R₁` of every
end the data are cylindrical and `u` solves the Floer equation, with loops converging uniformly and
slice defects tending uniformly to zero. Then the coefficient field of the linearized Floer operator
along `u` on the conformal jets of `movingEndsWeight c` is a Cauchy–Riemann field of the structures
`z ↦ J(z, u z)`: it is essentially bounded, and these structures are bounded with bounded gradient
in the cylindrical metric. -/
theorem isCauchyRiemannField_floerConformalJetCoeff_of_movingEnds (ω : SymplecticForm V)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ι → ℝ → V}
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xout : ℝ → V} {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hK : ∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1)) :
    IsCauchyRiemannField {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap)
      (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) := by
  have hJu : ContDiffOn ℝ 1 (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap)
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := fun z hz ↦
    ((hJ z hz).comp z (f := fun z ↦ (z, u z))
      (contDiffAt_id.prodMk (hu z hz))).contDiffWithinAt
  -- In the chart of an end `u ∘ ψ_e` is differentiable and solves the end equation.
  have hsol (i : ι) (ζ : ℝ × ℝ) (hζ : max R₁ 2 < ζ.1) :=
    have h := max_lt_iff.1 hζ
    ω.differentiableAt_and_floerOperator_comp_realChart_eq_zero (hH i) (hHs i) (ha i) hsep hout
      h.2 (hJeq i ζ h.1) (hK i ζ h.1) hu (hF i ζ h.1)
  have hsolout (ζ : ℝ × ℝ) (hζ : max R₁ 2 < ζ.1) :=
    have h := max_lt_iff.1 hζ
    ω.differentiableAt_and_floerOperator_comp_positiveEndChart_inf_eq_zero hHout hHouts hout
      h.2 (hJoutq ζ h.1) (hKout ζ h.1) hu (hFout ζ h.1)
  -- So the limit loops are continuous, as uniform limits of continuous loops.
  have hcont {v : ℝ × ℝ → V} {y : ℝ → V}
      (hv : ∀ ζ : ℝ × ℝ, max R₁ 2 < ζ.1 → DifferentiableAt ℝ v ζ)
      (h : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1)) : ContinuousOn y (Icc 0 1) :=
    h.continuousOn ((eventually_gt_atTop (max R₁ 2)).frequently.mono fun s hs t _ ↦
      ((hv (s, t) hs).continuousAt.comp (by fun_prop)).continuousWithinAt)
  have hMem := ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout
    (fun i ↦ hcont (fun ζ hζ ↦ (hsol i ζ hζ).1) (hux i)) hJe
    (hcont (fun ζ hζ ↦ (hsolout ζ hζ).1) huxout) hJout hJeq hJoutq hK hKout hJ hKs hKt hu hF hFout
    hux hδ huxout hδout
  -- The structures there are `J_e(t)` along `u ∘ ψ_e`.
  have hend (i : ι) := ω.exists_eventually_norm_le_and_norm_fderiv_le_of_floerOperator_eq_zero
    (H := H i) (R := max R₁ 2) ((hHs i).of_le one_le_two) (hJe i)
    (hsol i) (hux i) (hδ i)
    (w := (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) ∘
      realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
    fun ζ hζ ↦ by rw [comp_apply, comp_apply, hJeq i ζ (max_lt_iff.1 hζ).1]
  have hendout := ω.exists_eventually_norm_le_and_norm_fderiv_le_of_floerOperator_eq_zero
    (H := fun t y ↦ -Hout (-t) y) (R := max R₁ 2) (hHouts.uncurry_neg_comp_neg.of_le one_le_two)
    hJout hsolout huxout hδout
    (w := (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) ∘ positiveEndChart inf)
    fun ζ hζ ↦ by rw [comp_apply, comp_apply, hJoutq ζ (max_lt_iff.1 hζ).1]
  exact {
    contDiffOn := hJu
    mul_self := fun z _ ↦ (J z (u z)).toContinuousLinearMap_mul_self
    exists_norm_le := exists_forall_norm_le_and_norm_fderiv_le_mul_sqrt_movingEndsWeight ha hJu
      fun
      | none => by simpa only [movingEndChart_none, comp_apply] using hendout
      | some i => by simpa only [movingEndChart_some, comp_apply] using hend i
    memLp := MeasureTheory.MemLp.mono_ac_top hMem areaMeasure_absolutelyContinuous
    apply_eq := .of_forall fun z b d ↦ by
      rw [floerConformalJetCoeff_apply, map_zero, smul_zero, add_zero] }

end MovingEnds

section Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {c : ι → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Fredholm index on spheres with moving input ends does not depend on the exponent.** Let
the coefficient field of the linearized Floer operator `D_u` on the conformal jets of
`movingEndsWeight c` be a Cauchy–Riemann field, as in
`TauCeti.SymplecticForm.isCauchyRiemannField_floerConformalJetCoeff_of_movingEnds`, and
`2 ≤ p < ∞`. If the realization `D_u : W^{1,2}_0 → L²` is Fredholm, then so is
`D_u : W^{1,p}_0 → Lᵖ`, for the norms of the cylindrical metric, with the same index. -/
theorem isFredholm_floerConformalW1pOperator_and_index_eq_of_movingEnds (ω : SymplecticForm E)
    {𝒥 : ℝ × ℝ → E →L[ℝ] E} {J : ℝ × ℝ → E → E →L[ℝ] E} {Ks Kt : ℝ × ℝ → E → ℝ} {u : ℝ × ℝ → E}
    (hM : IsCauchyRiemannField {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) 𝒥 (ω.floerConformalJetCoeff (movingEndsWeight c) J Ks Kt u))
    (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (hF : (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) J Ks Kt u).IsFredholm) :
    (ω.floerConformalW1pOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p J Ks Kt u).IsFredholm ∧
      (ω.floerConformalW1pOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p J Ks Kt u).index =
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) J Ks Kt u).index := by
  rw [floerConformalSobolevOperator_def] at hF ⊢
  rw [floerConformalW1pOperator_def]
  exact hM.isFredholm_and_index_eq_of_H1 (hasBoundedGeometry_movingEndsWeight c)
    (isHeight_movingEndsHeight c) hp hpt hF

end Fredholm

end TauCeti.SymplecticForm
