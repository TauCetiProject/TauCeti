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
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Height
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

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
  chart (`TauCeti.Floer.norm_fderiv_movingEndChart_le_mul_sqrt_movingEndsWeight`). Hence a map which
  is `C¹` off the centers and bounded in `C¹` in the charts far out on every end is bounded with
  bounded gradient in the metric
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
point `ψ_e(ζ)` of the end `e`, beyond the height `0`, the gradient of a differentiable map `w` is at
most `√ρ` times the derivative of `w ∘ ψ_e` at `ζ`, for the cylindrical weight `ρ`. -/
theorem norm_fderiv_movingEndChart_le_mul_sqrt_movingEndsWeight {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ha : ∀ i, a i ≠ 0) (e : Option ι) {w : ℝ × ℝ → W}
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) (hw : DifferentiableAt ℝ w (movingEndChart c a e ζ)) :
    ‖fderiv ℝ w (movingEndChart c a e ζ)‖ ≤
      ‖fderiv ℝ (w ∘ movingEndChart c a e) ζ‖ * √(movingEndsWeight c (movingEndChart c a e ζ)) := by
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
    refine ⟨h₀.trans hBe, (norm_fderiv_movingEndChart_le_mul_sqrt_movingEndsWeight ha e
      ((hT T le_rfl).2.trans hζ.1.le) ((hw.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt
        one_ne_zero)).trans ?_⟩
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

/-- **The structures along a cylindrical end are bounded in `C¹`.** Let `v` be a map which beyond a
height `R` is differentiable and solves the Floer equation of `(J_t, 0, H_t)`, for a `C¹` family of
structures and a jointly `C²` Hamiltonian, with loops converging uniformly on `[0, 1]` and slice
defects tending uniformly to zero. If `w(s, t) = J_t(v(s, t))` beyond the height `R`, then far out,
over the band `t ∈ [0, 1]`, `w` is bounded with bounded derivative. -/
private theorem exists_eventually_norm_le_and_norm_fderiv_le_of_floerOperator_eq_zero
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} {x : ℝ → V} (hx : ContinuousOn x (Icc 0 1)) {R : ℝ}
    (hv : ∀ ζ : ℝ × ℝ, R < ζ.1 → DifferentiableAt ℝ v ζ ∧
      ω.floerOperator (fun p y ↦ (J p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v ζ = 0)
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) v
      (s, t)) 0 atTop (Icc 0 1))
    {w : ℝ × ℝ → V →L[ℝ] V}
    (hw : ∀ ζ : ℝ × ℝ, R < ζ.1 → w ζ = (J ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap) :
    ∃ B, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t)‖ ≤ B ∧ ‖fderiv ℝ w (s, t)‖ ≤ B := by
  set j : ℝ × V → V →L[ℝ] V := fun p ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap
  have hX := (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous
  -- Far out, everything that enters the chain rule is bounded.
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx
    hJ.continuous hvx
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx
    (hJ.continuous_fderiv one_ne_zero) hvx
  obtain ⟨BX, hBX⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx
    hX hvx
  obtain ⟨Bδ, hBδ⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn
    continuousOn_const (g := Prod.snd) continuous_snd hδ
  refine ⟨max B₀ (B₁ * max 1 (B₀ * Bδ + (Bδ + BX))), ?_⟩
  filter_upwards [hB₀, hB₁, hBX, hBδ, eventually_gt_atTop R] with s h₀ h₁ hX' hδ' hs t ht
  obtain ⟨hvd, hfl⟩ := hv (s, t) hs
  have hj : ‖j (t, v (s, t))‖ ≤ B₀ := h₀ t ht
  have hδt := hδ' t ht
  simp only [sliceDefect_def] at hδt
  rw [hw (s, t) hs]
  refine ⟨hj.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  -- `∂t v` is the slice defect plus the Hamiltonian vector field, and `∂s v` is `-J` applied to
  -- the slice defect.
  have hdt : ‖fderiv ℝ v (s, t) (0, 1)‖ ≤ Bδ + BX := by
    rw [← sub_add_cancel (fderiv ℝ v (s, t) (0, 1)) (ω.hamiltonianVectorField (H t) (v (s, t)))]
    exact norm_add_le_of_le hδt (hX' t ht)
  have hds : ‖fderiv ℝ v (s, t) (1, 0)‖ ≤ B₀ * Bδ := by
    rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
      hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hfl
    rw [eq_neg_of_add_eq_zero_left hfl, norm_neg]
    exact ((j (t, v (s, t))).le_opNorm _).trans
      (mul_le_mul hj hδt (norm_nonneg _) ((norm_nonneg _).trans hj))
  have hD : ‖fderiv ℝ v (s, t)‖ ≤ B₀ * Bδ + (Bδ + BX) :=
    (ContinuousLinearMap.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one _).trans
      (add_le_add hds hdt)
  have hcomp : HasFDerivAt (j ∘ fun ζ : ℝ × ℝ ↦ (ζ.2, v ζ))
      ((fderiv ℝ j (t, v (s, t))).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ v (s, t))))
      (s, t) :=
    ((hJ.differentiable one_ne_zero) (t, v (s, t))).hasFDerivAt.comp (s, t)
      (hasFDerivAt_snd.prodMk hvd.hasFDerivAt)
  have hwj : w =ᶠ[𝓝 (s, t)] j ∘ fun ζ : ℝ × ℝ ↦ (ζ.2, v ζ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs] with ζ hζ
    exact hw ζ hζ
  rw [hwj.fderiv_eq, hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h₁ t ht) ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (h₁ t ht)))
  exact (ContinuousLinearMap.opNorm_prod _ _).trans_le
    (max_le_max (ContinuousLinearMap.norm_snd_le ..) hD)

/-- **A solution read in a holomorphic chart.** Let `ψ` be differentiable at `ζ` with
complex-linear derivative, and let the perturbation, differentiable in the target point, pull back
at `ζ` to the cylindrical datum `H(t) dt`, with structures `J_e(t)` at `ψ ζ`. If `u` solves the
Floer equation at `ψ ζ`, then `u ∘ ψ` solves that of `(J_e, 0, H)` at `ζ`. -/
private theorem floerOperator_comp_eq_zero_of_perturbationPullback (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {H : ℝ → V → ℝ} {u : ℝ × ℝ → V} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hJζ : J (ψ ζ) = Je ζ.2) (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = H ζ.2)
    (hu : DifferentiableAt ℝ u (ψ ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ ψ) ζ = 0 := by
  have h := ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback hψ hu
    (hKs.differentiable two_ne_zero _) (hKt.differentiable two_ne_zero _) hψJ hF
  rw [hJζ, ω.perturbedFDeriv_congr (Ks' := fun _ _ ↦ 0) (Kt' := fun p ↦ H p.2) (u ∘ ψ) hKs₀
    hKtH] at h
  exact (ω.floerOperator_eq_zero_iff (fun p ↦ Je p.2) _ _ _ _).2 h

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
  obtain ⟨r, -, hψ, hψJ, -, hK', hKs₀, hKtH, -⟩ :=
    exists_det_fderiv_eq_sq_and_perturbationPullback_realChart_of_two_le (Hout := Hout)
      hH hHs ha hsep hout hζ.le
  have hud := (hu _ (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep ha
    (two_pos.trans hζ))).differentiableAt one_ne_zero
  rw [ω.perturbedFDeriv_congr
    (Ks' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
      Complex.I) u hK.1 hK.2] at hF
  exact ⟨hud.comp ζ hψ, ω.floerOperator_comp_eq_zero_of_perturbationPullback (H := H i)
    hψ hψJ hJeq (hK' 1) (hK' Complex.I) hKs₀ hKtH hud hF⟩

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
  obtain ⟨r, -, hψ, hψJ, -, hK', hKs₀, hKtH, -⟩ :=
    exists_det_fderiv_eq_sq_and_perturbationPullback_positiveEndChart_inf (H := H) hHout hHouts
      hout hζ.le
  have hud : DifferentiableAt ℝ u (positiveEndChart inf ζ) := by
    refine (hu _ fun i h ↦ ?_).differentiableAt one_ne_zero
    -- Beyond the height `2` the point lies outside the disc that contains the centers.
    have h₁ := norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2
    have h₂ : Real.exp (2 * π) < Real.exp (2 * π * ζ.1) :=
      Real.exp_lt_exp.2 (by nlinarith [pi_pos])
    rw [Prod.mk.eta, h] at h₁
    linarith [hout i, norm_nonneg (a i)]
  rw [ω.perturbedFDeriv_congr
    (Ks' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
      Complex.I) u hK.1 hK.2] at hF
  exact ⟨hud.comp ζ hψ, ω.floerOperator_comp_eq_zero_of_perturbationPullback
    (H := fun t y ↦ -Hout (-t) y) hψ hψJ hJeq (hK' 1) (hK' Complex.I) hKs₀ hKtH hud hF⟩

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
    (hx : ∀ i, ContinuousOn (x i) (Icc 0 1)) {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xout : ℝ → V} (hxout : ContinuousOn xout (Icc 0 1)) {Jout : ℝ → V → AlmostComplexStructure V}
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
  have hMem := ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout hx hJe
    hxout hJout hJeq hJoutq hK hKout hJ hKs hKt hu hF hFout hux hδ huxout hδout
  -- In the chart of an end the structures are `J_e(t)` along `u ∘ ψ_e`, which solves the end
  -- equation.
  have hend (i : ι) := ω.exists_eventually_norm_le_and_norm_fderiv_le_of_floerOperator_eq_zero
    (H := H i) (R := max R₁ 2) (hHs i) (hJe i) (hx i)
    (fun ζ hζ ↦ have h := max_lt_iff.1 hζ
      ω.differentiableAt_and_floerOperator_comp_realChart_eq_zero (hH i) (hHs i) (ha i) hsep hout
        h.2 (hJeq i ζ h.1) (hK i ζ h.1) hu (hF i ζ h.1)) (hux i) (hδ i)
    (w := (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) ∘
      realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
    fun ζ hζ ↦ by rw [comp_apply, comp_apply, hJeq i ζ (max_lt_iff.1 hζ).1]
  have hendout := ω.exists_eventually_norm_le_and_norm_fderiv_le_of_floerOperator_eq_zero
    (H := fun t y ↦ -Hout (-t) y) (R := max R₁ 2) hHouts.uncurry_neg_comp_neg hJout hxout
    (fun ζ hζ ↦ have h := max_lt_iff.1 hζ
      ω.differentiableAt_and_floerOperator_comp_positiveEndChart_inf_eq_zero hHout hHouts hout
        h.2 (hJoutq ζ h.1) (hKout ζ h.1) hu (hFout ζ h.1)) huxout hδout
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
