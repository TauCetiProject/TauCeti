/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.LatticeFieldTheory.Correlation

/-!
# Dependence of finite-volume lattice fields on the couplings

For an admissible single-site measure `ρ` on a finite set `V` of sites, the expectation
`⟨F⟩_J = ∫ F dμ_{V,J,ρ}` of an observable `F` that grows at most like `exp (c ∑_x φ_x²)`, in
particular of an observable of polynomial growth (`norm_le_abs_mul_exp_of_le_mul_one_add_pow`), is a
smooth function of the coupling `J : Sym2 V → ℝ`. Its derivative in the coordinate `J_{xy}`, where
`x ≠ y`, is the truncated correlation of `F` with `φ_x φ_y`:
`∂⟨F⟩/∂J_{xy} = ⟨F φ_x φ_y⟩ - ⟨F⟩ ⟨φ_x φ_y⟩`.

## Main declarations

* `TauCeti.LatticeFieldTheory.IsAdmissible.contDiff_integral_gibbsMeasure`: `J ↦ ⟨F⟩_J` is `C^∞`.
* `TauCeti.LatticeFieldTheory.IsAdmissible.fderiv_integral_gibbsMeasure_apply`: the derivative in
  the direction of a coupling `K` is `⟨(-H_K) F⟩ - ⟨-H_K⟩ ⟨F⟩`.
* `TauCeti.LatticeFieldTheory.IsAdmissible.hasDerivAt_integral_gibbsMeasure_update`: the partial
  derivative in the coordinate `J_{xy}`, `x ≠ y`. The derivative in a diagonal coordinate `J_{xx}`
  is zero (`hasDerivAt_integral_gibbsMeasure_update_diag`), since the diagonal does not enter the
  Hamiltonian.
* `TauCeti.LatticeFieldTheory.IsAdmissible.contDiff_toReal_partitionFunction` and
  `TauCeti.LatticeFieldTheory.IsAdmissible.fderiv_toReal_partitionFunction_apply`: the partition
  function is `C^∞` in the couplings, with derivative `Z_J ⟨-H_K⟩_J` in the direction of `K`.

## Proof

The Hamiltonian is linear in the coupling, so the unnormalized expectation
`N_F(J) = ∫ exp (-H_J) F dρ^{⊗V}` may be differentiated under the integral sign, with
`DN_F(J) K = N_{(-H_K) F}(J)`. On a ball of couplings the integrands are dominated by a multiple of
`exp (c ∑_x φ_x²)`, which is integrable because `ρ` is admissible. The observable `(-H_K) F`
satisfies the same growth hypothesis as `F`, so `N_F` is smooth by induction, and
`⟨F⟩_J = N_1(J)⁻¹ N_F(J)`.

## References

* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, the paragraph after Theorem 2.3,
  where the derivative is written for two-spin correlations of the spin O(n) model.
-/

public section

noncomputable section

open MeasureTheory Finset Filter
open scoped ENNReal Topology ContDiff

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : Measure ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The Hamiltonian as a linear form in the coupling -/

/-- `J ↦ -H_J(φ)` as a continuous linear form on the couplings. -/
private def negHamiltonianCLM (φ : V → ℝ) : (Sym2 V → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun J ↦ -hamiltonian J φ
      map_add' := fun J K ↦ by rw [hamiltonian_add_left, neg_add]
      map_smul' := fun a J ↦ by rw [hamiltonian_smul_left, RingHom.id_apply, smul_eq_mul, mul_neg] }
    (Fintype.card V / 2 * ∑ x, φ x ^ 2) fun J ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_neg] using
        (abs_hamiltonian_le_card_mul_norm J φ).trans_eq (by ring)

private theorem negHamiltonianCLM_apply (φ : V → ℝ) (J : Sym2 V → ℝ) :
    negHamiltonianCLM φ J = -hamiltonian J φ := (rfl)

private theorem norm_negHamiltonianCLM_le (φ : V → ℝ) :
    ‖negHamiltonianCLM φ‖ ≤ Fintype.card V / 2 * ∑ x, φ x ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem continuous_negHamiltonianCLM :
    Continuous (negHamiltonianCLM : (V → ℝ) → (Sym2 V → ℝ) →L[ℝ] ℝ) :=
  continuous_clm_apply.2 fun J ↦ (continuous_hamiltonian J).neg

/-- The Boltzmann weights of the couplings in the unit ball about `J₀` are dominated by one
exponential of `∑_x φ_x²`. -/
private theorem exp_neg_hamiltonian_le {J₀ J : Sym2 V → ℝ} (hJ : J ∈ Metric.ball J₀ 1)
    (φ : V → ℝ) :
    Real.exp (-hamiltonian J φ) ≤
      Real.exp (Fintype.card V * (‖J₀‖ + 1) / 2 * ∑ x, φ x ^ 2) := by
  have hnorm : ‖J‖ ≤ ‖J₀‖ + 1 := by
    have := norm_sub_norm_le J J₀
    linarith [mem_ball_iff_norm.1 hJ]
  refine Real.exp_le_exp.2 ((neg_le_abs _).trans ((abs_hamiltonian_le_card_mul_norm J φ).trans ?_))
  gcongr

namespace IsAdmissible

/-- `exp (-H_J) F` is integrable for the product measure. -/
private theorem integrable_exp_neg_hamiltonian_smul (hρ : IsAdmissible ρ) {F : (V → ℝ) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2))
    (J : Sym2 V → ℝ) :
    Integrable (fun φ ↦ Real.exp (-hamiltonian J φ) • F φ) (Measure.pi fun _ ↦ ρ) := by
  have hac := tilted_absolutelyContinuous (Measure.pi fun _ : V ↦ ρ) fun φ ↦ -hamiltonian J φ
  have h := hρ.integrable_gibbsMeasure_of_ae_norm_le (J := J)
    (by rw [gibbsMeasure_def]; exact hF.mono_ac hac) C c
    (by rw [gibbsMeasure_def]; exact hac.ae_le hFC)
  rwa [gibbsMeasure_def, integrable_tilted_iff
    (partitionFunction_ne_top_iff.mp (hρ.partitionFunction_ne_top J))] at h

/-- Multiplying by a Hamiltonian preserves the growth hypothesis. -/
private theorem norm_neg_hamiltonian_smul_le {F : (V → ℝ) → E} {C c : ℝ} (K : Sym2 V → ℝ)
    {φ : V → ℝ} (h : ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    ‖-hamiltonian K φ • F φ‖ ≤
      C * Real.exp ((Fintype.card V * ‖K‖ / 2 + c) * ∑ x, φ x ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, add_mul, Real.exp_add, mul_left_comm]
  refine mul_le_mul ((abs_hamiltonian_le_card_mul_norm K φ).trans ?_) h (norm_nonneg _)
    (Real.exp_pos _).le
  linarith [Real.add_one_le_exp (Fintype.card V * ‖K‖ / 2 * ∑ x, φ x ^ 2)]

/-- Differentiation under the integral sign for the unnormalized expectation
`N_F(J) = ∫ exp (-H_J) F dρ^{⊗V}`. -/
private theorem hasFDerivAt_integral_exp_smul (hρ : IsAdmissible ρ) {F : (V → ℝ) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2))
    (J₀ : Sym2 V → ℝ) :
    Integrable (fun φ ↦ Real.exp (-hamiltonian J₀ φ) • (negHamiltonianCLM φ).smulRight (F φ))
        (Measure.pi fun _ ↦ ρ) ∧
      HasFDerivAt (fun J ↦ ∫ φ, Real.exp (-hamiltonian J φ) • F φ ∂Measure.pi fun _ ↦ ρ)
        (∫ φ, Real.exp (-hamiltonian J₀ φ) • (negHamiltonianCLM φ).smulRight (F φ)
          ∂Measure.pi fun _ ↦ ρ) J₀ := by
  set M : ℝ := Fintype.card V * (‖J₀‖ + 1) / 2
  set N : ℝ := Fintype.card V / 2
  have hmeas : AEStronglyMeasurable
      (fun φ ↦ Real.exp (-hamiltonian J₀ φ) • (negHamiltonianCLM φ).smulRight (F φ))
      (Measure.pi fun _ ↦ ρ) := by
    refine (by fun_prop : Continuous fun φ : V → ℝ ↦
      Real.exp (-hamiltonian J₀ φ)).aestronglyMeasurable.smul ?_
    exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
      (continuous_negHamiltonianCLM.aestronglyMeasurable.prodMk hF)
  have hint : Integrable (fun φ : V → ℝ ↦ C * Real.exp ((M + N + c) * ∑ x, φ x ^ 2))
      (Measure.pi fun _ ↦ ρ) := (hρ.integrable_exp_mul_sum_sq _).const_mul C
  have hbound : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ∀ J ∈ Metric.ball J₀ 1,
      ‖Real.exp (-hamiltonian J φ) • (negHamiltonianCLM φ).smulRight (F φ)‖ ≤
        C * Real.exp ((M + N + c) * ∑ x, φ x ^ 2) := by
    filter_upwards [hFC] with φ hφ J hJ
    have h₁ : ‖negHamiltonianCLM φ‖ ≤ Real.exp (N * ∑ x, φ x ^ 2) :=
      (norm_negHamiltonianCLM_le φ).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, ContinuousLinearMap.norm_smulRight_apply]
    calc Real.exp (-hamiltonian J φ) * (‖negHamiltonianCLM φ‖ * ‖F φ‖)
        ≤ Real.exp (M * ∑ x, φ x ^ 2) *
            (Real.exp (N * ∑ x, φ x ^ 2) * (C * Real.exp (c * ∑ x, φ x ^ 2))) :=
          mul_le_mul (exp_neg_hamiltonian_le hJ φ)
            (mul_le_mul h₁ hφ (norm_nonneg _) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
      _ = C * Real.exp ((M + N + c) * ∑ x, φ x ^ 2) := by
          rw [add_mul, add_mul, Real.exp_add, Real.exp_add]
          ring
  refine ⟨hint.mono' hmeas
    (hbound.mono fun φ hφ ↦ hφ J₀ (Metric.mem_ball_self one_pos)), ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun J φ ↦ Real.exp (-hamiltonian J φ) • (negHamiltonianCLM φ).smulRight (F φ))
    (Metric.ball_mem_nhds J₀ one_pos)
    (.of_forall fun J ↦ (by fun_prop : Continuous fun φ : V → ℝ ↦
      Real.exp (-hamiltonian J φ)).aestronglyMeasurable.smul hF)
    (hρ.integrable_exp_neg_hamiltonian_smul hF hFC J₀) hmeas hbound hint
    (ae_of_all _ fun φ J _ ↦ ?_)
  have h := ((negHamiltonianCLM φ).hasFDerivAt (x := J)).exp.smul_const (F φ)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun K ↦ by
    simp [negHamiltonianCLM_apply, smul_smul])

/-- The unnormalized expectation is smooth in the coupling. -/
private theorem contDiff_integral_exp_smul (hρ : IsAdmissible ρ) (n : ℕ) :
    ∀ {F : (V → ℝ) → E}, AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ) → ∀ {C c : ℝ},
      (∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) →
      ContDiff ℝ n fun J : Sym2 V → ℝ ↦
        ∫ φ, Real.exp (-hamiltonian J φ) • F φ ∂Measure.pi fun _ ↦ ρ := by
  induction n with
  | zero =>
    intro F hF C c hFC
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun J ↦
      (hρ.hasFDerivAt_integral_exp_smul hF hFC J).2.continuousAt)
  | succ n ih =>
    intro F hF C c hFC
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun J ↦ (hρ.hasFDerivAt_integral_exp_smul hF hFC J).2.differentiableAt, by simp,
      fun K ↦ ?_⟩
    have hK := ih ((continuous_hamiltonian K).neg.aestronglyMeasurable.smul hF)
      (hFC.mono fun φ hφ ↦ norm_neg_hamiltonian_smul_le K hφ)
    convert hK using 2 with J
    obtain ⟨hint, hderiv⟩ := hρ.hasFDerivAt_integral_exp_smul hF hFC J
    rw [hderiv.fderiv, ContinuousLinearMap.integral_apply hint]
    simp [negHamiltonianCLM_apply]

/-! ### Smoothness and the derivative -/

private theorem toReal_partitionFunction_eq_integral_smul :
    (fun J : Sym2 V → ℝ ↦ (partitionFunction J ρ).toReal) =
      fun J ↦ ∫ φ, Real.exp (-hamiltonian J φ) • (1 : ℝ) ∂Measure.pi fun _ ↦ ρ := by
  funext J
  simp_rw [toReal_partitionFunction, smul_eq_mul, mul_one]

omit [DecidableEq V] in
private theorem ae_norm_one_le :
    ∀ᵐ φ : V → ℝ ∂Measure.pi fun _ ↦ ρ, ‖(1 : ℝ)‖ ≤ 1 * Real.exp (0 * ∑ x, φ x ^ 2) := by
  simp

/-- For an admissible single-site measure, the partition function is a smooth function of the
couplings. -/
theorem contDiff_toReal_partitionFunction (hρ : IsAdmissible ρ) :
    ContDiff ℝ ∞ fun J : Sym2 V → ℝ ↦ (partitionFunction J ρ).toReal := by
  rw [toReal_partitionFunction_eq_integral_smul]
  exact contDiff_infty.2 fun n ↦
    hρ.contDiff_integral_exp_smul n aestronglyMeasurable_const ae_norm_one_le

/-- The partition function of an admissible measure is nonzero for every coupling, unless the
product measure is zero. -/
private theorem toReal_partitionFunction_ne_zero (hρ : IsAdmissible ρ)
    (h₀ : Measure.pi (fun _ : V ↦ ρ) ≠ 0) (J : Sym2 V → ℝ) :
    (partitionFunction J ρ).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨mt partitionFunction_eq_zero_iff.1 h₀, hρ.partitionFunction_ne_top J⟩

/-- If the product measure is zero, so are all Gibbs measures. -/
private theorem gibbsMeasure_eq_zero (h₀ : Measure.pi (fun _ : V ↦ ρ) = 0) (J : Sym2 V → ℝ) :
    gibbsMeasure J ρ = 0 := by
  rw [gibbsMeasure_def, h₀, tilted_zero_measure]

/-- **Smooth dependence on the couplings.** For an admissible single-site measure and an observable
`F` of at most Gaussian growth, `‖F φ‖ ≤ C exp (c ∑_x φ_x²)`, the expectation `J ↦ ⟨F⟩_J` is a
`C^∞` function of the coupling. -/
theorem contDiff_integral_gibbsMeasure (hρ : IsAdmissible ρ) {F : (V → ℝ) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    ContDiff ℝ ∞ fun J : Sym2 V → ℝ ↦ ∫ φ, F φ ∂gibbsMeasure J ρ := by
  rcases eq_or_ne (Measure.pi fun _ : V ↦ ρ) 0 with h₀ | h₀
  · simp_rw [gibbsMeasure_eq_zero h₀, integral_zero_measure]
    exact contDiff_const
  simp_rw [integral_gibbsMeasure_eq_inv_smul]
  exact (hρ.contDiff_toReal_partitionFunction.inv (hρ.toReal_partitionFunction_ne_zero h₀)).smul
    (contDiff_infty.2 fun n ↦ hρ.contDiff_integral_exp_smul n hF hFC)

/-- The derivative of the unnormalized expectation in the direction of a coupling `K`, as an
expectation. -/
private theorem fderiv_integral_exp_smul_apply (hρ : IsAdmissible ρ)
    {F : (V → ℝ) → E} (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2))
    (J K : Sym2 V → ℝ) :
    fderiv ℝ (fun J : Sym2 V → ℝ ↦
        ∫ φ, Real.exp (-hamiltonian J φ) • F φ ∂Measure.pi fun _ ↦ ρ) J K =
      (partitionFunction J ρ).toReal • ∫ φ, -hamiltonian K φ • F φ ∂gibbsMeasure J ρ := by
  rcases eq_or_ne (Measure.pi fun _ : V ↦ ρ) 0 with h₀ | h₀
  · simp [h₀, gibbsMeasure_eq_zero h₀]
  obtain ⟨hint, hderiv⟩ := hρ.hasFDerivAt_integral_exp_smul hF hFC J
  rw [hderiv.fderiv, ContinuousLinearMap.integral_apply hint, integral_gibbsMeasure_eq_inv_smul,
    smul_inv_smul₀ (hρ.toReal_partitionFunction_ne_zero h₀ J)]
  simp [negHamiltonianCLM_apply]

/-- The derivative of the partition function in the direction of a coupling `K` is
`Z_J ⟨-H_K⟩_J`. -/
theorem fderiv_toReal_partitionFunction_apply (hρ : IsAdmissible ρ) (J K : Sym2 V → ℝ) :
    fderiv ℝ (fun J : Sym2 V → ℝ ↦ (partitionFunction J ρ).toReal) J K =
      (partitionFunction J ρ).toReal * ∫ φ, -hamiltonian K φ ∂gibbsMeasure J ρ := by
  rw [toReal_partitionFunction_eq_integral_smul,
    hρ.fderiv_integral_exp_smul_apply aestronglyMeasurable_const ae_norm_one_le]
  simp only [smul_eq_mul, mul_one]

/-- **The derivative in the couplings.** For an admissible single-site measure and an observable `F`
of at most Gaussian growth, the derivative of `J ↦ ⟨F⟩_J` in the direction of a coupling `K` is the
truncated correlation `⟨(-H_K) F⟩ - ⟨-H_K⟩ ⟨F⟩`. -/
theorem fderiv_integral_gibbsMeasure_apply (hρ : IsAdmissible ρ) {F : (V → ℝ) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2))
    (J K : Sym2 V → ℝ) :
    fderiv ℝ (fun J : Sym2 V → ℝ ↦ ∫ φ, F φ ∂gibbsMeasure J ρ) J K =
      (∫ φ, -hamiltonian K φ • F φ ∂gibbsMeasure J ρ) -
        (∫ φ, -hamiltonian K φ ∂gibbsMeasure J ρ) • ∫ φ, F φ ∂gibbsMeasure J ρ := by
  rcases eq_or_ne (Measure.pi fun _ : V ↦ ρ) 0 with h₀ | h₀
  · simp [gibbsMeasure_eq_zero h₀]
  have hZ := hρ.toReal_partitionFunction_ne_zero h₀ J
  -- Differentiate `Z_J ⟨F⟩_J = N_F(J)`.
  have hG : DifferentiableAt ℝ (fun J : Sym2 V → ℝ ↦ ∫ φ, F φ ∂gibbsMeasure J ρ) J :=
    (hρ.contDiff_integral_gibbsMeasure hF hFC).differentiable (by simp) J
  have hZd : DifferentiableAt ℝ (fun J : Sym2 V → ℝ ↦ (partitionFunction J ρ).toReal) J :=
    hρ.contDiff_toReal_partitionFunction.differentiable (by simp) J
  have hprod : (fun J : Sym2 V → ℝ ↦
      (partitionFunction J ρ).toReal • ∫ φ, F φ ∂gibbsMeasure J ρ) =
      fun J ↦ ∫ φ, Real.exp (-hamiltonian J φ) • F φ ∂Measure.pi fun _ ↦ ρ := by
    funext J
    rw [integral_gibbsMeasure_eq_inv_smul,
      smul_inv_smul₀ (hρ.toReal_partitionFunction_ne_zero h₀ J)]
  have h := congrArg (fun L ↦ L K) (hZd.hasFDerivAt.fun_smul hG.hasFDerivAt).fderiv
  rw [hprod, hρ.fderiv_integral_exp_smul_apply hF hFC] at h
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, hρ.fderiv_toReal_partitionFunction_apply, mul_smul,
    ← smul_add] at h
  rw [eq_sub_iff_add_eq]
  exact (smul_right_injective E hZ h).symm

/-- **The partial derivative in the coupling `J_{xy}`** of two distinct sites `x`, `y`:
`∂⟨F⟩/∂J_{xy} = ⟨φ_x φ_y F⟩ - ⟨φ_x φ_y⟩ ⟨F⟩`, for a vector-valued observable `F` of at most Gaussian
growth. The coordinate `J_{xy}` belongs to the unordered pair `{x, y}`. -/
theorem hasDerivAt_integral_gibbsMeasure_update_smul (hρ : IsAdmissible ρ)
    {F : (V → ℝ) → E} (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2))
    (J : Sym2 V → ℝ) {x y : V} (hxy : x ≠ y) :
    HasDerivAt (fun t ↦ ∫ φ, F φ ∂gibbsMeasure (Function.update J s(x, y) t) ρ)
      ((∫ φ, (φ x * φ y) • F φ ∂gibbsMeasure J ρ) -
        (∫ φ, φ x * φ y ∂gibbsMeasure J ρ) • ∫ φ, F φ ∂gibbsMeasure J ρ) (J s(x, y)) := by
  have hG : DifferentiableAt ℝ (fun J : Sym2 V → ℝ ↦ ∫ φ, F φ ∂gibbsMeasure J ρ)
      (Function.update J s(x, y) (J s(x, y))) :=
    (hρ.contDiff_integral_gibbsMeasure hF hFC).differentiable (by simp) _
  have h := hG.hasFDerivAt.comp_hasDerivAt (J s(x, y)) (hasDerivAt_update J s(x, y) (J s(x, y)))
  rw [Function.update_eq_self, hρ.fderiv_integral_gibbsMeasure_apply hF hFC] at h
  simpa only [hamiltonian_single_left hxy, one_mul, neg_neg, Function.comp_def] using h

/-- **The partial derivative in the coupling `J_{xy}`** of two distinct sites `x`, `y`, for a real
observable `F` of at most Gaussian growth: `∂⟨F⟩/∂J_{xy} = ⟨F φ_x φ_y⟩ - ⟨F⟩ ⟨φ_x φ_y⟩`. -/
theorem hasDerivAt_integral_gibbsMeasure_update (hρ : IsAdmissible ρ)
    {F : (V → ℝ) → ℝ} (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, |F φ| ≤ C * Real.exp (c * ∑ x, φ x ^ 2))
    (J : Sym2 V → ℝ) {x y : V} (hxy : x ≠ y) :
    HasDerivAt (fun t ↦ ∫ φ, F φ ∂gibbsMeasure (Function.update J s(x, y) t) ρ)
      ((∫ φ, F φ * (φ x * φ y) ∂gibbsMeasure J ρ) -
        (∫ φ, F φ ∂gibbsMeasure J ρ) * ∫ φ, φ x * φ y ∂gibbsMeasure J ρ) (J s(x, y)) := by
  simpa only [smul_eq_mul, mul_comm] using
    hρ.hasDerivAt_integral_gibbsMeasure_update_smul hF hFC J hxy

end IsAdmissible

/-- The derivative of an expectation in a diagonal coordinate `J_{xx}` is zero: the diagonal of the
coupling does not enter the Hamiltonian. No hypothesis on `ρ` or `F` is needed. -/
theorem hasDerivAt_integral_gibbsMeasure_update_diag (F : (V → ℝ) → E) (J : Sym2 V → ℝ) (x : V)
    (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ φ, F φ ∂gibbsMeasure (Function.update J s(x, x) t) ρ) 0 t := by
  have h (t : ℝ) : gibbsMeasure (Function.update J s(x, x) t) ρ = gibbsMeasure J ρ :=
    gibbsMeasure_congr fun a b hab ↦ Function.update_of_ne (by aesop) _ _
  simp_rw [h]
  exact hasDerivAt_const _ _

end TauCeti.LatticeFieldTheory
