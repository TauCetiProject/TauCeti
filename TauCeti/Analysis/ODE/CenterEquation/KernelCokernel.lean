/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.ODE.CenterEquation.LinearizedOperator
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.ODE.CompactlySupportedSolution
import TauCeti.Analysis.ODE.DysonSeries.ContDiff
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.FiniteDimension.DenseRange
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The kernel and cokernel of the linearized operator of a degenerate end

Let `W_u` and `L_u` be the weighted spaces of a degenerate end
(`TauCeti.DegenerateEndWeight.weightedSobolev`, `TauCeti.DegenerateEndWeight.weightedLp`) for
sections with values in a finite-dimensional space `E`, and let `B` be a smooth family of operators
on `E`. This file bounds the kernel and the cokernel of the linearized operator
`D = ∂_s + B : W_u → L_u` by the dimension of `E`, for every weight and without any hypothesis on
the behaviour of `B` at the two ends:

* the kernel of `D` has dimension at most `dim E`;
* the closure of the range of `D` has codimension at most `dim E`.

So `D` is Fredholm if and only if its range is closed, and then `|ind D| ≤ dim E`. The estimates at
the two ends are needed only for the closedness of the range.

Both bounds use the Dyson series `Ψ` of `B`, the solution of `Ψ' = Ψ B` with `Ψ(0) = 1`, for which
`(Ψ ξ)' = Ψ (ξ' + B ξ)`.

For the range, a test function `η` is `ξ' + B ξ` for a test function `ξ` exactly when
`∫ Ψ η = 0` (`TauCeti.exists_lineDerivOp_add_bilinLeftCLM_eq_iff`). So the range contains the
test functions that satisfy `dim E` linear conditions, and the test functions are dense in `L_u`.
The conditions need not be continuous for the norm of `L_u`, which is why only an upper bound
results.

For the kernel, let `x` be in the kernel of `D` with first component `x₀`, the limit of the
functions `σ^{1/2} ξ`. Integration by parts passes to the limit and shows that `Ψ σ^{-1/2} x₀` has
weak derivative zero, so it is constant, and `x₀` is determined by this vector of `E`. An element
of `W_u` is in turn determined by its first component
(`TauCeti.DegenerateEndWeight.injective_weightedSobolev_apply_zero`), since the other two are
weak derivatives.

The bounds are stated for a continuous operator `T : W_u → L_u` that is `ξ ↦ ξ' + B ξ` on test
functions. They apply to `TauCeti.DegenerateEndWeight.linearizedCLM` whenever it is given by this
formula, in particular along a trajectory with a degenerate end.

## Main results

* `TauCeti.DegenerateEndWeight.injective_weightedSobolev_apply_zero`: `W_u` embeds in `L^q(ℝ, E)`.
* `TauCeti.DegenerateEndWeight.finiteDimensional_ker_of_apply_toWeightedSobolev`,
  `TauCeti.DegenerateEndWeight.finrank_ker_le_of_apply_toWeightedSobolev`: the kernel has dimension
  at most `dim E`.
* `TauCeti.DegenerateEndWeight.finiteDimensional_quotient_closure_range_of_apply_toWeightedSobolev`,
  `TauCeti.DegenerateEndWeight.finrank_quotient_closure_range_le_of_apply_toWeightedSobolev`: the
  closure of the range has codimension at most `dim E`.
* `TauCeti.DegenerateEndWeight.isFredholm_iff_isClosed_range_of_apply_toWeightedSobolev`,
  `TauCeti.DegenerateEndWeight.abs_index_le_finrank_of_apply_toWeightedSobolev`: the Fredholm
  criterion and the bound for the index.
* `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_iff_isClosed_range`,
  `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocity_iff_isClosed_range`: the
  criterion for the linearized operator, for slowly varying weight data and along a trajectory with
  a degenerate end.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)] {B : ℝ → E →L[ℝ] E}

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

/-- The spaces `L^q(ℝ, E)` that contain the components of elements of `W_u` and `L_u`. -/
local notation:max "Lqℝ" => Lp E q (volume : Measure ℝ)

section Pairing

variable [CompleteSpace E]

/-- The pairing `f ↦ ∫ A f` of `L^q(ℝ, E)` with a test function `A` with values in operators. -/
private abbrev operatorPairing (A : 𝓓((⊤ : Opens ℝ), E →L[ℝ] E)) : Lqℝ →L[ℝ] E :=
  TestFunction.lpPairingCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) q volume A

/-- An identity between integrals of two components against compactly supported families of
operators holds on `W_u` when it holds for the test functions. -/
private theorem integral_apply_eq_of_forall_testFunction {A C : 𝓓((⊤ : Opens ℝ), E →L[ℝ] E)}
    {i j : Fin 3} (h : ∀ ξ : 𝓓ℝ, ∫ s, A s (w.weightedSobolevEmbedding q ξ i s) =
      ∫ s, C s (w.weightedSobolevEmbedding q ξ j s)) (x : w.weightedSobolev q) :
    ∫ s, A s ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) i s) =
      ∫ s, C s ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) j s) := by
  have key := congrFun ((w.denseRange_toWeightedSobolev q).equalizer
    (g := fun x : w.weightedSobolev q ↦ operatorPairing q A ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) i))
    (h := fun x : w.weightedSobolev q ↦ operatorPairing q C ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) j))
    ((operatorPairing q A).continuous.comp
      ((PiLp.continuous_apply 1 _ i).comp continuous_subtypeVal))
    ((operatorPairing q C).continuous.comp
      ((PiLp.continuous_apply 1 _ j).comp continuous_subtypeVal))
    (funext fun ξ ↦ by simpa using h ξ)) x
  simpa using key

omit [CompleteSpace E] in
/-- Integration by parts for a smooth real function and a test function. -/
private theorem integral_smul_deriv_eq_neg {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (φ : 𝓓ℝ) :
    ∫ s, ζ s • deriv φ s = -∫ s, deriv ζ s • φ s := by
  simpa using integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    (fun x _ ↦ (hζ.of_le (by simp)).contDiffAt) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport 1

end Pairing

/-- The inverse square root `σ^{-1/2}` of the weight is smooth. -/
private theorem contDiff_inv_sqrt_weight : ContDiff ℝ ∞ fun s ↦ (√(w.weight s))⁻¹ :=
  w.contDiff_sqrt_weight.inv fun s ↦ (w.sqrt_weight_pos s).ne'

section Complete

variable [CompleteSpace E]

/-- The second component of an element of `W_u` is the weak derivative of the first. -/
private theorem integral_smul_apply_one_eq (x : w.weightedSobolev q) {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ∫ s, ζ s • (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 1 s =
      ∫ s, (-deriv ζ s) • (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 s := by
  have h := w.integral_apply_eq_of_forall_testFunction q (i := 1) (j := 0)
    (A := ⟨fun s ↦ ζ s • ContinuousLinearMap.id ℝ E, hζ.smul contDiff_const,
      hζc.smul_right, by simp⟩)
    (C := ⟨fun s ↦ (-deriv ζ s) • ContinuousLinearMap.id ℝ E,
      (contDiff_infty_iff_deriv.1 hζ).2.neg.smul contDiff_const, hζc.deriv.neg.smul_right,
      by simp⟩) (fun ξ ↦ ?_) x
  · simpa using h
  have hibp := integral_smul_deriv_eq_neg hζ (w.sqrtWeightSMul ξ)
  rw [← integral_neg] at hibp
  refine Eq.trans (integral_congr_ae ?_) (hibp.trans (integral_congr_ae ?_))
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (lineDerivOpCLM ℝ 𝓓ℝ (1 : ℝ) (w.sqrtWeightSMul ξ))] with s hs
    rw [weightedSobolevEmbedding_apply_one, hs, lineDerivOpCLM_apply,
      TestFunction.lineDerivOp_one_apply_eq_deriv]
    simp
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (w.sqrtWeightSMul ξ)] with s hs
    simp [hs, smul_comm (deriv ζ s)]

/-- The third component `σ (P ξ)'` of an element of `W_u` is determined weakly by the first. -/
private theorem exists_integral_smul_apply_two_eq {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) : ∃ C : ℝ → E →L[ℝ] E, ∀ x : w.weightedSobolev q,
      ∫ s, ζ s • (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 2 s =
        ∫ s, C s ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 s) := by
  have hσ := hζ.mul w.contDiff_weight
  have hσc : HasCompactSupport fun s ↦ ζ s * w.weight s := hζc.mul_right
  refine ⟨fun s ↦ (-(deriv (fun s ↦ ζ s * w.weight s) s * (√(w.weight s))⁻¹)) • w.proj s,
    fun x ↦ ?_⟩
  have h := w.integral_apply_eq_of_forall_testFunction q (i := 2) (j := 0)
    (A := ⟨fun s ↦ ζ s • ContinuousLinearMap.id ℝ E, hζ.smul contDiff_const,
      hζc.smul_right, by simp⟩)
    (C := ⟨fun s ↦ (-(deriv (fun s ↦ ζ s * w.weight s) s * (√(w.weight s))⁻¹)) • w.proj s,
      ((contDiff_infty_iff_deriv.1 hσ).2.mul w.contDiff_inv_sqrt_weight).neg.smul w.contDiff_proj,
      hσc.deriv.mul_right.neg.smul_right, by simp⟩) (fun ξ ↦ ?_) x
  · simpa using h
  have hibp := integral_smul_deriv_eq_neg hσ (w.projApply ξ)
  rw [← integral_neg] at hibp
  refine Eq.trans (integral_congr_ae ?_) (hibp.trans (integral_congr_ae ?_))
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (w.weightSMul (lineDerivOpCLM ℝ 𝓓ℝ (1 : ℝ) (w.projApply ξ)))] with s hs
    rw [weightedSobolevEmbedding_apply_two, hs, weightSMul_apply, lineDerivOpCLM_apply,
      TestFunction.lineDerivOp_one_apply_eq_deriv]
    simp [smul_smul, mul_comm]
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (w.sqrtWeightSMul ξ)] with s hs
    rw [weightedSobolevEmbedding_apply_zero, hs, sqrtWeightSMul_apply, projApply_apply]
    change _ = (-(deriv (fun s ↦ ζ s * w.weight s) s * (√(w.weight s))⁻¹) • w.proj s)
      (√(w.weight s) • ξ s)
    rw [smul_apply, map_smul, smul_smul, neg_mul, mul_assoc,
      inv_mul_cancel₀ (w.sqrt_weight_pos s).ne', mul_one, neg_smul]

/-- **`W_u` embeds in `L^q(ℝ, E)`.** An element of `W_u` is determined by its first component
`σ^{1/2} ξ`: the other two, `(σ^{1/2} ξ)'` and `σ (P ξ)'`, are weak derivatives computed from it. -/
theorem injective_weightedSobolev_apply_zero : Function.Injective
    fun x : w.weightedSobolev q ↦ (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 := by
  suffices h : ∀ x : w.weightedSobolev q, (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 = 0 → x = 0 from
    fun x y hxy ↦ sub_eq_zero.1 (h (x - y) (by simpa [sub_eq_zero] using hxy))
  intro x hx
  have h0 : ∀ᵐ s, (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 s = 0 := Lp.eq_zero_iff_ae_eq_zero.1 hx
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  · exact hx
  · refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun ζ ↦ ?_
    exact (w.integral_smul_apply_one_eq q x ζ.contDiff ζ.hasCompactSupport).trans
      (integral_eq_zero_of_ae (h0.mono fun s hs ↦ by simp [hs]))
  · refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun ζ ↦ ?_
    obtain ⟨C, hC⟩ := w.exists_integral_smul_apply_two_eq q ζ.contDiff ζ.hasCompactSupport
    exact (hC x).trans (integral_eq_zero_of_ae (h0.mono fun s hs ↦ by simp [hs]))

variable {q} {T : w.weightedSobolev q →L[ℝ] w.weightedLp q}

/-- On test functions, `∫ ψ' Ψ ξ = -∫ ψ Ψ (ξ' + B ξ)` for the Dyson series `Ψ` of `B`. -/
private theorem integral_deriv_smul_dysonSeries_testFunction (hB : ContDiff ℝ ∞ B) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (ξ : 𝓓ℝ) :
    ∫ s, deriv ψ s • dysonSeries B s (ξ s) = -∫ s, ψ s • dysonSeries B s
      ((∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) s) := by
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have h := integral_smul_deriv_eq_neg hψ
    (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hΨ ξ)
  have hd (s : ℝ) := (hasDerivAt_dysonSeries_apply hB.continuous
    ((ξ.contDiff.differentiable (by simp)) s).hasDerivAt).deriv
  simp only [TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply, hd] at h
  simp only [lineDerivOp_add_bilinLeftCLM_apply, h, neg_neg]

/-- An element of the kernel of `∂_s + B : W_u → L_u` is a weak solution: `Ψ σ^{-1/2} x₀` has weak
derivative zero, for the Dyson series `Ψ` of `B` and the first component `x₀ = σ^{1/2} ξ`. -/
private theorem integral_deriv_smul_dysonSeries_eq_zero (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ))
    {x : w.weightedSobolev q} (hx : T x = 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ s, deriv ψ s • (√(w.weight s))⁻¹ •
      dysonSeries B s ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 s) = 0 := by
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have hρ := w.contDiff_inv_sqrt_weight
  let L : Lqℝ →L[ℝ] E := operatorPairing q
    ⟨fun s ↦ (deriv ψ s * (√(w.weight s))⁻¹) • dysonSeries B s,
      ((contDiff_infty_iff_deriv.1 hψ).2.mul hρ).smul hΨ, hψc.deriv.mul_right.smul_right,
      by simp⟩
  have hL (f : Lqℝ) : L f = ∫ s, ((deriv ψ s * (√(w.weight s))⁻¹) • dysonSeries B s) (f s) :=
    TestFunction.lpPairingCLM_apply _ _ f
  let M : Lqℝ →L[ℝ] E := operatorPairing q
    ⟨fun s ↦ (ψ s * (√(w.weight s))⁻¹) • dysonSeries B s,
      (hψ.mul hρ).smul hΨ, hψc.mul_right.smul_right, by simp⟩
  have hM (f : Lqℝ) : M f = ∫ s, ((ψ s * (√(w.weight s))⁻¹) • dysonSeries B s) (f s) :=
    TestFunction.lpPairingCLM_apply _ _ f
  have hcancel (φ : 𝓓ℝ) (c : ℝ) (s : ℝ) : ((c * (√(w.weight s))⁻¹) • dysonSeries B s)
      (w.sqrtWeightSMul φ s) = c • dysonSeries B s (φ s) := by
    rw [sqrtWeightSMul_apply, smul_apply, map_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (w.sqrt_weight_pos s).ne', mul_one]
  have key (x : w.weightedSobolev q) : L ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0) =
      -M ((T x : PiLp 1 fun _ : Fin 2 ↦ Lqℝ) 0) := by
    refine congrFun ((w.denseRange_toWeightedSobolev q).equalizer
      (g := fun x : w.weightedSobolev q ↦ L ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0))
      (h := fun x : w.weightedSobolev q ↦ -M ((T x : PiLp 1 fun _ : Fin 2 ↦ Lqℝ) 0))
      (L.continuous.comp ((PiLp.continuous_apply 1 _ 0).comp continuous_subtypeVal))
      (M.continuous.comp ((PiLp.continuous_apply 1 _ 0).comp
        (continuous_subtypeVal.comp T.continuous))).neg (funext fun ξ ↦ ?_)) x
    simp only [Function.comp_apply, hT, coe_toWeightedSobolev, coe_toWeightedLp,
      weightedSobolevEmbedding_apply_zero, weightedLpEmbedding_apply_zero, hL, hM]
    refine Eq.trans (integral_congr_ae ?_)
      ((integral_deriv_smul_dysonSeries_testFunction hB hψ ξ).trans
        (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
        (w.sqrtWeightSMul ξ)] with s hs
      rw [hs, hcancel]
    · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
        (w.sqrtWeightSMul (∂_{(1 : ℝ)} ξ +
          TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ))] with s hs
      rw [hs, hcancel]
  have h := key x
  rw [hx, hL] at h
  simpa [mul_smul] using h

/-- There is a continuous linear map `W_u → E` that is injective on the kernel of `∂_s + B`. -/
private theorem exists_clm_injective_on_ker (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    ∃ L : w.weightedSobolev q →L[ℝ] E, ∀ x, T x = 0 → L x = 0 → x = 0 := by
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have hρ := w.contDiff_inv_sqrt_weight
  obtain ⟨φ, -, -, hφ⟩ := TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    (μ := (volume : Measure ℝ)) isOpen_univ univ_nonempty (subset_univ _)
  -- the average of the constant `Ψ σ^{-1/2} x₀` against `φ`
  let L : Lqℝ →L[ℝ] E := operatorPairing q
    ⟨fun s ↦ (φ s * (√(w.weight s))⁻¹) • dysonSeries B s,
      (φ.contDiff.mul hρ).smul hΨ, φ.hasCompactSupport.mul_right.smul_right, by simp⟩
  have hL (f : Lqℝ) : L f = ∫ s, ((φ s * (√(w.weight s))⁻¹) • dysonSeries B s) (f s) :=
    TestFunction.lpPairingCLM_apply _ _ f
  refine ⟨L ∘L PiLp.proj 1 (fun _ : Fin 3 ↦ Lqℝ) 0 ∘L (w.weightedSobolev q).subtypeL,
    fun x hx hLx ↦ w.injective_weightedSobolev_apply_zero q ?_⟩
  set f : Lqℝ := (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 with hf
  have hLf : ∫ s, φ s • (√(w.weight s))⁻¹ • dysonSeries B s (f s) = 0 := by
    simpa [hL, mul_smul, ← hf] using hLx
  have hloc : LocallyIntegrable fun s ↦ (√(w.weight s))⁻¹ • dysonSeries B s (f s) :=
    (((Lp.memLp f).locallyIntegrable Fact.out).continuous_clm_apply hΨ.continuous).continuous_smul
      hρ.continuous
  have hzero : ∀ᵐ s, (√(w.weight s))⁻¹ • dysonSeries B s (f s) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc ↦ ?_
    -- `g - (∫ g) φ` is the derivative of a test function
    obtain ⟨R, hR⟩ := (hgc.isCompact.union φ.hasCompactSupport.isCompact).isBounded.subset_ball 0
    rw [Real.ball_eq_Ioo, union_subset_iff] at hR
    obtain ⟨ψ, hψ, hψs, hψd⟩ := hg.exists_contDiff_deriv_eq_sub_integral_mul (n := ⊤) hR.1
      φ.contDiff hR.2 hφ
    have h := w.integral_deriv_smul_dysonSeries_eq_zero hB hT hx (by simpa using hψ)
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self))
    have hi (u : ℝ → ℝ) (hu : Continuous u) (huc : HasCompactSupport u) :
        Integrable fun s ↦ u s • (√(w.weight s))⁻¹ • dysonSeries B s (f s) :=
      hloc.integrable_smul_left_of_hasCompactSupport hu huc
    simp only [hψd, sub_smul, mul_smul, ← hf] at h
    have hiφ : Integrable fun s ↦
        (∫ y, g y) • φ s • (√(w.weight s))⁻¹ • dysonSeries B s (f s) :=
      (hi φ φ.continuous φ.hasCompactSupport).smul (∫ y, g y)
    rwa [integral_sub (hi g hg.continuous hgc) hiφ, integral_smul, hLf, smul_zero, sub_zero] at h
  refine Lp.eq_zero_iff_ae_eq_zero.2 (hzero.mono fun s hs ↦ ?_)
  have h := (smul_eq_zero.1 hs).resolve_left (inv_ne_zero (w.sqrt_weight_pos s).ne')
  have hinv : dysonSeriesLeft (-B) s * dysonSeries B s = 1 := by
    simpa using dysonSeriesLeft_mul_dysonSeries_neg hB.continuous.neg s
  simpa [h] using (DFunLike.congr_fun hinv (f s)).symm

end Complete

section FiniteDimensional

variable [FiniteDimensional ℝ E] {q} {T : w.weightedSobolev q →L[ℝ] w.weightedLp q}

/-- The kernel of `∂_s + B : W_u → L_u` embeds linearly in the finite-dimensional space `E`. -/
private theorem exists_linearMap_ker_injective (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    ∃ L : T.ker →ₗ[ℝ] E, Function.Injective L := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hL⟩ := w.exists_clm_injective_on_ker hB hT
  exact ⟨(L : w.weightedSobolev q →ₗ[ℝ] E).domRestrict T.ker,
    (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (hL x x.property hx)⟩

/-- **The kernel of `∂_s + B : W_u → L_u` is finite dimensional.** Here `T : W_u → L_u` is a
continuous operator that is `ξ ↦ ξ' + B ξ` on test functions, for a smooth family `B` of operators
on a finite-dimensional space `E`. An element of its kernel is a weak solution of the equation, and
is determined by one vector of `E`. -/
theorem finiteDimensional_ker_of_apply_toWeightedSobolev (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    FiniteDimensional ℝ T.ker :=
  have ⟨_, hL⟩ := w.exists_linearMap_ker_injective hB hT
  .of_injective _ hL

/-- The kernel of `∂_s + B : W_u → L_u` has dimension at most `dim E`. -/
theorem finrank_ker_le_of_apply_toWeightedSobolev (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    Module.finrank ℝ T.ker ≤ Module.finrank ℝ E :=
  have ⟨_, hL⟩ := w.exists_linearMap_ker_injective hB hT
  LinearMap.finrank_le_finrank_of_injective hL

/-- The integral `m η = ∫ Ψ η` against the Dyson series `Ψ` of `B`, as a linear map from the test
functions to `E`: when it vanishes, `η` is in the range of `∂_s + B : W_u → L_u`. -/
private theorem exists_linearMap_ker_le_comap_range (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    ∃ m : 𝓓ℝ →ₗ[ℝ] E, LinearMap.ker m ≤ T.range.comap (w.toWeightedLp q) := by
  have := FiniteDimensional.completeSpace ℝ E
  refine ⟨(TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.apply ℝ E) volume
    (dysonSeries B) : 𝓓ℝ →L[ℝ] E), fun η hη ↦ ?_⟩
  have hη' : ∫ s, dysonSeries B s (η s) = 0 := by
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      TestFunction.integralAgainstBilinCLM_eq_integral
        ((continuous_dysonSeries hB.continuous).locallyIntegrable.locallyIntegrableOn _)] at hη
  obtain ⟨ξ, hξ⟩ := (exists_lineDerivOp_add_bilinLeftCLM_eq_iff hB η).2 hη'
  exact ⟨w.toWeightedSobolev q ξ, by simp [hT, hξ]⟩

/-- **The closure of the range of `∂_s + B : W_u → L_u` has finite codimension.** Here
`T : W_u → L_u` is a continuous operator that is `ξ ↦ ξ' + B ξ` on test functions, for a smooth
family `B` of operators on a finite-dimensional space `E`. -/
theorem finiteDimensional_quotient_closure_range_of_apply_toWeightedSobolev
    (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    FiniteDimensional ℝ (w.weightedLp q ⧸ T.range.topologicalClosure) :=
  have ⟨_, hm⟩ := w.exists_linearMap_ker_le_comap_range hB hT
  Submodule.finiteDimensional_quotient_of_ker_le_comap (w.denseRange_toWeightedLp q)
    T.range.isClosed_topologicalClosure
    (hm.trans (Submodule.comap_mono T.range.le_topologicalClosure))

/-- The closure of the range of `∂_s + B : W_u → L_u` has codimension at most `dim E`. -/
theorem finrank_quotient_closure_range_le_of_apply_toWeightedSobolev
    (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    Module.finrank ℝ (w.weightedLp q ⧸ T.range.topologicalClosure) ≤ Module.finrank ℝ E :=
  have ⟨_, hm⟩ := w.exists_linearMap_ker_le_comap_range hB hT
  Submodule.finrank_quotient_le_of_ker_le_comap (w.denseRange_toWeightedLp q)
    T.range.isClosed_topologicalClosure
    (hm.trans (Submodule.comap_mono T.range.le_topologicalClosure))

/-- **`∂_s + B : W_u → L_u` is Fredholm as soon as its range is closed**, over a finite-dimensional
space `E`: its kernel and the quotient by the closure of its range are always finite dimensional. -/
theorem isFredholm_iff_isClosed_range_of_apply_toWeightedSobolev (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)) :
    T.IsFredholm ↔ IsClosed (T.range : Set (w.weightedLp q)) := by
  have := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun h ↦ h.isClosed_range, fun h ↦ .of_finite_ker_coker T
    (w.finiteDimensional_ker_of_apply_toWeightedSobolev hB hT) ?_⟩
  have hq := w.finiteDimensional_quotient_closure_range_of_apply_toWeightedSobolev hB hT
  rwa [h.submodule_topologicalClosure_eq] at hq

/-- The index of `∂_s + B : W_u → L_u` is between `-dim E` and `dim E` when its range is closed. -/
theorem abs_index_le_finrank_of_apply_toWeightedSobolev (hB : ContDiff ℝ ∞ B)
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ))
    (h : IsClosed (T.range : Set (w.weightedLp q))) :
    |T.index| ≤ Module.finrank ℝ E := by
  have hk := w.finrank_ker_le_of_apply_toWeightedSobolev hB hT
  have hc := w.finrank_quotient_closure_range_le_of_apply_toWeightedSobolev hB hT
  rw [h.submodule_topologicalClosure_eq] at hc
  rw [ContinuousLinearMap.index_def, LinearMap.index_eq_finrank_sub, abs_le]
  constructor <;> omega

variable (q) in
/-- **The linearized operator `∂_s + B : W_u → L_u` is Fredholm if and only if its range is
closed**, over a finite-dimensional space `E`, when the weight and the operator family of the weight
vary slowly, `B` is bounded and its composite with the operator family of the weight is small. -/
theorem isFredholm_linearizedCLM_iff_isClosed_range (hB : ContDiff ℝ ∞ B) {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    haveI := FiniteDimensional.completeSpace ℝ E
    (w.linearizedCLM q hB).IsFredholm ↔
      IsClosed ((w.linearizedCLM q hB).range : Set (w.weightedLp q)) :=
  haveI := FiniteDimensional.completeSpace ℝ E
  w.isFredholm_iff_isClosed_range_of_apply_toWeightedSobolev hB
    (w.linearizedCLM_toWeightedSobolev q hB hρ hP hBK hPB)

end FiniteDimensional

section OfVelocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E} {B : ℝ → E →L[ℝ] E} {c a K : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **Along a trajectory with a degenerate end, the linearized operator `∂_s + B : W_u → L_u` is
Fredholm if and only if its range is closed**, over a finite-dimensional space. Here the velocity
`v` is smooth and never vanishes, with the fold estimates `s⁻² = O(‖v s‖)` and `v' = O(s⁻³)` at
`+∞`, and `B` is a smooth bounded family of symmetric operators with `v' + B v = 0`. -/
theorem isFredholm_linearizedCLM_ofVelocity_iff_isClosed_range (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hBs : ContDiff ℝ ∞ B) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocity v c a hv hne hc).linearizedCLM q hBs).IsFredholm ↔
      IsClosed (((ofVelocity v c a hv hne hc).linearizedCLM q hBs).range :
        Set ((ofVelocity v c a hv hne hc).weightedLp q)) :=
  haveI := FiniteDimensional.completeSpace ℝ E
  (ofVelocity v c a hv hne hc).isFredholm_iff_isClosed_range_of_apply_toWeightedSobolev hBs
    (linearizedCLM_toWeightedSobolev_ofVelocity q hv hne hc hBs hBK hB hBv hfold hfold')

end OfVelocity

end DegenerateEndWeight

end TauCeti
