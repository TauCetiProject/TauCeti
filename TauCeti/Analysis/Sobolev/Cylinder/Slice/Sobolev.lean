/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Fourier
public import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Sections of `W^{1,2}` of the cylinder as paths of loops

Let `F` be a complex Hilbert space. An element `x = (ξ, ξ_s, ξ_t)` of the Sobolev space
`W^{1,2}(ℝ × S¹, F)` of the cylinder (`TauCeti.CylinderSobolev.H1`) is a section `ξ` with its two
weak partial derivatives. Reading each slice `ξ(s, ·)` as a loop in `H⁰(S¹, F)` through its Fourier
coefficients (`TauCeti.CylinderSobolev.sliceLpₗᵢ`) turns `x` into a path of loops. This file shows
that this path lies in `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))`, the domain of the trajectory
operators `u ↦ (ι ∘ u)' + A(s) u` of `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` for
`ι` the inclusion of `H¹(S¹, F)` in `H⁰(S¹, F)`, and that slicing is bounded below.

* **The components of the jet.** `TauCeti.CylinderSobolev.derivSL` and
  `TauCeti.CylinderSobolev.derivTL` are the derivatives `ξ_s` and `ξ_t`, next to the value
  `TauCeti.CylinderSobolev.valueL`.
* **The `t`-derivative.** Pairing with `φ(s) e^{-2πint}` for test functions `φ`, the weak
  derivative identity on the strip
  (`TauCeti.CylinderSobolev.integral_complex_smul_add_eq_zero_of_mem_W1p`) and the fundamental
  lemma of the calculus of variations show that the slices of `ξ_t` have `n`-th coefficients
  `2πin` times those of the slices of `ξ`
  (`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ_derivTL`). So almost every slice of `ξ` lies in
  `H¹(S¹, F)`, with derivative the slice of `ξ_t`.
* **The `s`-derivative.** In the same way the path of slices of `ξ_s` is the weak derivative of the
  path of slices of `ξ` (`TauCeti.CylinderSobolev.hasWeakLineDerivOn_sliceLpₗᵢ`).
* **The slicing map.** The path in `H¹(S¹, F)` is the image of the slices of `ξ + ξ_t` under the
  inverse of the isomorphism `ζ ↦ ζ' + ζ` of `H¹(S¹, F)` onto `H⁰(S¹, F)`
  (`TauCeti.CircleSobolev.derivativeAddInclusionEquiv`). With the slices of `ξ_s` as its weak
  derivative it defines the continuous linear map `TauCeti.CylinderSobolev.sliceH1L` from
  `W^{1,2}(ℝ × S¹, F)` to `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))`.
  Its path, included in `H⁰(S¹, F)`, is the path of slices of `ξ`
  (`TauCeti.CylinderSobolev.ae_inclusion_prev_sliceH1L`), its derivative on the circle is the path
  of slices of `ξ_t` (`TauCeti.CylinderSobolev.ae_derivative_prev_sliceH1L`), and its weak
  derivative is the path of slices of `ξ_s`
  (`TauCeti.CylinderSobolev.ae_weakFDeriv_sliceH1L_apply_one`).
* **Bounded below.** `‖x‖ ≤ (2 + 2π) ‖sliceH1L F x‖`
  (`TauCeti.CylinderSobolev.norm_le_mul_norm_sliceH1L`), so slicing is injective with closed range
  (`TauCeti.CylinderSobolev.injective_sliceH1L`, `TauCeti.CylinderSobolev.isClosed_range_sliceH1L`).

For finite-dimensional `F`, slicing is also onto, so it is an isomorphism of Banach spaces; this is
proved in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Slice` through the invertibility of a
stationary cylinder operator.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the operator
  `d/ds + A(s)` on paths of loops.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, on trajectory operators over a common domain `W ⊂ H`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod jet jet_apply)

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### Fourier modes as test sections -/

/-- The product `φ(s) e^{-2πint}` of a function of `s` with the Fourier mode `e^{-2πint}`. -/
private def modeTest (φ : ℝ → ℝ) (n : ℤ) (z : ℝ × ℝ) : ℂ :=
  (φ z.1 : ℂ) * AddCircle.fourier (-n) (z.2 : AddCircle (1 : ℝ))

private theorem modeTest_apply (φ : ℝ → ℝ) (n : ℤ) (z : ℝ × ℝ) :
    modeTest φ n z = (φ z.1 : ℂ) * AddCircle.fourier (-n) (z.2 : AddCircle (1 : ℝ)) :=
  (rfl)

private theorem hasDerivAt_fourier_neg (n : ℤ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ AddCircle.fourier (-n) (t : AddCircle (1 : ℝ)))
      (-(2 * Real.pi * Complex.I * n) * AddCircle.fourier (-n) (t : AddCircle (1 : ℝ))) t := by
  convert AddCircle.hasDerivAt_fourier 1 (-n) t using 1
  push_cast
  ring

private theorem contDiff_fourier (n : ℤ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ AddCircle.fourier n (t : AddCircle (1 : ℝ))) := by
  simp_rw [AddCircle.fourier_coe_apply]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).cexp

private theorem differentiable_modeTest {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (n : ℤ) :
    Differentiable ℝ (modeTest φ n) := by
  unfold modeTest
  exact ((Complex.ofRealCLM.differentiable.comp hφ).comp differentiable_fst).mul
    (((contDiff_fourier (-n)).differentiable (by simp)).comp differentiable_snd)

private theorem modeTest_mem_testSection {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (n : ℤ) : modeTest φ n ∈ testSection ℂ := by
  obtain ⟨R, -, hR⟩ := hφc.exists_pos_le_norm
  refine mem_testSection_iff.2 ⟨?_, fun s t ↦ ?_, R, fun s t hs ↦ ?_⟩
  · unfold modeTest
    exact ((Complex.ofRealCLM.contDiff.comp hφ).comp contDiff_fst).mul
      ((contDiff_fourier (-n)).comp contDiff_snd)
  · simp [modeTest]
  · simp [modeTest, hR s (by rwa [Real.norm_eq_abs])]

private theorem fderiv_modeTest_fst {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (n : ℤ) (z : ℝ × ℝ) :
    fderiv ℝ (modeTest φ n) z (1, 0) =
      ((deriv φ z.1 : ℝ) : ℂ) * AddCircle.fourier (-n) (z.2 : AddCircle (1 : ℝ)) := by
  have h₁ : HasDerivAt (fun s ↦ modeTest φ n (s, z.2)) (fderiv ℝ (modeTest φ n) z (1, 0)) z.1 :=
    (differentiable_modeTest hφ n (z.1, z.2)).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ (s, z.2)) z.1
      (HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2))
  have h₂ : HasDerivAt (fun s ↦ modeTest φ n (s, z.2))
      (((deriv φ z.1 : ℝ) : ℂ) * AddCircle.fourier (-n) (z.2 : AddCircle (1 : ℝ))) z.1 := by
    simpa only [modeTest_apply] using (hφ z.1).hasDerivAt.ofReal_comp.mul_const
      (AddCircle.fourier (-n) (z.2 : AddCircle (1 : ℝ)))
  exact h₁.unique h₂

private theorem fderiv_modeTest_snd {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (n : ℤ) (z : ℝ × ℝ) :
    fderiv ℝ (modeTest φ n) z (0, 1) = -(2 * Real.pi * Complex.I * n) * modeTest φ n z := by
  have h₁ : HasDerivAt (fun t ↦ modeTest φ n (z.1, t)) (fderiv ℝ (modeTest φ n) z (0, 1)) z.2 :=
    (differentiable_modeTest hφ n (z.1, z.2)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ ↦ (z.1, t)) z.2
      (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2))
  have h₂ : HasDerivAt (fun t ↦ modeTest φ n (z.1, t))
      (-(2 * Real.pi * Complex.I * n) * modeTest φ n z) z.2 := by
    simp only [modeTest_apply]
    convert (hasDerivAt_fourier_neg n z.2).const_mul ((φ z.1 : ℝ) : ℂ) using 1
    ring
  exact h₁.unique h₂

/-! ### The slices of the derivatives -/

variable (F) in
/-- The `s`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_s` of an element of `W^{1,2}(ℝ × S¹, F)`. -/
def derivSL : H1 F →L[ℝ] Lp F 2 stripMeasure :=
  (((ContinuousLinearMap.fst ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F))).compLpL 2
    stripMeasure).comp (H1 F).subtypeL

variable (F) in
/-- The `t`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_t` of an element of `W^{1,2}(ℝ × S¹, F)`. -/
def derivTL : H1 F →L[ℝ] Lp F 2 stripMeasure :=
  (((ContinuousLinearMap.snd ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F))).compLpL 2
    stripMeasure).comp (H1 F).subtypeL

/-- The `s`-derivative of an element of `H1` is represented by the second component of its
jet. -/
theorem coeFn_derivSL (x : H1 F) :
    derivSL F x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (F × F × F) 2 stripMeasure) z).2.1 :=
  ((ContinuousLinearMap.fst ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F))).coeFn_compLpL _

/-- The `t`-derivative of an element of `H1` is represented by the third component of its jet. -/
theorem coeFn_derivTL (x : H1 F) :
    derivTL F x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (F × F × F) 2 stripMeasure) z).2.2 :=
  ((ContinuousLinearMap.snd ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F))).coeFn_compLpL _

/-- The `W^{1,2}` norm is at most the sum of the `L²` norms of the three components of the jet. -/
private theorem norm_le_norm_valueL_add_norm_derivSL_add_norm_derivTL (x : H1 F) :
    ‖x‖ ≤ ‖valueL 2 x‖ + ‖derivSL F x‖ + ‖derivTL F x‖ := by
  set L₁ : F →L[ℝ] F × F × F := ContinuousLinearMap.inl ℝ F (F × F)
  set L₂ : F →L[ℝ] F × F × F :=
    (ContinuousLinearMap.inr ℝ F (F × F)).comp (ContinuousLinearMap.inl ℝ F F)
  set L₃ : F →L[ℝ] F × F × F :=
    (ContinuousLinearMap.inr ℝ F (F × F)).comp (ContinuousLinearMap.inr ℝ F F)
  have hx : ‖x‖ ≤
      ‖L₁.compLp (valueL 2 x) + L₂.compLp (derivSL F x) + L₃.compLp (derivTL F x)‖ := by
    rw [← Submodule.norm_coe]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_add (L₁.compLp (valueL 2 x) + L₂.compLp (derivSL F x))
        (L₃.compLp (derivTL F x)), Lp.coeFn_add (L₁.compLp (valueL 2 x)) (L₂.compLp (derivSL F x)),
      L₁.coeFn_compLp (valueL 2 x), L₂.coeFn_compLp (derivSL F x), L₃.coeFn_compLp (derivTL F x),
      coeFn_valueL x, coeFn_derivSL x, coeFn_derivTL x] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, h₅, h₆, h₇, h₈]
    simp [L₁, L₂, L₃]
  have hn (L : F →L[ℝ] F × F × F) (hL : ∀ a, ‖L a‖ ≤ ‖a‖) (f : Lp F 2 stripMeasure) :
      ‖L.compLp f‖ ≤ ‖f‖ :=
    Lp.norm_le_norm_of_ae_le ((L.coeFn_compLp f).mono fun z hz ↦ by rw [hz]; exact hL _)
  refine hx.trans (norm_add₃_le.trans ?_)
  exact (add_le_add_three (hn L₁ (fun a ↦ by simp [L₁, Prod.norm_def]) _)
    (hn L₂ (fun a ↦ by simp [L₂, Prod.norm_def]) _) (hn L₃ (fun a ↦ by simp [L₃, Prod.norm_def]) _))

variable [CompleteSpace F]

/-- Pairing the `n`-th coefficients of the slices of `f` with a function `φ` of `s` is pairing `f`
with `φ(s) e^{-2πint}` over the strip. -/
private theorem integral_smul_coeff_sliceLpₗᵢ (f : Lp F 2 stripMeasure) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (n : ℤ) :
    ∫ s, φ s • (sliceLpₗᵢ f s).coeff n = ∫ z, modeTest φ n z • f z ∂stripMeasure := by
  have hint : Integrable (fun z ↦ modeTest φ n z • f z) stripMeasure :=
    memLp_one_iff_integrable.1
      ((memLp_of_mem_testSection (modeTest_mem_testSection hφ hφc n)).smul (r := 1) (Lp.memLp f))
  set g : ℝ × ℝ → F := fun z ↦ modeTest φ n z • f z
  rw [stripMeasure_eq_prod] at hint
  rw [show ∫ z, g z ∂stripMeasure = ∫ z, g z ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))) by
    rw [stripMeasure_eq_prod], integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_coeff_sliceLpₗᵢ f] with s hs
  rw [hs n, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_smul]
  simp only [g, modeTest_apply, mul_smul, Complex.coe_smul]

/-- The `n`-th coefficients of the slices of `f ∈ L²(ℝ × S¹, F)` form a function in `L²(ℝ, F)`. -/
private theorem memLp_coeff_sliceLpₗᵢ (f : Lp F 2 stripMeasure) (n : ℤ) :
    MemLp (fun s ↦ (sliceLpₗᵢ f s).coeff n) 2 volume := by
  simpa only [CircleSobolev.coeffCLM_apply] using
    (Lp.memLp (sliceLpₗᵢ f)).continuousLinearMap_comp (CircleSobolev.coeffCLM n)

private theorem integrable_smul_coeff_sliceLpₗᵢ (f : Lp F 2 stripMeasure) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (n : ℤ) :
    Integrable (fun s ↦ φ s • (sliceLpₗᵢ f s).coeff n) volume :=
  memLp_one_iff_integrable.1
    ((hφ.memLp_of_hasCompactSupport (p := 2) hφc).smul (r := 1) (memLp_coeff_sliceLpₗᵢ f n))

/-- The `t`-derivative identity, paired with a function of `s`. -/
private theorem integral_smul_coeff_sliceLpₗᵢ_derivTL (x : H1 F) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (n : ℤ) :
    ∫ s, φ s • (sliceLpₗᵢ (derivTL F x) s).coeff n =
      (2 * Real.pi * Complex.I * n) • ∫ s, φ s • (sliceLpₗᵢ (valueL 2 x) s).coeff n := by
  have e₁ : ∫ z, modeTest φ n z • derivTL F x z ∂stripMeasure =
      ∫ z, modeTest φ n z • ((x : Lp (F × F × F) 2 stripMeasure) z).2.2 ∂stripMeasure :=
    integral_congr_ae ((coeFn_derivTL x).mono fun z hz ↦ by simp only [hz])
  have e₂ : ∫ z, modeTest φ n z • valueL 2 x z ∂stripMeasure =
      ∫ z, modeTest φ n z • ((x : Lp (F × F × F) 2 stripMeasure) z).1 ∂stripMeasure :=
    integral_congr_ae ((coeFn_valueL x).mono fun z hz ↦ by simp only [hz])
  rw [integral_smul_coeff_sliceLpₗᵢ _ hφ hφc, integral_smul_coeff_sliceLpₗᵢ _ hφ hφc, e₁, e₂]
  have h := integral_complex_smul_add_eq_zero_of_mem_W1p x.property
    (modeTest_mem_testSection hφ hφc n) (Or.inr rfl)
    (P := (ContinuousLinearMap.snd ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F)))
    (fun _ _ ↦ by simp [jet_apply])
  simp only [fderiv_modeTest_snd (hφ.differentiable (by simp)), mul_smul, integral_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h
  rwa [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h

/-- **The `t`-derivative multiplies the `n`-th coefficient by `2πin`.** For almost every `s`, the
`n`-th Fourier coefficient of the slice of the `t`-derivative `ξ_t` of `x ∈ W^{1,2}(ℝ × S¹, F)` is
`2πin` times that of the slice of its value `ξ`, for every `n`. -/
theorem ae_coeff_sliceLpₗᵢ_derivTL (x : H1 F) :
    ∀ᵐ s, ∀ n : ℤ, (sliceLpₗᵢ (derivTL F x) s).coeff n =
      (2 * Real.pi * Complex.I * n) • (sliceLpₗᵢ (valueL 2 x) s).coeff n := by
  rw [ae_all_iff]
  intro n
  have hloc : LocallyIntegrable (fun s ↦ (sliceLpₗᵢ (derivTL F x) s).coeff n -
      (2 * Real.pi * Complex.I * n) • (sliceLpₗᵢ (valueL 2 x) s).coeff n) volume :=
    ((memLp_coeff_sliceLpₗᵢ _ n).sub ((memLp_coeff_sliceLpₗᵢ _ n).const_smul _)).locallyIntegrable
      (by norm_num)
  refine (ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc ↦ ?_).mono
    fun s hs ↦ sub_eq_zero.1 hs
  simp_rw [smul_sub, smul_comm (φ _) (2 * Real.pi * Complex.I * n : ℂ)]
  rw [integral_sub (integrable_smul_coeff_sliceLpₗᵢ _ hφ.continuous hφc n) ?_, integral_smul,
    integral_smul_coeff_sliceLpₗᵢ_derivTL x (hφ.of_le (by simp)) hφc, sub_self]
  exact (integrable_smul_coeff_sliceLpₗᵢ _ hφ.continuous hφc n).smul _

/-- The `s`-derivative identity, paired with a function of `s`. -/
private theorem integral_smul_coeff_sliceLpₗᵢ_derivSL (x : H1 F) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (2 + 1) φ) (hφc : HasCompactSupport φ) (n : ℤ) :
    ∫ s, φ s • (sliceLpₗᵢ (derivSL F x) s).coeff n =
      -∫ s, deriv φ s • (sliceLpₗᵢ (valueL 2 x) s).coeff n := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have e₁ : ∫ z, modeTest φ n z • derivSL F x z ∂stripMeasure =
      ∫ z, modeTest φ n z • ((x : Lp (F × F × F) 2 stripMeasure) z).2.1 ∂stripMeasure :=
    integral_congr_ae ((coeFn_derivSL x).mono fun z hz ↦ by simp only [hz])
  have e₂ : ∫ z, modeTest (deriv φ) n z • valueL 2 x z ∂stripMeasure =
      ∫ z, modeTest (deriv φ) n z • ((x : Lp (F × F × F) 2 stripMeasure) z).1 ∂stripMeasure :=
    integral_congr_ae ((coeFn_valueL x).mono fun z hz ↦ by simp only [hz])
  rw [integral_smul_coeff_sliceLpₗᵢ _ hφ2 hφc,
    integral_smul_coeff_sliceLpₗᵢ _ hφ.deriv' hφc.deriv, e₁, e₂]
  have h := integral_complex_smul_add_eq_zero_of_mem_W1p x.property
    (modeTest_mem_testSection hφ2 hφc n) (Or.inl rfl)
    (P := (ContinuousLinearMap.fst ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F)))
    (fun _ _ ↦ by simp [jet_apply])
  simp only [fderiv_modeTest_fst (hφ2.differentiable (by simp)), ← modeTest_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
    at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The slices of the `s`-derivative are the weak derivative of the slices.** For
`x ∈ W^{1,2}(ℝ × S¹, F)` with value `ξ` and `s`-derivative `ξ_s`, the path `s ↦ ξ_s(s, ·)` in
`H⁰(S¹, F)` is the weak derivative of the path `s ↦ ξ(s, ·)`. -/
theorem hasWeakLineDerivOn_sliceLpₗᵢ (x : H1 F) :
    HasWeakLineDerivOn volume ⊤ (sliceLpₗᵢ (valueL 2 x)) (sliceLpₗᵢ (derivSL F x)) 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    ((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    ((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ : ContDiff ℝ (2 + 1) (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hl (s : ℝ) : lineDeriv ℝ (φ : ℝ → ℝ) s 1 = deriv φ s :=
    ((hφ.differentiable (by norm_num)) s).lineDeriv_eq_fderiv
  simp_rw [hl]
  have hint {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (f : Lp F 2 stripMeasure) :
      Integrable (fun s ↦ ψ s • sliceLpₗᵢ f s) volume :=
    memLp_one_iff_integrable.1
      ((hψ.memLp_of_hasCompactSupport (p := 2) hψc).smul (r := 1) (Lp.memLp _))
  have hd := hint (hφ.continuous_deriv (by norm_num)) φ.hasCompactSupport.deriv (valueL 2 x)
  have hs := hint φ.contDiff.continuous φ.hasCompactSupport (derivSL F x)
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [← CircleSobolev.coeffCLM_apply, CircleSobolev.coeff_neg, Pi.neg_apply,
    ← CircleSobolev.coeffCLM_apply, ← (CircleSobolev.coeffCLM n).integral_comp_comm hd,
    ← (CircleSobolev.coeffCLM n).integral_comp_comm hs]
  simp only [CircleSobolev.coeffCLM_apply, CircleSobolev.coeff_real_smul, Pi.smul_apply]
  rw [integral_smul_coeff_sliceLpₗᵢ_derivSL x hφ φ.hasCompactSupport n, neg_neg]

/-! ### The slicing map -/

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

private theorem volume_eq_restrict_top : (volume : Measure ℝ) = μ₀ := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_restrict_top : ae μ₀ = ae (volume : Measure ℝ) := by
  rw [← volume_eq_restrict_top]

variable (F) in
/-- The slicing `L²(ℝ × S¹, F) → L²(ℝ, H⁰(S¹, F))`, as a real-linear map into the `L²` space over
`volume.restrict ⊤` used by the weak-derivative graphs. -/
private def sliceL : Lp F 2 stripMeasure →L[ℝ] Lp (CircleSobolev 0 F) 2 μ₀ :=
  (castLpₗᵢ (𝕜 := ℝ) volume_eq_restrict_top).toLinearIsometry.toContinuousLinearMap.comp
    ((sliceLpₗᵢ (F := F)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

private theorem coeFn_sliceL (f : Lp F 2 stripMeasure) (s : ℝ) :
    sliceL F f s = sliceLpₗᵢ f s :=
  coeFn_castLpₗᵢ _ _ s

private theorem norm_sliceL (f : Lp F 2 stripMeasure) : ‖sliceL F f‖ = ‖f‖ := by
  simp only [sliceL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]

variable (F) in
/-- `ζ ↦ ζ' + ζ`, the isomorphism `H¹(S¹, F) ≃ H⁰(S¹, F)` multiplying the `n`-th coefficient by
`1 + 2πin`. -/
private def derivAddInclusion : CircleSobolev 1 F ≃L[ℂ] CircleSobolev 0 F :=
  CircleSobolev.derivativeAddInclusionEquiv 1 (zero_add 1)

variable (F) in
/-- The path in `H¹(S¹, F)` attached to `x = (ξ, ξ_s, ξ_t)`: the image of the slices of `ξ + ξ_t`
under the inverse of `ζ ↦ ζ' + ζ`. -/
private def pathL : H1 F →L[ℝ] Lp (CircleSobolev 1 F) 2 μ₀ :=
  (((derivAddInclusion F).symm : CircleSobolev 0 F →L[ℂ] CircleSobolev 1 F).restrictScalars
    ℝ).compLpL 2 μ₀ ∘L sliceL F ∘L (valueL 2 + derivTL F)

/-- The path attached to `x` takes values in `H¹(S¹, F)` whose inclusion in `H⁰(S¹, F)` and whose
derivative are the slices of `ξ` and of `ξ_t`. -/
private theorem ae_pathL (x : H1 F) : ∀ᵐ s, CircleSobolev.inclusion zero_le_one (pathL F x s) =
      sliceLpₗᵢ (valueL 2 x) s ∧
    CircleSobolev.derivative 1 (zero_add (1 : ℝ)).le (pathL F x s) = sliceLpₗᵢ (derivTL F x) s := by
  have hpath : pathL F x =ᵐ[volume] fun s ↦ (derivAddInclusion F).symm
      (sliceLpₗᵢ (valueL 2 x + derivTL F x) s) := by
    rw [← ae_restrict_top]
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2)
      (((derivAddInclusion F).symm : CircleSobolev 0 F →L[ℂ] CircleSobolev 1 F).restrictScalars ℝ)
      (sliceL F (valueL 2 x + derivTL F x))] with s hs
    simp only [pathL, ContinuousLinearMap.comp_apply, add_apply] at hs ⊢
    rw [hs, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, coeFn_sliceL]
  filter_upwards [hpath, ae_coeff_sliceLpₗᵢ_derivTL x,
    Lp.coeFn_add (sliceLpₗᵢ (valueL 2 x)) (sliceLpₗᵢ (derivTL F x))] with s hs hcoeff hadd
  rw [map_add, hadd, Pi.add_apply] at hs
  have key (n : ℤ) : ((derivAddInclusion F).symm
      (sliceLpₗᵢ (valueL 2 x) s + sliceLpₗᵢ (derivTL F x) s)).coeff n =
        (sliceLpₗᵢ (valueL 2 x) s).coeff n := by
    set c := (sliceLpₗᵢ (valueL 2 x) s).coeff n
    have hne : (1 + 2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := fun h ↦ by
      simpa using congrArg Complex.re h
    have hc : c + (2 * Real.pi * Complex.I * n : ℂ) • c =
        (1 + 2 * Real.pi * Complex.I * n : ℂ) • c := by
      rw [add_smul, one_smul]
    rw [derivAddInclusion, CircleSobolev.coeff_derivativeAddInclusionEquiv_symm,
      CircleSobolev.coeff_add, Pi.add_apply, hcoeff n, Complex.ofReal_one, div_one, hc, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  refine ⟨CircleSobolev.ext (funext fun n ↦ ?_), CircleSobolev.ext (funext fun n ↦ ?_)⟩
  · rw [hs, CircleSobolev.coeff_inclusion, key]
  · rw [hs, CircleSobolev.coeff_derivative, key, hcoeff n, Complex.ofReal_one, div_one]

private theorem hasWeakLineDerivOn_pathL (x : H1 F) :
    HasWeakLineDerivOn volume ⊤
      (((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).compLpL 2 μ₀ (pathL F x))
      (sliceL F (derivSL F x)) 1 := by
  refine ((hasWeakLineDerivOn_sliceLpₗᵢ x).congr_ae ?_).congr_ae_deriv
    (Eventually.of_forall fun s ↦ (coeFn_sliceL _ s).symm)
  rw [ae_restrict_top]
  have h := ContinuousLinearMap.coeFn_compLpL (p := 2)
    ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) (pathL F x)
  rw [ae_restrict_top] at h
  filter_upwards [h, ae_pathL x] with s hs hp
  rw [hs, ContinuousLinearMap.coe_restrictScalars', hp.1]

variable (F) in
/-- **Sections of `W^{1,2}` of the cylinder as paths of loops.** The continuous linear map
`W^{1,2}(ℝ × S¹, F) → L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` sending `x = (ξ, ξ_s, ξ_t)` to the
path `s ↦ ξ(s, ·)` of its slices, read in `H¹(S¹, F)`. The inclusion of the path in `H⁰(S¹, F)` is
the path of slices of `ξ` (`TauCeti.CylinderSobolev.ae_inclusion_prev_sliceH1L`), its derivative
on the circle is the path of slices of `ξ_t`
(`TauCeti.CylinderSobolev.ae_derivative_prev_sliceH1L`), and its weak derivative in `s` is the path
of slices of `ξ_s` (`TauCeti.CylinderSobolev.ae_weakFDeriv_sliceH1L_apply_one`). The target is the
domain of the trajectory operators `u ↦ (ι ∘ u)' + A(s) u` of
`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, for `ι` the inclusion of `H¹(S¹, F)` in
`H⁰(S¹, F)`. -/
def sliceH1L : H1 F →L[ℝ] WeakDerivStep volume ⊤ 2
    (((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).compLpL 2 μ₀) :=
  ContinuousLinearMap.codRestrict
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      ((pathL F).prod
        (((ContinuousLinearMap.toSpanSingletonLIE ℝ
          (CircleSobolev 0 F)).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ₀).comp
          ((sliceL F).comp (derivSL F)))))
    _ fun x ↦ (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).2 (by
      simpa using (hasWeakLineDerivOn_pathL x).hasWeakFDerivOn_toSpanSingletonLIE_compLp)

private theorem prev_sliceH1L (x : H1 F) : WeakDerivStep.prev _ (sliceH1L F x) = pathL F x := by
  simp [WeakDerivStep.prev_coe, sliceH1L]

private theorem weakFDeriv_sliceH1L (x : H1 F) :
    WeakDerivStep.weakFDeriv _ (sliceH1L F x) =
      (ContinuousLinearMap.toSpanSingletonLIE ℝ
        (CircleSobolev 0 F)).toLinearIsometry.toContinuousLinearMap.compLp
          (sliceL F (derivSL F x)) := by
  simp [WeakDerivStep.weakFDeriv_coe, sliceH1L]

/-- The path of `sliceH1L F x`, included in `H⁰(S¹, F)`, is the path of slices of the value `ξ` of
`x`. -/
theorem ae_inclusion_prev_sliceH1L (x : H1 F) :
    ∀ᵐ s, CircleSobolev.inclusion zero_le_one (WeakDerivStep.prev _ (sliceH1L F x) s) =
      sliceLpₗᵢ (valueL 2 x) s := by
  filter_upwards [ae_pathL x] with s hs
  rw [prev_sliceH1L, hs.1]

/-- The derivative on the circle of the path of `sliceH1L F x` is the path of slices of the
`t`-derivative `ξ_t` of `x`. -/
theorem ae_derivative_prev_sliceH1L (x : H1 F) :
    ∀ᵐ s, CircleSobolev.derivative 1 (zero_add (1 : ℝ)).le
      (WeakDerivStep.prev _ (sliceH1L F x) s) = sliceLpₗᵢ (derivTL F x) s := by
  filter_upwards [ae_pathL x] with s hs
  rw [prev_sliceH1L, hs.2]

/-- The weak derivative in `s` of the path of `sliceH1L F x` is the path of slices of the
`s`-derivative `ξ_s` of `x`. -/
theorem ae_weakFDeriv_sliceH1L_apply_one (x : H1 F) :
    ∀ᵐ s, WeakDerivStep.weakFDeriv _ (sliceH1L F x) s 1 = sliceLpₗᵢ (derivSL F x) s := by
  have h := ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingletonLIE ℝ
    (CircleSobolev 0 F)).toLinearIsometry.toContinuousLinearMap (sliceL F (derivSL F x))
  rw [ae_restrict_top] at h
  filter_upwards [h] with s hs
  rw [weakFDeriv_sliceH1L, hs, ← coeFn_sliceL]
  simp

/-! ### `sliceH1L` is bounded below -/

private theorem norm_valueL_le_norm_prev_sliceH1L (x : H1 F) :
    ‖valueL 2 x‖ ≤ ‖WeakDerivStep.prev _ (sliceH1L F x)‖ := by
  rw [← norm_sliceL]
  refine Lp.norm_le_norm_of_ae_le ?_
  rw [ae_restrict_top]
  filter_upwards [ae_inclusion_prev_sliceH1L x] with s hs
  rw [coeFn_sliceL, ← hs]
  exact CircleSobolev.norm_inclusion_le _ _

private theorem norm_derivTL_le_norm_prev_sliceH1L (x : H1 F) :
    ‖derivTL F x‖ ≤ 2 * Real.pi * ‖WeakDerivStep.prev _ (sliceH1L F x)‖ := by
  rw [← norm_sliceL]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  rw [ae_restrict_top]
  filter_upwards [ae_derivative_prev_sliceH1L x] with s hs
  rw [coeFn_sliceL, ← hs]
  simpa using CircleSobolev.norm_derivative_le 1 (zero_add (1 : ℝ)).le _

private theorem norm_derivSL_le_norm_weakFDeriv_sliceH1L (x : H1 F) :
    ‖derivSL F x‖ ≤ ‖WeakDerivStep.weakFDeriv _ (sliceH1L F x)‖ := by
  rw [← norm_sliceL]
  refine Lp.norm_le_norm_of_ae_le ?_
  rw [ae_restrict_top]
  filter_upwards [ae_weakFDeriv_sliceH1L_apply_one x] with s hs
  rw [coeFn_sliceL, ← hs]
  simpa using (WeakDerivStep.weakFDeriv _ (sliceH1L F x) s).le_opNorm 1

/-- **`sliceH1L` is bounded below**: `‖x‖ ≤ (2 + 2π) ‖sliceH1L F x‖`. -/
theorem norm_le_mul_norm_sliceH1L (x : H1 F) :
    ‖x‖ ≤ (2 + 2 * Real.pi) * ‖sliceH1L F x‖ := by
  have h₁ := WeakDerivStep.norm_prev_le _ (sliceH1L F x)
  have h₂ := WeakDerivStep.norm_weakFDeriv_le _ (sliceH1L F x)
  have hπ := Real.pi_pos
  calc ‖x‖ ≤ ‖valueL 2 x‖ + ‖derivSL F x‖ + ‖derivTL F x‖ :=
        norm_le_norm_valueL_add_norm_derivSL_add_norm_derivTL x
    _ ≤ ‖WeakDerivStep.prev _ (sliceH1L F x)‖ + ‖WeakDerivStep.weakFDeriv _ (sliceH1L F x)‖ +
          2 * Real.pi * ‖WeakDerivStep.prev _ (sliceH1L F x)‖ :=
        add_le_add_three (norm_valueL_le_norm_prev_sliceH1L x)
          (norm_derivSL_le_norm_weakFDeriv_sliceH1L x) (norm_derivTL_le_norm_prev_sliceH1L x)
    _ ≤ (2 + 2 * Real.pi) * ‖sliceH1L F x‖ := by nlinarith

/-- `sliceH1L` is antilipschitz with constant `2 + 2π`. -/
theorem antilipschitzWith_sliceH1L :
    AntilipschitzWith ⟨2 + 2 * Real.pi, by positivity⟩ (sliceH1L F) :=
  (sliceH1L F).antilipschitz_of_bound norm_le_mul_norm_sliceH1L

/-- `sliceH1L` is injective. -/
theorem injective_sliceH1L : Function.Injective (sliceH1L F) :=
  (antilipschitzWith_sliceH1L (F := F)).injective

/-- `sliceH1L` has closed range. -/
theorem isClosed_range_sliceH1L : IsClosed (Set.range (sliceH1L F)) :=
  (antilipschitzWith_sliceH1L (F := F)).isClosed_range (sliceH1L F).uniformContinuous

end TauCeti.CylinderSobolev
