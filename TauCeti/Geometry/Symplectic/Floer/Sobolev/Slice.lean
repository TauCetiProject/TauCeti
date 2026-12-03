/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Cylinder
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary

/-!
# `W^{1,2}` of the cylinder is the domain of the trajectory operators

Let `F` be a finite-dimensional complex inner product space. Slicing a section of the cylinder into
the path of its slices, read as loops through their Fourier coefficients, is a continuous linear map
`TauCeti.CylinderSobolev.sliceH1L` from the Sobolev space `W^{1,2}(ℝ × S¹, F)` of the cylinder to
the space `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` of paths of loops, and it is bounded below
(`TauCeti.CylinderSobolev.norm_le_mul_norm_sliceH1L`). This file proves that it is onto
(`TauCeti.CylinderSobolev.surjective_sliceH1L`), so that slicing is an isomorphism of Banach spaces
(`TauCeti.CylinderSobolev.sliceH1Equiv`).

The two spaces carry the two realizations of the cylinder operators `∂s + i ∂t - i S_t`: the
Sobolev realization `TauCeti.Floer.stationarySobolevOperator` on `W^{1,2}(ℝ × S¹, F)`, with values
in `L²(ℝ × S¹, F)`, and the trajectory operator `TauCeti.CircleSobolev.cylinderOperator`, the
operator `u ↦ (ι ∘ u)' + i (u' - S u)` on paths of loops, with values in `L²(ℝ, H⁰(S¹, F))`.
Surjectivity is read off from one such pair. For the constant loop `S = -π i`, whose return map
`exp (-π i) = -1` has no nonzero fixed vector, the Sobolev realization `∂s + i ∂t - π` is an
isomorphism (`TauCeti.Floer.bijective_stationarySobolevOperator_ofComplexModule`), the trajectory
operator is injective (`TauCeti.CircleSobolev.injective_cylinderOperator`), and slicing
intertwines them: the trajectory operator of the path of slices of `x` is the path of slices of
`(∂s + i ∂t - π) x`. Given a path `u`, let `x` be the section with `(∂s + i ∂t - π) x` equal to the
section whose slices are the trajectory operator of `u`; then `u` and the path of slices of `x`
have the same image under the injective trajectory operator, so they agree.

## Main results

* `TauCeti.CylinderSobolev.surjective_sliceH1L`: every path in
  `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` is the path of slices of a section of
  `W^{1,2}(ℝ × S¹, F)`.
* `TauCeti.CylinderSobolev.sliceH1Equiv`: slicing as an isomorphism of Banach spaces
  `W^{1,2}(ℝ × S¹, F) ≃ L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the operator
  `d/ds + A(s)` on paths of loops.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open TauCeti.StripSobolev (stripMeasure)

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- The constant loop `-π i`, whose stationary cylinder operator `∂s + i ∂t - π` is invertible. -/
private def shiftLoop : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  0 - Real.pi • ContinuousMap.const _ (Complex.I • ContinuousLinearMap.id ℝ F)

private theorem shiftLoop_apply (t : AddCircle (1 : ℝ)) :
    shiftLoop (F := F) t = (-Real.pi) • (Complex.I • ContinuousLinearMap.id ℝ F) := by
  simp [shiftLoop]

/-- Complex scalars acting on `F`, as real-linear endomorphisms. -/
private def complexSMulHom : ℂ →+* (F →L[ℝ] F) where
  toFun z := z • ContinuousLinearMap.id ℝ F
  map_one' := one_smul _ _
  map_mul' z w := by ext v; simp [mul_smul]
  map_zero' := zero_smul _ _
  map_add' z w := add_smul _ _ _

variable [FiniteDimensional ℂ F]

local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

/-- The return map of `ζ' = -π i ζ` is `-1`. -/
private theorem dysonSeriesLeft_shiftLoop :
    dysonSeriesLeft (fun t : ℝ ↦ shiftLoop (F := F) t) 1 = -1 := by
  have hφ : Continuous (complexSMulHom (F := F)) := continuous_id.smul continuous_const
  have h : (1 : ℝ) • ((-Real.pi) • (Complex.I • ContinuousLinearMap.id ℝ F)) =
      complexSMulHom (-(Real.pi * Complex.I)) := by
    ext v; simp [complexSMulHom, mul_smul, ← Complex.coe_smul]
  let _ : Algebra ℚ (F →L[ℝ] F) := Algebra.compHom _ (algebraMap ℚ ℝ)
  simp_rw [shiftLoop_apply]
  rw [dysonSeriesLeft_const, h, ← NormedSpace.map_exp _ hφ, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  ext v; simp [complexSMulHom]

/-- The stationary cylinder operator `∂s + i ∂t - π` on `W^{1,2}(ℝ × S¹, F)`. -/
private abbrev shiftOperator : H1 F →L[ℝ] Lp F 2 stripMeasure :=
  Floer.stationarySobolevOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    fun t : ℝ ↦ shiftLoop (F := F) t

/-- `∂s + i ∂t - π` acts on `x = (ξ, ξ_s, ξ_t)` by `ξ_s + i ξ_t - π ξ`. -/
private theorem shiftOperator_apply (x : H1 F) :
    shiftOperator x = derivSL F x + Complex.I • derivTL F x - (Real.pi : ℂ) • valueL 2 x := by
  have hJc : Continuous fun _ : ℝ ↦
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
    continuous_const
  have hSc : Continuous fun t : ℝ ↦ shiftLoop (F := F) t := by
    simp_rw [shiftLoop_apply]
    exact continuous_const
  refine Lp.ext ?_
  filter_upwards [Floer.coeFn_stationarySobolevOperator hJc hSc x,
    Lp.coeFn_sub (derivSL F x + Complex.I • derivTL F x) ((Real.pi : ℂ) • valueL 2 x),
    Lp.coeFn_add (derivSL F x) (Complex.I • derivTL F x), Lp.coeFn_smul Complex.I (derivTL F x),
    Lp.coeFn_smul (Real.pi : ℂ) (valueL 2 x), coeFn_derivSL x, coeFn_derivTL x, coeFn_valueL x]
    with z hD h₁ h₂ h₃ h₄ hs ht hv
  rw [hD, h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, hs, ht, hv,
    Floer.stationaryJetCoeff_apply, shiftLoop_apply, AlmostComplexStructure.ofComplexModule_apply]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul,
    ← Complex.coe_smul, Complex.ofReal_neg]
  rw [show Complex.I * (-(Real.pi : ℂ) * Complex.I) = Real.pi by
    rw [mul_comm, mul_assoc, Complex.I_mul_I]; ring]
  abel

/-- **The intertwining.** The trajectory operator `u ↦ (ι ∘ u)' + i u' - π ι u` of the loop `-π i`
on `sliceH1L F x` is the path of slices of `(∂s + i ∂t - π) x`. -/
private theorem ae_cylinderOperator_shiftLoop_sliceH1L (x : H1 F) :
    ∀ᵐ s ∂μ₀, CircleSobolev.cylinderOperator 1 shiftLoop (sliceH1L F x) s =
      sliceLpₗᵢ (shiftOperator x) s := by
  set ι := (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ
  set J := sliceH1L F x
  have hL : CircleSobolev.cylinderOperator 1 shiftLoop J =
      ((ContinuousLinearMap.apply ℝ (CircleSobolev 0 F) (1 : ℝ)).compLpL 2 μ₀
        (WeakDerivStep.weakFDeriv (ι.compLpL 2 μ₀) J) +
      (Complex.I • CircleSobolev.loopOperator 1 0).compLpL 2 μ₀
        (WeakDerivStep.prev (ι.compLpL 2 μ₀) J)) -
      Real.pi • ι.compLpL 2 μ₀ (WeakDerivStep.prev (ι.compLpL 2 μ₀) J) := by
    rw [shiftLoop, CircleSobolev.cylinderOperator_sub_smul_const_I, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, CircleSobolev.cylinderOperator_apply,
      WeakDerivStep.prevL_apply]
  have hc₁ := (ContinuousLinearMap.apply ℝ (CircleSobolev 0 F) (1 : ℝ)).coeFn_compLpL (p := 2)
    (WeakDerivStep.weakFDeriv (ι.compLpL 2 μ₀) J)
  have hc₂ := (Complex.I • CircleSobolev.loopOperator (E := F) 1 0).coeFn_compLpL (p := 2)
    (WeakDerivStep.prev (ι.compLpL 2 μ₀) J)
  have hc₃ := ι.coeFn_compLpL (p := 2) (WeakDerivStep.prev (ι.compLpL 2 μ₀) J)
  have hsub := Lp.coeFn_sub (((ContinuousLinearMap.apply ℝ (CircleSobolev 0 F) (1 : ℝ)).compLpL 2 μ₀
        (WeakDerivStep.weakFDeriv (ι.compLpL 2 μ₀) J) +
      (Complex.I • CircleSobolev.loopOperator 1 0).compLpL 2 μ₀
        (WeakDerivStep.prev (ι.compLpL 2 μ₀) J)))
    (Real.pi • ι.compLpL 2 μ₀ (WeakDerivStep.prev (ι.compLpL 2 μ₀) J))
  have hadd := Lp.coeFn_add ((ContinuousLinearMap.apply ℝ (CircleSobolev 0 F) (1 : ℝ)).compLpL 2 μ₀
        (WeakDerivStep.weakFDeriv (ι.compLpL 2 μ₀) J))
      ((Complex.I • CircleSobolev.loopOperator 1 0).compLpL 2 μ₀
        (WeakDerivStep.prev (ι.compLpL 2 μ₀) J))
  have hsmul := Lp.coeFn_smul Real.pi (ι.compLpL 2 μ₀ (WeakDerivStep.prev (ι.compLpL 2 μ₀) J))
  rw [shiftOperator_apply, map_sub, map_add, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_smul]
  filter_upwards [hsub, hadd, hsmul, hc₁, hc₂, hc₃,
    ae_restrict_of_ae (ae_weakFDeriv_sliceH1L_apply_one x),
    ae_restrict_of_ae (ae_derivative_prev_sliceH1L x),
    ae_restrict_of_ae (ae_inclusion_prev_sliceH1L x),
    ae_restrict_of_ae (Lp.coeFn_sub (sliceLpₗᵢ (derivSL F x) + Complex.I • sliceLpₗᵢ (derivTL F x))
      ((Real.pi : ℂ) • sliceLpₗᵢ (valueL 2 x))),
    ae_restrict_of_ae (Lp.coeFn_add (sliceLpₗᵢ (derivSL F x))
      (Complex.I • sliceLpₗᵢ (derivTL F x))),
    ae_restrict_of_ae (Lp.coeFn_smul Complex.I (sliceLpₗᵢ (derivTL F x))),
    ae_restrict_of_ae (Lp.coeFn_smul (Real.pi : ℂ) (sliceLpₗᵢ (valueL 2 x)))]
    with s h₁ h₂ h₃ h₄ h₅ h₆ hw hd hi k₁ k₂ k₃ k₄
  rw [hL, h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅, h₆, k₁, Pi.sub_apply, k₂,
    Pi.add_apply, k₃, k₄, Pi.smul_apply, Pi.smul_apply, ContinuousLinearMap.apply_apply, hw,
    smul_apply, CircleSobolev.loopOperator_zero, ContinuousLinearMap.coe_restrictScalars', hd,
    ContinuousLinearMap.coe_restrictScalars', hi, Complex.coe_smul]

/-- **Slicing is onto.** Every path `u ∈ L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` is the path of
slices of a section of `W^{1,2}(ℝ × S¹, F)`. -/
theorem surjective_sliceH1L : Function.Surjective (sliceH1L F) := by
  intro J
  have hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ shiftLoop (F := F) t := by
    simp_rw [shiftLoop_apply]
    exact contDiff_const
  have hS (t : AddCircle (1 : ℝ)) (v w : F) :
      (inner ℂ (shiftLoop t v) w).im + (inner ℂ v (shiftLoop t w)).im = 0 :=
    CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero 1 (S := 0) (by simp) Real.pi t v w
  have hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ shiftLoop (F := F) t) 1 :
      F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
    have h : ((1 - dysonSeriesLeft (fun t : ℝ ↦ shiftLoop (F := F) t) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) = (2 : ℝ) • LinearMap.id := by
      rw [dysonSeriesLeft_shiftLoop]
      ext v
      simp [two_smul]
    rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ two_ne_zero
  have hμ : (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨x, hx⟩ := (Floer.bijective_stationarySobolevOperator_ofComplexModule hS₁ hS hdet).2
    (sliceLpₗᵢ.symm (castLpₗᵢ (𝕜 := ℂ) hμ (CircleSobolev.cylinderOperator 1 shiftLoop J)))
  refine ⟨x, CircleSobolev.injective_cylinderOperator 1 hS (Lp.ext ?_)⟩
  filter_upwards [ae_cylinderOperator_shiftLoop_sliceH1L x] with s hs
  rw [hs, hx, LinearIsometryEquiv.apply_symm_apply, coeFn_castLpₗᵢ]

variable (F) in
/-- **`W^{1,2}` of the cylinder is the trajectory domain.** Slicing is an isomorphism of Banach
spaces `W^{1,2}(ℝ × S¹, F) ≃ L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))`, sending a section to the
path of its slices (`TauCeti.CylinderSobolev.sliceH1L`). -/
def sliceH1Equiv : H1 F ≃L[ℝ] WeakDerivStep volume ⊤ 2
    (((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).compLpL 2 μ₀) :=
  ContinuousLinearEquiv.ofBijective (sliceH1L F) (LinearMap.ker_eq_bot.2 injective_sliceH1L)
    (LinearMap.range_eq_top.2 surjective_sliceH1L)

/-- The isomorphism `TauCeti.CylinderSobolev.sliceH1Equiv` is the slicing map
`TauCeti.CylinderSobolev.sliceH1L`. -/
@[simp]
theorem coe_sliceH1Equiv : (sliceH1Equiv F : H1 F →L[ℝ] _) = sliceH1L F :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

/-- The isomorphism `TauCeti.CylinderSobolev.sliceH1Equiv` sends a section to the path of its
slices. -/
theorem sliceH1Equiv_apply (x : H1 F) : sliceH1Equiv F x = sliceH1L F x :=
  (rfl)

end TauCeti.CylinderSobolev
