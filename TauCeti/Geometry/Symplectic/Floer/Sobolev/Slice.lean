/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Cylinder
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.TrajectoryOperator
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
isomorphism (`TauCeti.Floer.bijective_stationarySobolevOperator_neg_pi_smul_ofComplexModule`), the
trajectory operator is injective (`TauCeti.CircleSobolev.injective_cylinderOperator`), and slicing
intertwines them: the trajectory operator of the path of slices of `x` is the path of slices of
`(∂s + i ∂t - π) x` (the constant-loop case of
`TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`). Given a path `u`, let
`x` be the section with `(∂s + i ∂t - π) x` equal to the section whose slices are the trajectory
operator of `u`; then `u` and the path of slices of `x` have the same image under the injective
trajectory operator, so they agree.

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

variable [FiniteDimensional ℂ F]

local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

/-- The stationary cylinder operator `∂s + i ∂t - π` on `W^{1,2}(ℝ × S¹, F)`. -/
private abbrev shiftOperator : H1 F →L[ℝ] Lp F 2 stripMeasure :=
  Floer.stationarySobolevOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    fun t : ℝ ↦ shiftLoop (F := F) t

/-- **The intertwining.** The trajectory operator `u ↦ (ι ∘ u)' + i u' - π ι u` of the loop `-π i`
on `sliceH1L F x` is the path of slices of `(∂s + i ∂t - π) x`: the case of the constant path of
loops `-π i` in `TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`. -/
private theorem ae_cylinderOperator_shiftLoop_sliceH1L (x : H1 F) :
    ∀ᵐ s ∂μ₀, CircleSobolev.cylinderOperator 1 shiftLoop (sliceH1L F x) s =
      sliceLpₗᵢ (shiftOperator x) s := by
  have hM : ∀ᵐ z ∂stripMeasure, ∀ v : F × F × F,
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ shiftLoop t) z v =
        v.2.1 + Complex.I • (v.2.2 - (fun _ : ℝ ↦ shiftLoop (F := F)) z.1 z.2 v.1) :=
    ae_of_all _ fun z v ↦ by
      rw [Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  have h := familyDomainTrajectoryOperator_sliceH1L_ae_eq (S := fun _ ↦ shiftLoop)
    (memLp_of_ae_apply_eq continuous_const
      ⟨‖shiftLoop (F := F)‖, fun _ ↦ shiftLoop.norm_coe_le_norm⟩ hM)
    hM (memLp_top_const _).coeFn_toLp x
  rw [WeakDerivStep.familyDomainTrajectoryOperator_toLp_const,
    ← CircleSobolev.cylinderOperator_def] at h
  rwa [shiftOperator, Floer.stationarySobolevOperator_def, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

/-- **Slicing is onto.** Every path `u ∈ L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` is the path of
slices of a section of `W^{1,2}(ℝ × S¹, F)`. -/
theorem surjective_sliceH1L : Function.Surjective (sliceH1L F) := by
  intro J
  have hS (t : AddCircle (1 : ℝ)) (v w : F) :
      (inner ℂ (shiftLoop t v) w).im + (inner ℂ v (shiftLoop t w)).im = 0 :=
    CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero 1 (S := 0) (by simp) Real.pi t v w
  have hloop : (fun t : ℝ ↦ shiftLoop (F := F) t) = fun _ ↦
      -Real.pi • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap := by
    ext t v
    simp [shiftLoop_apply, AlmostComplexStructure.ofComplexModule_apply]
  have hbij : Function.Bijective (shiftOperator (F := F)) := by
    rw [shiftOperator, hloop]
    exact Floer.bijective_stationarySobolevOperator_neg_pi_smul_ofComplexModule
  obtain ⟨x, hx⟩ := hbij.2
    (sliceLpₗᵢ.symm (castLpₗᵢ (𝕜 := ℂ) (Measure.restrict_coe_opens_top volume)
      (CircleSobolev.cylinderOperator 1 shiftLoop J)))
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
  DFunLike.congr_fun coe_sliceH1Equiv x

end TauCeti.CylinderSobolev
