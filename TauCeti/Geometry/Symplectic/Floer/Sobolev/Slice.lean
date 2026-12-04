/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Cylinder
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Operator
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Basic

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
`(∂s + i ∂t - π) x`. Given a path `u`, let `x` be the section with `(∂s + i ∂t - π) x` equal to the
section whose slices are the trajectory operator of `u`; then `u` and the path of slices of `x`
have the same image under the injective trajectory operator, so they agree.

Through slicing, the first-order operator `∂s + i ∂t - i S(s, t)` on `W^{1,2}(ℝ × S¹, F)`, for a
path `S` of loops whose coefficient field is essentially bounded, is the trajectory operator
`u ↦ (ι ∘ u)' + i (u' - S s u)` of `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`
(`TauCeti.CylinderSobolev.ae_familyDomainTrajectoryOperator_sliceH1L`). Slicing is an isomorphism
on both sides, so the two operators are Fredholm together
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_iff`) and then have the same
index (`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff`). This is how index formulas
for trajectory operators, such as the spectral flow formulas, apply to the linearized Floer operator
of a cylinder in a unitary frame.

## Main results

* `TauCeti.CylinderSobolev.surjective_sliceH1L`: every path in
  `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` is the path of slices of a section of
  `W^{1,2}(ℝ × S¹, F)`.
* `TauCeti.CylinderSobolev.sliceH1Equiv`: slicing as an isomorphism of Banach spaces
  `W^{1,2}(ℝ × S¹, F) ≃ L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))`.
* `TauCeti.CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_iff`,
  `TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff`: the operator
  `∂s + i ∂t - i S(s, t)` on `W^{1,2}(ℝ × S¹, F)` and the trajectory operator of the path
  `s ↦ i (d/dt - S s)` are Fredholm together, with the same index.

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
open scoped ENNReal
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

/-- `∂s + i ∂t - π` acts on `x = (ξ, ξ_s, ξ_t)` by `ξ_s + i ξ_t - π ξ`. -/
private theorem shiftOperator_apply (x : H1 F) :
    shiftOperator x = derivSL 2 x + Complex.I • derivTL 2 x - (Real.pi : ℂ) • valueL 2 x := by
  have hJc : Continuous fun _ : ℝ ↦
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
    continuous_const
  have hSc : Continuous fun t : ℝ ↦ shiftLoop (F := F) t := by
    simp_rw [shiftLoop_apply]
    exact continuous_const
  refine Lp.ext ?_
  filter_upwards [Floer.coeFn_stationarySobolevOperator hJc hSc x,
    Lp.coeFn_sub (derivSL 2 x + Complex.I • derivTL 2 x) ((Real.pi : ℂ) • valueL 2 x),
    Lp.coeFn_add (derivSL 2 x) (Complex.I • derivTL 2 x), Lp.coeFn_smul Complex.I (derivTL 2 x),
    Lp.coeFn_smul (Real.pi : ℂ) (valueL 2 x), coeFn_derivSL x, coeFn_derivTL x, coeFn_valueL x]
    with z hD h₁ h₂ h₃ h₄ hs ht hv
  simp only [hD, h₁, h₂, h₃, h₄, hs, ht, hv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Floer.stationaryJetCoeff_apply, shiftLoop_apply, AlmostComplexStructure.ofComplexModule_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul, ← Complex.coe_smul,
    Complex.ofReal_neg]
  rw [show Complex.I * (-(Real.pi : ℂ) * Complex.I) = Real.pi by
    linear_combination -(Real.pi : ℂ) * Complex.I_sq]
  abel

/-- The trajectory operator of the loop `-π i` acts on a path `J` pointwise by
`J' + i ∂t J - π ι J`, for `J'` the weak `s`-derivative, `∂t` the derivative on the circle and `ι`
the inclusion of `H¹(S¹, F)` in `H⁰(S¹, F)`. -/
private theorem ae_cylinderOperator_shiftLoop (J : WeakDerivStep volume ⊤ 2
    (((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).compLpL 2 μ₀)) :
    ∀ᵐ s ∂μ₀, CircleSobolev.cylinderOperator 1 shiftLoop J s =
      WeakDerivStep.weakFDeriv _ J s 1 +
        Complex.I • CircleSobolev.derivative 1 (zero_add (1 : ℝ)).le (WeakDerivStep.prev _ J s) -
        (Real.pi : ℂ) • CircleSobolev.inclusion zero_le_one (WeakDerivStep.prev _ J s) := by
  set D := (ContinuousLinearMap.apply ℝ (CircleSobolev 0 F) (1 : ℝ)).compLpL 2 μ₀
    (WeakDerivStep.weakFDeriv _ J)
  set T := (Complex.I • CircleSobolev.loopOperator (E := F) 1 0).compLpL 2 μ₀
    (WeakDerivStep.prev _ J)
  set P := ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).compLpL 2 μ₀
    (WeakDerivStep.prev _ J)
  have hL : CircleSobolev.cylinderOperator 1 shiftLoop J = D + T - Real.pi • P := by
    rw [shiftLoop, CircleSobolev.cylinderOperator_sub_smul_const_I, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, CircleSobolev.cylinderOperator_apply,
      WeakDerivStep.prevL_apply]
  rw [hL]
  filter_upwards [Lp.coeFn_sub (D + T) (Real.pi • P), Lp.coeFn_add D T,
    Lp.coeFn_smul Real.pi P,
    (ContinuousLinearMap.apply ℝ (CircleSobolev 0 F) (1 : ℝ)).coeFn_compLpL (p := 2)
      (WeakDerivStep.weakFDeriv _ J),
    (Complex.I • CircleSobolev.loopOperator (E := F) 1 0).coeFn_compLpL (p := 2)
      (WeakDerivStep.prev _ J),
    ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).coeFn_compLpL (p := 2)
      (WeakDerivStep.prev _ J)] with s h₁ h₂ h₃ hD hT hP
  simp only [h₁, h₂, h₃, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  simp only [D, T, P, hD, hT, hP]
  simp only [ContinuousLinearMap.apply_apply, smul_apply, CircleSobolev.loopOperator_zero,
    ContinuousLinearMap.coe_restrictScalars', Complex.coe_smul]

/-- **The intertwining.** The trajectory operator `u ↦ (ι ∘ u)' + i u' - π ι u` of the loop `-π i`
on `sliceH1L F x` is the path of slices of `(∂s + i ∂t - π) x`. -/
private theorem ae_cylinderOperator_shiftLoop_sliceH1L (x : H1 F) :
    ∀ᵐ s ∂μ₀, CircleSobolev.cylinderOperator 1 shiftLoop (sliceH1L F x) s =
      sliceLpₗᵢ (shiftOperator x) s := by
  rw [shiftOperator_apply, map_sub, map_add, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_smul]
  filter_upwards [ae_cylinderOperator_shiftLoop (sliceH1L F x),
    ae_restrict_of_ae (ae_weakFDeriv_sliceH1L_apply_one x),
    ae_restrict_of_ae (ae_derivative_prev_sliceH1L x),
    ae_restrict_of_ae (ae_inclusion_prev_sliceH1L x),
    ae_restrict_of_ae (Lp.coeFn_sub (sliceLpₗᵢ (derivSL 2 x) + Complex.I • sliceLpₗᵢ (derivTL 2 x))
      ((Real.pi : ℂ) • sliceLpₗᵢ (valueL 2 x))),
    ae_restrict_of_ae (Lp.coeFn_add (sliceLpₗᵢ (derivSL 2 x))
      (Complex.I • sliceLpₗᵢ (derivTL 2 x))),
    ae_restrict_of_ae (Lp.coeFn_smul Complex.I (sliceLpₗᵢ (derivTL 2 x))),
    ae_restrict_of_ae (Lp.coeFn_smul (Real.pi : ℂ) (sliceLpₗᵢ (valueL 2 x)))]
    with s hL hw hd hi k₁ k₂ k₃ k₄
  simp only [hL, hw, hd, hi, k₁, k₂, k₃, k₄, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]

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

/-! ### First-order operators of the cylinder and their trajectory operators -/

section TrajectoryOperator

open Complex

/-- Slicing `L²(ℝ × S¹, F) ≃ L²(ℝ, H⁰(S¹, F))`, as a real-linear isomorphism into the `L²` space
over `volume.restrict ⊤` of the trajectory operators. -/
private def sliceLpEquiv : Lp F 2 stripMeasure ≃L[ℝ] Lp (CircleSobolev 0 F) 2 μ₀ :=
  let e := sliceLpₗᵢ.trans (castLpₗᵢ (𝕜 := ℂ) (p := 2) (E := CircleSobolev 0 F)
    (Measure.restrict_coe_opens_top volume).symm)
  ContinuousLinearEquiv.ofContinuousLinearMap
    (e.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
    (e.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
    (ContinuousLinearMap.ext e.apply_symm_apply) (ContinuousLinearMap.ext e.symm_apply_apply)

private theorem coeFn_sliceLpEquiv (f : Lp F 2 stripMeasure) (s : ℝ) :
    sliceLpEquiv f s = sliceLpₗᵢ f s :=
  coeFn_castLpₗᵢ (𝕜 := ℂ) (Measure.restrict_coe_opens_top volume).symm (sliceLpₗᵢ f) s

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
  {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}

/-- Slicing on both sides intertwines the first-order operator `∂s + i ∂t - i S(s, t)` with the
trajectory operator of `s ↦ i (d/dt - S s)`. -/
private theorem sliceLpEquiv_comp_jetOperator
    (hM : MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
      (-(I • S z.1 z.2))) ∞ stripMeasure)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    (sliceLpEquiv (F := F) : Lp F 2 stripMeasure →L[ℝ] _).comp ((jetOperator 2 stripMeasure
        fun z : ℝ × ℝ ↦ firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
          (-(I • S z.1 z.2))).comp (H1 F).subtypeL) =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).comp
          (sliceH1Equiv F : H1 F →L[ℝ] _) := by
  ext x : 1
  refine Lp.ext ?_
  have h := ae_familyDomainTrajectoryOperator_sliceH1L hM AL hAL x
  rw [← Measure.ae_restrict_coe_opens_top volume] at h
  filter_upwards [h] with s hs
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coeFn_sliceLpEquiv, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe, sliceH1Equiv_apply, hs]

/-- **The operator `∂s + i ∂t - i S(s, t)` is Fredholm exactly when its trajectory operator is.**
Let `S : ℝ → C(S¹, F →L[ℝ] F)` be a path of loops of real-linear maps whose coefficient field
`(v, v_s, v_t) ↦ v_s + i v_t - i S s t v` on jets is essentially bounded on the cylinder, and let
`AL` be the class in `L^∞` of the path `s ↦ i (d/dt - S s)` of operators `H¹(S¹, F) → H⁰(S¹, F)`.
Then the first-order operator `∂s + i ∂t - i S(s, t)` from `W^{1,2}(ℝ × S¹, F)` to
`L²(ℝ × S¹, F)` is Fredholm exactly when the trajectory operator `u ↦ (ι ∘ u)' + AL(s) u` is. -/
theorem isFredholm_jetOperator_firstOrderJetCoeff_iff
    (hM : MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
      (-(I • S z.1 z.2))) ∞ stripMeasure)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    ((jetOperator 2 stripMeasure fun z : ℝ × ℝ ↦ firstOrderJetCoeff
        (I • ContinuousLinearMap.id ℝ F) (-(I • S z.1 z.2))).comp (H1 F).subtypeL).IsFredholm ↔
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (sliceH1Equiv F) sliceLpEquiv
    (sliceLpEquiv_comp_jetOperator hM hAL)

/-- **The operator `∂s + i ∂t - i S(s, t)` has the index of its trajectory operator.** Let
`S : ℝ → C(S¹, F →L[ℝ] F)` be a path of loops of real-linear maps whose coefficient field
`(v, v_s, v_t) ↦ v_s + i v_t - i S s t v` on jets is essentially bounded on the cylinder, and let
`AL` be the class in `L^∞` of the path `s ↦ i (d/dt - S s)` of operators `H¹(S¹, F) → H⁰(S¹, F)`.
Then the first-order operator `∂s + i ∂t - i S(s, t)` from `W^{1,2}(ℝ × S¹, F)` to
`L²(ℝ × S¹, F)` has the index of the trajectory operator `u ↦ (ι ∘ u)' + AL(s) u`. -/
theorem index_jetOperator_firstOrderJetCoeff
    (hM : MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
      (-(I • S z.1 z.2))) ∞ stripMeasure)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    ((jetOperator 2 stripMeasure fun z : ℝ × ℝ ↦ firstOrderJetCoeff
        (I • ContinuousLinearMap.id ℝ F) (-(I • S z.1 z.2))).comp (H1 F).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index := by
  rw [← ContinuousLinearMap.index_equiv_comp _ sliceLpEquiv, sliceLpEquiv_comp_jetOperator hM hAL,
    ContinuousLinearMap.index_comp_equiv]

end TrajectoryOperator

end TauCeti.CylinderSobolev
