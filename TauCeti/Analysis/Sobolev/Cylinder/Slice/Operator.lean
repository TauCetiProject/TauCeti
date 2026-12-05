/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Sobolev.Circle.VectorLp.LoopMultiplication

/-!
# First-order operators of the cylinder as trajectory operators

Let `F` be a finite-dimensional complex inner product space and let `S : ℝ → C(S¹, F →L[ℝ] F)` be
a path of loops of real-linear maps of `F`, so that `S s t` depends on a point `(s, t)` of the
cylinder `ℝ × S¹`. Slicing a section `ξ` of the cylinder into the path `s ↦ ξ(s, ·)` of its slices
(`TauCeti.CylinderSobolev.sliceLpₗᵢ`, `TauCeti.CylinderSobolev.sliceH1L`) turns the first-order
operator

`ξ ↦ ∂s ξ + i ∂t ξ - i S(s, t) ξ`

on `W^{1,2}(ℝ × S¹, F)`, with values in `L²(ℝ × S¹, F)`, into the trajectory operator

`u ↦ (ι ∘ u)' + A(s) u`, `A(s) = i (d/dt - S s) : H¹(S¹, F) → H⁰(S¹, F)`

of `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, for `ι` the inclusion of `H¹(S¹, F)` in
`H⁰(S¹, F)`. This is how the linearized Floer operator `∂s + J₀ ∂t + C(s, t)` of a cylinder in a
unitary frame is read as the operator `d/ds + A(s)` of a path of asymptotic operators.

* **Slicing a loop multiplication.** If `g(s, t) = S s t (f(s, t))` for almost every point of the
  cylinder, then for almost every `s` the slice of `g` at `s` is multiplication by the loop `S s`
  (`TauCeti.CircleSobolev.mulLoopL2`) applied to the slice of `f`
  (`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`). The Fourier coefficients of both are
  `∫₀¹ e^{-2πint} S s t (f(s, t)) dt`: on the left by the coefficient formula of the slices, on the
  right because `mulLoopL2` acts pointwise on `L²` representatives
  (`TauCeti.CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq`).
* **The intertwining.** For `x ∈ W^{1,2}(ℝ × S¹, F)`, the trajectory operator of the path of
  slices of `x` is, for almost every `s`, the slice at `s` of the first-order operator applied to
  `x` (`TauCeti.CylinderSobolev.ae_familyDomainTrajectoryOperator_sliceH1L`). The `s`-derivative,
  the `t`-derivative and the value of `x` slice to the weak derivative, the derivative on the circle
  and the inclusion of the path of slices, and the zeroth-order term slices to the multiplication
  by `S s`.

## Main results

* `TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`: slicing turns multiplication by `S(s, t)`
  into multiplication by the loops `S s`.
* `TauCeti.CylinderSobolev.ae_familyDomainTrajectoryOperator_sliceH1L`: slicing turns the
  operator `∂s + i ∂t - i S(s, t)` into the trajectory operator of `i (d/dt - S s)`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the operator
  `d/ds + A(s)` on paths of loops.
-/

public section

open Complex MeasureTheory Set Filter TopologicalSpace
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod)
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as the slicing needs. -/
local instance instCompleteSpaceSliceOperator : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- **Slicing a loop multiplication.** Let `S : ℝ → C(S¹, F →L[ℝ] F)` be a path of loops of
real-linear maps, and let `f, g ∈ L²(ℝ × S¹, F)` with `g(s, t) = S s t (f(s, t))` for almost every
`(s, t)`. Then for almost every `s` the slice of `g` at `s` is the multiplication by the loop
`S s` of the slice of `f` at `s`. -/
theorem ae_sliceLpₗᵢ_eq_mulLoopL2 {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    {f g : Lp F 2 stripMeasure} (hg : g =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (f z)) :
    ∀ᵐ s, sliceLpₗᵢ g s = CircleSobolev.mulLoopL2 1 (S s) (sliceLpₗᵢ f s) := by
  have hg' : ∀ᵐ z ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))),
      g z = S z.1 z.2 (f z) := by
    rw [← stripMeasure_eq_prod]
    exact hg
  have hf := ae_ae_sliceLpₗᵢ_symm_apply (sliceLpₗᵢ f)
  simp only [LinearIsometryEquiv.symm_apply_apply] at hf
  filter_upwards [hf, Measure.ae_ae_of_ae_prod hg', ae_coeff_sliceLpₗᵢ g] with s hfs hgs hcoeff
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  -- Both coefficients are `∫₀¹ e^{-2πint} S s t (f(s, t)) dt`.
  rw [hcoeff n, ← CircleSobolev.fourierCoeff_toVectorLpₗᵢ 1,
    AddCircle.fourierCoeff_congr_ae (CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq 1 (S s) _),
    AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hfs,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hgs] with t hft hgt
  rw [hgt, hft]

/-- **First-order operators of the cylinder as trajectory operators.** Let
`S : ℝ → C(S¹, F →L[ℝ] F)` be a path of loops of real-linear maps whose coefficient field
`(v, v_s, v_t) ↦ v_s + i v_t - i S s t v` on jets is essentially bounded on the cylinder, and let
`AL` be the class in `L^∞(ℝ, H¹(S¹, F) →L[ℝ] H⁰(S¹, F))` of the path `s ↦ i (d/dt - S s)`. For
`x ∈ W^{1,2}(ℝ × S¹, F)`, the trajectory operator `u ↦ (ι ∘ u)' + AL(s) u` of the path of slices
of `x` is, for almost every `s`, the slice at `s` of `∂s ξ + i ∂t ξ - i S(s, t) ξ` applied to `x`.
-/
theorem ae_familyDomainTrajectoryOperator_sliceH1L {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hM : MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
      (-(I • S z.1 z.2))) ∞ stripMeasure)
    (AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) (x : H1 F) :
    ∀ᵐ s, WeakDerivStep.familyDomainTrajectoryOperator
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL (sliceH1L F x) s =
      sliceLpₗᵢ (jetOperator 2 stripMeasure (fun z : ℝ × ℝ ↦
        firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F) (-(I • S z.1 z.2)))
          (x : Lp (F × F × F) 2 stripMeasure)) s := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = jetOperator 2 stripMeasure (fun z : ℝ × ℝ ↦
      firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F) (-(I • S z.1 z.2)))
        (x : Lp (F × F × F) 2 stripMeasure) := ⟨_, rfl⟩
  rw [← hPdef]
  -- The zeroth-order term `g = S(s, t) ξ`, recovered from `P = ξ_s + i ξ_t - i g`.
  obtain ⟨g, hgdef⟩ : ∃ g : Lp F 2 stripMeasure, g = I • (P - derivSL 2 x - I • derivTL 2 x) :=
    ⟨_, rfl⟩
  have hPg : P = derivSL 2 x + I • derivTL 2 x - I • g := by
    rw [hgdef, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
    abel
  have hg : g =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (valueL 2 x z) := by
    have hP := coeFn_jetOperator hM (x : Lp (F × F × F) 2 stripMeasure)
    rw [← hPdef] at hP
    rw [hgdef]
    filter_upwards [hP, coeFn_valueL x, coeFn_derivSL x, coeFn_derivTL x,
      Lp.coeFn_smul I (P - derivSL 2 x - I • derivTL 2 x),
      Lp.coeFn_sub (P - derivSL 2 x) (I • derivTL 2 x), Lp.coeFn_sub P (derivSL 2 x),
      Lp.coeFn_smul I (derivTL 2 x)] with z hPz hv hs ht k₁ k₂ k₃ k₄
    simp only [k₁, k₂, k₃, k₄, Pi.smul_apply, Pi.sub_apply, hPz, hv, hs, ht,
      firstOrderJetCoeff_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    abel
  have hslice : sliceLpₗᵢ P =
      sliceLpₗᵢ (derivSL 2 x) + I • sliceLpₗᵢ (derivTL 2 x) - I • sliceLpₗᵢ g := by
    rw [hPg, map_sub, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul]
  have hAL' : ∀ᵐ s, AL s = I • CircleSobolev.loopOperator 1 (S s) := by
    rwa [← Measure.ae_restrict_coe_opens_top volume]
  have hT := WeakDerivStep.familyDomainTrajectoryOperator_apply_ae
    ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL (sliceH1L F x)
  rw [Measure.ae_restrict_coe_opens_top volume] at hT
  rw [hslice]
  filter_upwards [hT, hAL', ae_sliceLpₗᵢ_eq_mulLoopL2 hg, ae_weakFDeriv_sliceH1L_apply_one x,
    ae_derivative_prev_sliceH1L x, ae_inclusion_prev_sliceH1L x,
    Lp.coeFn_sub (sliceLpₗᵢ (derivSL 2 x) + I • sliceLpₗᵢ (derivTL 2 x)) (I • sliceLpₗᵢ g),
    Lp.coeFn_add (sliceLpₗᵢ (derivSL 2 x)) (I • sliceLpₗᵢ (derivTL 2 x)),
    Lp.coeFn_smul I (sliceLpₗᵢ (derivTL 2 x)), Lp.coeFn_smul I (sliceLpₗᵢ g)]
    with s hTs hALs hgs hws hds his k₁ k₂ k₃ k₄
  simp only [hTs, hALs, k₁, k₂, k₃, k₄, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hgs, hws,
    ← hds, ← his, CircleSobolev.mulLoopL2_inclusion 1 (s := 1) (by norm_num)]
  simp [CircleSobolev.loopOperator_apply, sub_eq_add_neg, add_assoc]

end TauCeti.CylinderSobolev
