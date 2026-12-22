/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.LoopMultiplication
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Cylinder operators as trajectory operators on paths of loops

Let `F` be a finite-dimensional complex inner product space and `S : ℝ → C(S¹, F →L[ℝ] F)` a
path of loops of real-linear maps. The linear Cauchy–Riemann operator

`D ξ = ∂s ξ + i (∂t ξ - S(s, t) ξ)`

on the cylinder has two realizations. On sections, it is the first-order operator
`TauCeti.jetOperator` of its coefficient field on jets, from the Sobolev space
`W^{1,2}(ℝ × S¹, F)` (`TauCeti.CylinderSobolev.H1`) to `L²(ℝ × S¹, F)`; this is how the linearized
Floer operator along a cylinder reads in a unitary trivialization. On paths of loops, it is the
trajectory operator `u ↦ (ι ∘ u)' + A(s) u` of the asymptotic operators
`A(s) = i (d/dt - S(s))` (`TauCeti.CircleSobolev.loopOperator`), from
`L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, with `ι` the inclusion of `H¹(S¹, F)` in
`H⁰(S¹, F)`); this is the form in which its index is a spectral flow.

This file proves that slicing a section into the path of its slices intertwines the two
realizations (`TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`). The
slices of the `s`- and `t`-derivatives are the derivatives of the path of slices
(`TauCeti.CylinderSobolev.ae_weakFDeriv_sliceH1L_apply_one`,
`TauCeti.CylinderSobolev.ae_derivative_prev_sliceH1L`), and the slices of `S(s, t) ξ` are the
loops `S(s)` applied to the slices of `ξ` (`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`).
The intertwining only needs the coefficient field of `D` to be essentially bounded, which holds
for a continuous bounded path `S` (`TauCeti.CylinderSobolev.memLp_of_ae_apply_eq`).

## Main results

* `TauCeti.CylinderSobolev.memLp_of_ae_apply_eq`: the coefficient field of `D` is essentially
  bounded for a continuous bounded path `S`.
* `TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`: the trajectory operator
  of the path of slices of `x` is the path of slices of `D x`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the
  operator `d/ds + A(s)` on paths of loops.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {M : ℝ × ℝ → F × F × F →L[ℝ] F}

/-- The coefficient field of `∂s + i (∂t - S(s, t))` on jets is essentially bounded on the
cylinder for a continuous bounded path `S`. -/
theorem memLp_of_ae_apply_eq (hS : Continuous S) (hSb : ∃ K, ∀ s t, ‖S s t‖ ≤ K)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1)) :
    MemLp M ∞ stripMeasure := by
  obtain ⟨K, hK⟩ := hSb
  have hSc : Continuous fun z : ℝ × ℝ ↦ S z.1 z.2 := AddCircle.continuous_uncurry_apply_coe hS
  have hC : Continuous fun z : ℝ × ℝ ↦
      -((Complex.I • ContinuousLinearMap.id ℝ F).comp (S z.1 z.2)) :=
    (continuous_const.clm_comp hSc).neg
  have hbound := memLp_top_firstOrderJetCoeff
    (A := fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ F) (memLp_top_const _)
    (memLp_top_of_bound (μ := stripMeasure) hC.aestronglyMeasurable
      (‖Complex.I • ContinuousLinearMap.id ℝ F‖ * K) (ae_of_all _ fun z ↦ by
        rw [norm_neg]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hK _ _) (norm_nonneg _))))
  refine hbound.ae_eq (hM.mono fun z hz ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  rw [firstOrderJetCoeff_apply, hz]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    sub_eq_add_neg, smul_add, smul_neg, add_assoc]

/-- The zeroth-order term `c` of `a + i (b - c)`, recovered from its first-order part `a + i b`. -/
private theorem neg_I_smul_add_I_smul_sub (a b c : F) :
    (-Complex.I) • (a + Complex.I • b - (a + Complex.I • (b - c))) = c := by
  simp [smul_sub, smul_smul]

/-- `d = a - i ((-i) (a - d))`: the operator is its first-order part `a` minus `i` times its
zeroth-order term. -/
private theorem sub_I_smul_neg_I_smul_sub (a d : F) :
    a - Complex.I • ((-Complex.I) • (a - d)) = d := by
  simp [smul_smul]

variable [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpaceSliceTrajectoryOperator : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- **Slicing intertwines the cylinder operator with the trajectory operator.** Let `S` be a path of
loops of real-linear maps of `F`, let `M` be the coefficient field on jets of
`D = ∂s + i (∂t - S(s, t))`, essentially bounded on the cylinder (as it is for a continuous bounded
path `S`, `TauCeti.CylinderSobolev.memLp_of_ae_apply_eq`), and let `AL` be the `L∞` class of the
asymptotic operators `A(s) = i (d/dt - S(s))`. For `x ∈ W^{1,2}(ℝ × S¹, F)`, the trajectory
operator `u ↦ (ι ∘ u)' + A(s) u` of the path of slices of `x` is the path of slices of `D x`. -/
theorem familyDomainTrajectoryOperator_sliceH1L_ae_eq (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ Complex.I • CircleSobolev.loopOperator 1 (S s)) (x : H1 F) :
    WeakDerivStep.familyDomainTrajectoryOperator
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL (sliceH1L F x)
      =ᵐ[μ₀] sliceLpₗᵢ (jetOperator 2 stripMeasure M x) := by
  -- The zeroth-order part `S(s, t) ξ` of `D x`, as a section in `L²`.
  obtain ⟨g, hgdef⟩ : ∃ g : Lp F 2 stripMeasure, g = (-Complex.I) •
      (derivSL 2 x + Complex.I • derivTL 2 x - jetOperator 2 stripMeasure M x) := ⟨_, rfl⟩
  have hg : g =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (valueL 2 x z) := by
    rw [hgdef]
    filter_upwards [Lp.coeFn_smul (-Complex.I)
        (derivSL 2 x + Complex.I • derivTL 2 x - jetOperator 2 stripMeasure M x),
      Lp.coeFn_sub (derivSL 2 x + Complex.I • derivTL 2 x) (jetOperator 2 stripMeasure M x),
      Lp.coeFn_add (derivSL 2 x) (Complex.I • derivTL 2 x), Lp.coeFn_smul Complex.I (derivTL 2 x),
      coeFn_jetOperator hMb (x : Lp (F × F × F) 2 stripMeasure),
      hM, coeFn_valueL x, coeFn_derivSL x, coeFn_derivTL x] with z h₁ h₂ h₃ h₄ hD hMz hv hs ht
    simp only [h₁, h₂, h₃, h₄, hD, hMz, hv, hs, ht, Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
    exact neg_I_smul_add_I_smul_sub _ _ _
  have hDg : jetOperator 2 stripMeasure M x =
      derivSL 2 x + Complex.I • derivTL 2 x - Complex.I • g := by
    rw [hgdef, sub_I_smul_neg_I_smul_sub]
  rw [hDg, map_sub, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul]
  filter_upwards [WeakDerivStep.familyDomainTrajectoryOperator_apply_ae _ AL (sliceH1L F x), hAL,
    ae_restrict_of_ae (ae_weakFDeriv_sliceH1L_apply_one x),
    ae_restrict_of_ae (ae_derivative_prev_sliceH1L x),
    ae_restrict_of_ae (ae_inclusion_prev_sliceH1L x),
    ae_restrict_of_ae (ae_sliceLpₗᵢ_eq_mulLoopL2 hg),
    ae_restrict_of_ae (Lp.coeFn_sub (sliceLpₗᵢ (derivSL 2 x) + Complex.I • sliceLpₗᵢ (derivTL 2 x))
      (Complex.I • sliceLpₗᵢ g)),
    ae_restrict_of_ae (Lp.coeFn_add (sliceLpₗᵢ (derivSL 2 x))
      (Complex.I • sliceLpₗᵢ (derivTL 2 x))),
    ae_restrict_of_ae (Lp.coeFn_smul Complex.I (sliceLpₗᵢ (derivTL 2 x))),
    ae_restrict_of_ae (Lp.coeFn_smul Complex.I (sliceLpₗᵢ g))]
    with s hT hA hw hd hi hm k₁ k₂ k₃ k₄
  simp only [hT, hA, hw, hd, hm, k₁, k₂, k₃, k₄, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_apply, CircleSobolev.loopOperator_apply, smul_sub]
  rw [← CircleSobolev.mulLoopL2_inclusion, hi, add_sub_assoc]

end TauCeti.CylinderSobolev
