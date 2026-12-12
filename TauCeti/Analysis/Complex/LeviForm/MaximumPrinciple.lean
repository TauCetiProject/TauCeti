/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.RealTrace
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import Mathlib.Topology.Instances.Matrix

/-!
# The strong maximum principle for a Levi-form operator

A continuous field of linear functionals on Hermitian matrices, positive on nonzero rank-one
directions, acts on the Levi form as a locally uniformly elliptic real second-order operator.
A subsolution that attains an interior maximum on a preconnected domain is constant.
-/

public section

open Filter Function Matrix Metric Set
open scoped ComplexOrder Matrix.Norms.Frobenius Topology

open ContinuousLinearMap

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι ℂ)
local notation "RealCoordinates" => EuclideanSpace ℝ (ι ⊕ ι)

/-- A Levi-form subsolution for continuous strictly elliptic Hermitian functionals is constant
on a preconnected open set if it attains its maximum. The domain is written in split real
coordinates. -/
theorem eqOn_const_of_apply_leviFormMatrix_nonneg_of_isMaxOn
    {f : (ι → ℂ) → ℝ} {U : Set RealCoordinates} {p : RealCoordinates}
    {L : RealCoordinates → Hermitian →L[ℝ] ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hc : IsPreconnected U) (hL : ContinuousOn L U)
    (hpos : ∀ x ∈ U, ∀ v : ι → ℂ, v ≠ 0 →
      0 < L x ⟨vecMulVec v (star v),
        (posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩)
    (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 f ((complexToRealEuclidean ι).symm x))
    (hsub : ∀ x (hx : x ∈ U), 0 ≤ L x (leviFormMatrix f ((complexToRealEuclidean ι).symm x)
      (fun i ↦ Pi.single i 1) (hcd x hx)))
    (hmax : IsMaxOn (f ∘ (complexToRealEuclidean ι).symm) U p) :
    EqOn (f ∘ (complexToRealEuclidean ι).symm) (const _ (f ((complexToRealEuclidean ι).symm p)))
      U := by
  let a : RealCoordinates → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := leviPrincipalMatrix ∘ L
  have ha : ContinuousOn a U := continuous_leviPrincipalMatrix.comp_continuousOn hL
  have hdef (x : RealCoordinates) (hx : x ∈ U) : (a x).PosDef :=
    posDef_leviPrincipalMatrix _ (hpos x hx)
  apply PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    (a := a) (b := fun _ ↦ 0) hU hp hc ?_ ?_ ?_ (fun _ _ ↦ by simp [isBoundedUnder_const]) ?_ hmax
  · exact fun x hx ↦ (hcd x hx).comp x
      (complexToRealEuclidean ι).symm.toContinuousLinearMap.contDiff.contDiffAt
  · intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    have hK : closedBall x (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
    obtain ⟨lam, Lam, hel⟩ := PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef
      (isCompact_closedBall x (r / 2)) (ha.mono hK) (fun y hy ↦ hdef y (hK hy))
    have hn : ∀ᶠ y in 𝓝 x, y ∈ closedBall x (r / 2) := closedBall_mem_nhds x (half_pos hr)
    exact ⟨lam, hel.pos, hn.mono fun _ hy ↦ hel.lower_bound hy⟩
  · intro x hx
    have htU : ContinuousOn (fun y ↦ (a y).trace) U :=
      continuous_id.matrix_trace.comp_continuousOn ha
    have ht := (htU x hx).continuousAt (hU.mem_nhds hx)
    exact ⟨(a x).trace + 1, eventually_map.mpr
      ((ht.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ hy ↦ hy.le)⟩
  · intro x hx
    have h := hsub x hx
    rw [apply_leviFormMatrix_splitCoordinates] at h
    simp only [map_zero, add_zero]
    dsimp only [a, Function.comp_apply]
    linarith

end TauCeti
