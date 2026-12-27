/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Taylor.Basic
public import TauCeti.Analysis.Normed.Operator.CyclicEigenProj
public import TauCeti.Analysis.Complex.PowerSeries.ResidueClass
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Rotation-equivariant power series

Rotation equivariance puts each Taylor coefficient in its prescribed eigenspace. For a root of
unity, each analytic residue quotient then takes values in a single eigenspace.
-/

public section

open scoped BigOperators
open Filter Topology

namespace TauCeti.RotationEquivariant

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The coefficient relation forced by the local equivariance equation. -/
def CoefficientRelation (A : V →L[𝕜] V) (ξ : 𝕜) (v : ℕ → V) : Prop :=
  ∀ n, A (v n) = ξ ^ n • v n

/-- The coefficient relation is the family of pointwise eigenvalue equations. -/
theorem coefficientRelation_iff {A : V →L[𝕜] V} {ξ : 𝕜} {v : ℕ → V} :
    CoefficientRelation A ξ v ↔ ∀ n, A (v n) = ξ ^ n • v n := by
  simp only [CoefficientRelation]
section Complex

variable [NormedSpace ℂ V]

/-- Equivariance near zero forces the Taylor coefficient relation. -/
theorem coefficientRelation_of_eventuallyEq (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V)
    (hH : ∀ n : ℕ, ContDiffAt ℂ n H 0)
    (hEquiv : (fun z ↦ H (ξ * z)) =ᶠ[𝓝 0] A ∘ H) :
    CoefficientRelation A ξ (taylorCoeff H 0) := by
  rw [coefficientRelation_iff]
  intro n
  have hd := hEquiv.iteratedDeriv_eq n
  rw [TauCeti.iteratedDeriv_comp_mul_left, A.iteratedDeriv_comp_left (hH n) le_rfl] at hd
  simp only [mul_zero] at hd
  rw [taylorCoeff_def, map_smul, smul_comm]
  exact congrArg ((n.factorial : ℂ)⁻¹ • ·) hd.symm

/-- Analytic equivariance on a disk forces the Taylor coefficient relation at zero. -/
theorem coefficientRelation_of_equivariantOnBall [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V) (r : ℝ)
    (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r))
    (hEquiv : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 r)) :
    CoefficientRelation A ξ (taylorCoeff H 0) := by
  have hball := Metric.ball_mem_nhds (0 : ℂ) hr
  apply coefficientRelation_of_eventuallyEq A ξ H
  · intro n
    exact (hH.analyticAt hball).contDiffAt
  · exact hEquiv.eventuallyEq_of_mem hball

end Complex

/-- If `ξ ^ m = 1`, each term of a sequence satisfying the coefficient relation is fixed by
`A ^ m`. -/
theorem coefficient_mem_kerPowSubOne {A : V →L[𝕜] V} {ξ : 𝕜} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v) (n : ℕ) :
    v n ∈ Module.End.kerPowSubOne A.toLinearMap m :=
  Module.End.mem_kerPowSubOne_of_apply_eq_smul (T := A.toLinearMap) hξ
    (by simpa only [ContinuousLinearMap.coe_coe] using hv n)
/-- The projector for residue `n % m` fixes the `n`th term of a sequence satisfying the
coefficient relation. -/
theorem cyclicEigenProj_apply_coefficient {A : V →L[𝕜] V} {ξ : 𝕜} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hm : (m : 𝕜) ≠ 0)
    (hv : CoefficientRelation A ξ v) (n : ℕ) :
    A.cyclicEigenProj ξ m (n % m) (v n) = v n := by
  have hm₀ : m ≠ 0 := by
    intro h
    exact hm (by simp [h])
  have hξ0 : ξ ≠ 0 := by
    intro h
    simp [h, hm₀] at hξ
  apply ContinuousLinearMap.cyclicEigenProj_apply_of_apply_eq_smul hm hξ0
  rw [← _root_.pow_eq_pow_mod n hξ]
  exact hv n
/-- If the coefficient also lies in the `ξ ^ a` eigenspace and `n % m ≠ a`, it is zero. -/
theorem coefficient_eq_zero_of_apply_eq_smul_of_mod_ne {A : V →L[𝕜] V} {ξ : 𝕜} {m a n : ℕ}
    {v : ℕ → V} (hξ : IsPrimitiveRoot ξ m) (ha : a < m)
    (hv : CoefficientRelation A ξ v) (hva : A (v n) = ξ ^ a • v n)
    (hna : n % m ≠ a) : v n = 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hpne : ξ ^ n ≠ ξ ^ a := by
    intro hp
    have hp' : ξ ^ (n % m) = ξ ^ a := (_root_.pow_eq_pow_mod n hξ.pow_eq_one).symm.trans hp
    exact hna (hξ.pow_inj (Nat.mod_lt n hm) ha hp')
  have hs : (ξ ^ n - ξ ^ a) • v n = 0 := by
    rw [sub_smul, ← hv n, ← hva, sub_self]
  exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hpne)
/-- Every value of a convergent equivariant germ lies in the subspace fixed by the `m`th power of
`A`, even when the ambient operator does not have finite order. -/
theorem tsum_mem_kerPowSubOne {A : V →L[𝕜] V} {ξ z : 𝕜}
    {m : ℕ} {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (hs : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, z ^ n • v n ∈ Module.End.kerPowSubOne A.toLinearMap m := by
  rw [Module.End.mem_kerPowSubOne_iff, ← ContinuousLinearMap.toLinearMap_pow,
    ContinuousLinearMap.coe_coe, (A ^ m).map_tsum hs]
  refine tsum_congr fun n ↦ ?_
  have hn := Module.End.mem_kerPowSubOne_iff.mp (coefficient_mem_kerPowSubOne hξ hv n)
  rw [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] at hn
  rw [map_smul, hn]
/-- At a point of summability, rotation of the Taylor sum applies the operator `A`. -/
theorem tsum_equivariant_of_coefficientRelation (A : V →L[𝕜] V) (ξ z : 𝕜)
    (v : ℕ → V) (hv : CoefficientRelation A ξ v)
    (hz : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, (ξ * z) ^ n • v n = A (∑' n : ℕ, z ^ n • v n) := by
  rw [A.map_tsum hz]
  apply tsum_congr
  intro n
  rw [map_smul, hv n, mul_pow]
  simp only [mul_smul]
  rw [smul_comm]
/-- Each residue-class subsequence has a constant eigenvalue. -/
theorem apply_residueCoefficients_eq_smul {A : V →L[𝕜] V} {ξ : 𝕜} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (a q : ℕ) :
    A (residueCoefficients v m a q) = ξ ^ a • residueCoefficients v m a q := by
  rw [residueCoefficients_apply, hv, pow_add, pow_mul, hξ, one_pow, mul_one]
/-- Coefficient normal forms are natural under an intertwining change of coordinates. -/
theorem coefficientRelation_map {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {A : V →L[𝕜] V} {B : W →L[𝕜] W} {L : V →L[𝕜] W} {ξ : 𝕜} {v : ℕ → V}
    (hL : ∀ x, L (A x) = B (L x)) (hv : CoefficientRelation A ξ v) :
    CoefficientRelation B ξ (fun n ↦ L (v n)) := by
  intro n
  rw [← hL, hv n, map_smul]
/-- At any point of summability, a residue quotient belongs to the prescribed eigenspace. -/
theorem apply_residueQuotientSum_eq_smul {A : V →L[𝕜] V} {ξ w : 𝕜} {m : ℕ}
    (a : ℕ) {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (hs : Summable fun q : ℕ ↦ w ^ q • residueCoefficients v m a q) :
    A (residueQuotientSum v m a w) = ξ ^ a • residueQuotientSum v m a w := by
  rw [residueQuotientSum_eq_tsum, A.map_tsum hs, ← tsum_const_smul'']
  exact tsum_congr fun q ↦ by
    rw [map_smul, apply_residueCoefficients_eq_smul hξ hv, smul_comm]

/-- A residue quotient obtained from the original normal majorant takes values in its prescribed
eigenspace on a genuine neighborhood of the origin. -/
theorem eventually_apply_residueQuotientSum_eq_smul_of_summable_norm [CompleteSpace V]
    {A : V →L[𝕜] V} {ξ : 𝕜} (v : ℕ → V) (r : ℝ) (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) (hξpow : ξ ^ m = 1) (a : ℕ)
    (hv : CoefficientRelation A ξ v)
    (hs : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    ∀ᶠ w in 𝓝 (0 : 𝕜),
      A (residueQuotientSum v m a w) = ξ ^ a • residueQuotientSum v m a w := by
  have hp := hasFPowerSeriesAt_residueQuotientSum_of_summable_norm (𝕜 := 𝕜) v r hr hm a hs
  filter_upwards [hp.eventually_hasSum] with w hw
  exact apply_residueQuotientSum_eq_smul a hξpow hv
    (by simpa only [zero_add, residueQuotientPowerSeries_apply_diag] using hw.summable)

section Complex

variable [NormedSpace ℂ V]

/-- An equivariant holomorphic function has a local residue normal form whose analytic quotient
germs take values in the corresponding eigenspaces near zero. -/
theorem exists_residueNormalForm_of_equivariantOnBall [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (m : ℕ) [NeZero m] (hξ : ξ ^ m = 1)
    (H : ℂ → V) (R : ℝ) (hR : 0 < R)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (he : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 R)) :
    ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < ENNReal.ofReal R ∧
      (∀ a : ZMod m, AnalyticAt ℂ (residueQuotientSum (𝕜 := ℂ) (taylorCoeff H 0) m a.val) 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℂ),
          A (residueQuotientSum (taylorCoeff H 0) m a.val w) =
            ξ ^ a.val • residueQuotientSum (taylorCoeff H 0) m a.val w) ∧
      ∀ {z : ℂ}, ‖z‖ < r →
        H z = ∑ a : ZMod m,
          z ^ a.val • residueQuotientSum (taylorCoeff H 0) m a.val (z ^ m) := by
  have hc := coefficientRelation_of_equivariantOnBall A ξ H R hR hH he
  have hp := hasFPowerSeriesOnBall_taylorCoeff (H := H)
    (by simpa only [Metric.eball_ofReal] using hH) (ENNReal.ofReal_pos.mpr hR)
  obtain ⟨r, hr, hrR, hs, ha, hsum⟩ :=
    exists_residueNormalForm_of_hasFPowerSeriesOnBall H (taylorCoeff H 0) m (ENNReal.ofReal R) hp
  exact ⟨r, hr, hrR, fun a ↦ ⟨ha a,
    eventually_apply_residueQuotientSum_eq_smul_of_summable_norm (taylorCoeff H 0) r
      (by exact_mod_cast hr) (NeZero.pos m) hξ a.val hc hs⟩, hsum⟩

end Complex

end TauCeti.RotationEquivariant
