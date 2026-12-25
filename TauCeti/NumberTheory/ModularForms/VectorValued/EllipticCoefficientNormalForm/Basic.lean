/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.Taylor.Basic
public import TauCeti.Analysis.Normed.Operator.CyclicEigenProj
public import TauCeti.Analysis.Complex.PowerSeries.ResidueClass
import TauCeti.Analysis.Calculus.Deriv.Second
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
public import TauCeti.Analysis.Complex.UpperHalfPlane.Elliptic.WeightGauge
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
/-!
# Local coefficient normal forms at elliptic points
Equivariance under rotation forces each Taylor coefficient into its prescribed eigenspace.
Combined with the power-series decomposition in `PowerSeries/ResidueClass.lean`, it gives
analytic residue quotients with values in those eigenspaces. The continuous cyclic projectors
are defined in `CyclicEigenProj.lean` and the weight gauge in
`UpperHalfPlane/Elliptic/WeightGauge.lean`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §2.1 (p. 4) and §2.3, Lemma 2.1, equations (13)–(14) (pp. 6–7).
-/
public section
open scoped BigOperators MatrixGroups UpperHalfPlane
namespace TauCeti.EllipticCoefficientNormalForm
open Filter Topology _root_.UpperHalfPlane
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- The coefficient relation forced by the local equivariance equation. -/
def CoefficientRelation (A : V →L[ℂ] V) (ξ : ℂ) (v : ℕ → V) : Prop :=
  ∀ n, A (v n) = ξ ^ n • v n

/-- The coefficient relation is the family of pointwise eigenvalue equations. -/
theorem coefficientRelation_iff {A : V →L[ℂ] V} {ξ : ℂ} {v : ℕ → V} :
    CoefficientRelation A ξ v ↔ ∀ n, A (v n) = ξ ^ n • v n := by
  simp only [CoefficientRelation]
/-- Equivariance near zero forces the Taylor coefficient relation. -/
theorem coefficientRelation_of_eventuallyEq (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V)
    (hH : ∀ n : ℕ, ContDiffAt ℂ n H 0)
    (hEquiv : (fun z ↦ H (ξ * z)) =ᶠ[𝓝 0] A ∘ H) :
    CoefficientRelation A ξ (taylorCoeffZero H) := by
  rw [coefficientRelation_iff]
  intro n
  have hd := hEquiv.iteratedDeriv_eq n
  rw [TauCeti.iteratedDeriv_comp_mul_left, A.iteratedDeriv_comp_left (hH n) le_rfl] at hd
  simp only [mul_zero] at hd
  rw [taylorCoeffZero_def, map_smul, smul_comm]
  exact congrArg ((n.factorial : ℂ)⁻¹ • ·) hd.symm

/-- Analytic equivariance on a disk forces the Taylor coefficient relation at zero. -/
theorem coefficientRelation_of_equivariantOnBall [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V) (r : ℝ)
    (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r))
    (hEquiv : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 r)) :
    CoefficientRelation A ξ (taylorCoeffZero H) := by
  have hball := Metric.ball_mem_nhds (0 : ℂ) hr
  apply coefficientRelation_of_eventuallyEq A ξ H
  · intro n
    exact (hH.analyticAt hball).contDiffAt
  · exact Filter.mem_of_superset hball hEquiv

/-- The local hypotheses simultaneously give the forced coefficient relation and a normally
convergent Taylor expansion on a genuine disk.  No extension of the germ to the whole complex
plane is used. -/
theorem coefficientRelation_and_hasFPowerSeriesOnBall [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V) (r : ℝ)
    (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r))
    (hEquiv : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 r)) :
    CoefficientRelation A ξ (taylorCoeffZero H) ∧
      HasFPowerSeriesOnBall H (mkPiRingSeries ℂ (taylorCoeffZero H)) 0 (ENNReal.ofReal r) ∧
      ∀ {z : ℂ}, z ∈ Metric.eball 0 (ENNReal.ofReal r) →
        Summable fun n : ℕ ↦ ‖z ^ n • taylorCoeffZero H n‖ := by
  exact ⟨coefficientRelation_of_equivariantOnBall A ξ H r hr hH hEquiv,
    hasFPowerSeriesOnBall_taylorCoeffZero H r hr hH⟩
/-- A locally analytic automorphic function has an equivariant gauge on a positive disk.
Its Taylor coefficients satisfy the weight-corrected coefficient relation and sum normally on
a positive disk. -/
theorem exists_coefficientRelation_and_hasFPowerSeriesOnBall_of_analyticAt_automorphic
    [CompleteSpace V] {k : ℤ}
    (γ : SL(2, ℝ)) (τ₀ : ℍ) (ρ : V →L[ℂ] V) (F : ℍ → V)
    (hfix : γ • τ₀ = τ₀)
    (hAnalytic : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ))
    (hF : ∀ᶠ z in 𝓝 τ₀, F (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k • ρ (F z)) :
    ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ (ellipticWeightGauge τ₀ k F) (Metric.ball 0 r) ∧
      Set.EqOn
        (fun t ↦ ellipticWeightGauge τ₀ k F
          ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t))
        (fun t ↦ (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
          ρ (ellipticWeightGauge τ₀ k F t)) (Metric.ball 0 r) ∧
      CoefficientRelation ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2)
        (taylorCoeffZero (ellipticWeightGauge τ₀ k F)) ∧
      HasFPowerSeriesOnBall (ellipticWeightGauge τ₀ k F)
        (mkPiRingSeries ℂ (taylorCoeffZero (ellipticWeightGauge τ₀ k F))) 0 (ENNReal.ofReal r) ∧
      ∀ {z : ℂ}, z ∈ Metric.eball 0 (ENNReal.ofReal r) →
        Summable fun n : ℕ ↦ ‖z ^ n • taylorCoeffZero (ellipticWeightGauge τ₀ k F) n‖ := by
  let H := ellipticWeightGauge τ₀ k F
  have hHa : AnalyticAt ℂ H 0 :=
    analyticAt_ellipticWeightGauge τ₀ (by simp)
      (by simpa only [discCoordinateInv_zero] using hAnalytic)
  have hHeq : ∀ᶠ t in 𝓝 0,
      H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t) :=
    ellipticWeightGauge_eventually_equivariant γ τ₀ ρ.toLinearMap F hfix hF
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℂ),
      AnalyticAt ℂ H t ∧
        H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
          (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t) :=
    hHa.eventually_analyticAt.and hHeq
  rcases Metric.eventually_nhds_iff.mp hlocal with ⟨r, hr, hball⟩
  have hHd : DifferentiableOn ℂ H (Metric.ball 0 r) := by
    intro t ht
    exact (hball (by simpa [Metric.mem_ball] using ht)).1.differentiableAt.differentiableWithinAt
  have hEqOn : Set.EqOn
      (fun t ↦ H (((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹) ^ 2 * t))
      (fun t ↦ (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t))
      (Metric.ball 0 r) := by
    intro t ht
    exact (hball (by simpa [Metric.mem_ball] using ht)).2
  refine ⟨r, hr, hHd, hEqOn, ?_⟩
  exact coefficientRelation_and_hasFPowerSeriesOnBall
    ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
    ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2) H r hr hHd hEqOn
/-- Every coefficient forced by an order-`m` multiplier belongs to the subspace fixed by the `m`th
power of `A`. -/
theorem coefficient_mem_kerPowSubOne {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v) (n : ℕ) :
    v n ∈ A.kerPowSubOne m :=
  ContinuousLinearMap.mem_kerPowSubOne_of_apply_eq_smul hξ (hv n)
/-- The matching Fourier projector recovers every actual Taylor coefficient. -/
theorem cyclicEigenProj_apply_coefficient {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hm : 0 < m)
    (hv : CoefficientRelation A ξ v) (n : ℕ) :
    A.cyclicEigenProj ξ m (n % m) (v n) = v n := by
  have hξ0 : ξ ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hξ
  apply ContinuousLinearMap.cyclicEigenProj_apply_of_apply_eq_smul hm hξ0
  rw [← _root_.pow_eq_pow_mod n hξ]
  exact hv n
/-- If the coefficient also lies in the `ξ ^ a` eigenspace and `n % m ≠ a`, it is zero. -/
theorem coefficient_eq_zero_of_apply_eq_smul_of_mod_ne {A : V →L[ℂ] V} {ξ : ℂ} {m a n : ℕ}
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
theorem tsum_mem_kerPowSubOne {A : V →L[ℂ] V} {ξ z : ℂ}
    {m : ℕ} {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (hs : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, z ^ n • v n ∈ A.kerPowSubOne m := by
  rw [ContinuousLinearMap.mem_kerPowSubOne_iff, (A ^ m).map_tsum hs]
  exact tsum_congr fun n ↦ by
    rw [map_smul,
      ContinuousLinearMap.mem_kerPowSubOne_iff.mp (coefficient_mem_kerPowSubOne hξ hv n)]
/-- At a point of summability, rotation of the Taylor sum applies the operator `A`. -/
theorem tsum_equivariant_of_coefficientRelation (A : V →L[ℂ] V) (ξ z : ℂ)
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
theorem apply_residueCoefficients_eq_smul {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (a q : ℕ) :
    A (residueCoefficients v m a q) = ξ ^ a • residueCoefficients v m a q := by
  rw [residueCoefficients_apply, hv, pow_add, pow_mul, hξ, one_pow, mul_one]
/-- Coefficient normal forms are natural under an intertwining change of coordinates. -/
theorem coefficientRelation_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : V →L[ℂ] V} {B : W →L[ℂ] W} {L : V →L[ℂ] W} {ξ : ℂ} {v : ℕ → V}
    (hL : ∀ x, L (A x) = B (L x)) (hv : CoefficientRelation A ξ v) :
    CoefficientRelation B ξ (fun n ↦ L (v n)) := by
  intro n
  rw [← hL, hv n, map_smul]
/-- At any point of summability, a residue quotient belongs to the prescribed eigenspace. -/
theorem apply_residueQuotientGerm_eq_smul {A : V →L[ℂ] V} {ξ w : ℂ} {m : ℕ}
    (a : ℕ) {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (hs : Summable fun q : ℕ ↦ w ^ q • residueCoefficients v m a q) :
    A (residueQuotientGerm v m a w) = ξ ^ a • residueQuotientGerm v m a w := by
  rw [residueQuotientGerm_eq_tsum, A.map_tsum hs, ← tsum_const_smul'']
  exact tsum_congr fun q ↦ by
    rw [map_smul, apply_residueCoefficients_eq_smul hξ hv, smul_comm]

/-- A residue quotient obtained from the original normal majorant takes values in its prescribed
eigenspace on a genuine neighborhood of the origin. -/
theorem eventually_apply_residueQuotientGerm_eq_smul_of_summable_norm [CompleteSpace V]
    {A : V →L[ℂ] V} {ξ : ℂ} (v : ℕ → V) (r : ℝ) (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) (hξpow : ξ ^ m = 1) (a : ℕ)
    (hv : CoefficientRelation A ξ v)
    (hs : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      A (residueQuotientGerm v m a w) = ξ ^ a • residueQuotientGerm v m a w := by
  have hp := hasFPowerSeriesAt_residueQuotientGerm_of_summable_norm (𝕜 := ℂ) v r hr hm a hs
  filter_upwards [hp.eventually_hasSum] with w hw
  exact apply_residueQuotientGerm_eq_smul a hξpow hv
    (by simpa only [zero_add, residueQuotientPowerSeries_apply_diag] using hw.summable)

/-- An equivariant holomorphic function has a local residue normal form whose analytic quotient
germs take values in the corresponding eigenspaces near zero. -/
theorem exists_residueNormalForm_of_equivariantOnBall [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (m : ℕ) [NeZero m] (hξ : ξ ^ m = 1)
    (H : ℂ → V) (R : ℝ) (hR : 0 < R)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (he : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 R)) :
    ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < ENNReal.ofReal R ∧
      (∀ a : ZMod m, AnalyticAt ℂ (residueQuotientGerm (𝕜 := ℂ) (taylorCoeffZero H) m a.val) 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℂ),
          A (residueQuotientGerm (taylorCoeffZero H) m a.val w) =
            ξ ^ a.val • residueQuotientGerm (taylorCoeffZero H) m a.val w) ∧
      ∀ {z : ℂ}, ‖z‖ < r →
        H z = ∑ a : ZMod m,
          z ^ a.val • residueQuotientGerm (taylorCoeffZero H) m a.val (z ^ m) := by
  obtain ⟨hc, hp, _⟩ := coefficientRelation_and_hasFPowerSeriesOnBall A ξ H R hR hH he
  obtain ⟨r, hr, hrR, hs, ha, hsum⟩ :=
    exists_residueNormalForm_of_hasFPowerSeriesOnBall H (taylorCoeffZero H) m (ENNReal.ofReal R) hp
  exact ⟨r, hr, hrR, fun a ↦ ⟨ha a,
    eventually_apply_residueQuotientGerm_eq_smul_of_summable_norm (taylorCoeffZero H) r
      (by exact_mod_cast hr) (NeZero.pos m) hξ a.val hc hs⟩, hsum⟩

end TauCeti.EllipticCoefficientNormalForm
