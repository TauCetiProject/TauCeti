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
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SumOverResidueClass
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
public import TauCeti.Analysis.Complex.PowSubstitution
public import TauCeti.Analysis.Complex.UpperHalfPlane.EllipticWeightGauge
public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.RingTheory.RootsOfUnity.Orthogonality
public import TauCeti.LinearAlgebra.Eigenspace.CyclicRoots
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
/-!
# Local coefficient normal forms at elliptic points
This file develops the finite-order linear algebra and coefficient bookkeeping used by the local
orbifold normal form of a vector-valued modular function.  If `A` is the weight-corrected action of
an elliptic stabilizer and `ξ` is its disk-coordinate multiplier, equivariance forces the `n`th
Taylor coefficient into the `ξ ^ n` eigenspace of `A`.  Only the subspace on which `A ^ m = 1`
is used; no relation is imposed on an unused ambient summand.
The analytic statements below use ordinary Taylor series in the disk coordinate.  This keeps the
local assertion independent of cusp expansions and of any global presentation by `S` and `T`.
The normal form gives elliptic local exponents and decomposes a germ into analytic functions of
the quotient coordinate. The linearizing-coordinate variant uses `Subgroup.LinearizingCoordinate`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §2.1 (p. 4) and §2.3, Lemma 2.1, equations (13)–(14) (pp. 6–7).
-/
public section
open scoped BigOperators MatrixGroups UpperHalfPlane
namespace TauCeti.EllipticCoefficientNormalForm
open Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- Extend the existing inverse chart outside its open disc only to represent a germ on `ℂ`.
All inverse and equivariance facts below come from `discCoordinateHomeomorph`. -/
private noncomputable def discInverseGerm (τ₀ : ℍ) (t : ℂ) : ℍ :=
  if ht : ‖t‖ < 1 then (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm
    (Complex.UnitDisc.mk t ht) else τ₀
private theorem discInverseGerm_of_lt (τ₀ : ℍ) {t : ℂ} (ht : ‖t‖ < 1) :
    discInverseGerm τ₀ t = (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm
      (Complex.UnitDisc.mk t ht) := by rw [discInverseGerm, dite_eq_left ht]
private theorem discInverseGerm_zero (τ₀ : ℍ) : discInverseGerm τ₀ 0 = τ₀ := by
  apply UpperHalfPlane.discCoordinate_injective τ₀
  rw [discInverseGerm_of_lt τ₀ (by norm_num),
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm]
  simp
private theorem continuousAt_discInverseGerm (τ₀ : ℍ) :
    ContinuousAt (discInverseGerm τ₀) 0 := by
  apply UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
  have h : (fun t : ℂ ↦ (discInverseGerm τ₀ t : ℂ)) =ᶠ[𝓝 0]
      (fun t ↦ ((τ₀ : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ) * t) / (1 - t)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
    rw [discInverseGerm_of_lt τ₀ (by simpa using ht)]
    exact UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply _ _
  exact ((UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm τ₀) 0
    (by simp)).continuousAt.congr h.symm
/-- The integer-weight gauge in the disc chart. Off the open unit disc, its value is the
constant `(τ₀ - conj τ₀) ^ k • F τ₀`. -/
noncomputable def localEllipticGauge (τ₀ : ℍ) (k : ℤ) (F : ℍ → V) (t : ℂ) : V :=
  if ‖t‖ < 1 then UpperHalfPlane.ellipticWeightGauge τ₀ k F t
  else ((τ₀ : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ k • F τ₀

/-- On the open disc the weight factor is computed at the inverse-chart point. -/
theorem localEllipticGauge_eq_of_norm_lt (τ₀ : ℍ) (k : ℤ) (F : ℍ → V) {t : ℂ}
    (ht : ‖t‖ < 1) :
    localEllipticGauge τ₀ k F t =
      let z := (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht)
      ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ k • F z := by
  rw [localEllipticGauge, ite_eq_left ht, UpperHalfPlane.ellipticWeightGauge_apply,
    show UpperHalfPlane.discCoordinateInv τ₀ t = _ from
      UpperHalfPlane.discCoordinateInv_eq_symm τ₀ (Complex.UnitDisc.mk t ht),
    UpperHalfPlane.ofComplex_apply]

/-- The gauge evaluated at the disc coordinate is the original section times its weight factor. -/
theorem localEllipticGauge_discCoordinate (τ₀ : ℍ) (k : ℤ) (F : ℍ → V) (z : ℍ) :
    localEllipticGauge τ₀ k F (UpperHalfPlane.discCoordinate τ₀ z) =
      ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ k • F z := by
  rw [localEllipticGauge, ite_eq_left (UpperHalfPlane.norm_discCoordinate_lt_one _ _),
    UpperHalfPlane.ellipticWeightGauge_discCoordinate]
/-- Reconstruction of an upper-half-plane function from its disc germ. -/
noncomputable def inverseLocalEllipticGauge (τ₀ : ℍ) (k : ℤ) (H : ℂ → V) (z : ℍ) : V :=
  ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) • H (UpperHalfPlane.discCoordinate τ₀ z)
theorem inverseLocalEllipticGauge_apply (τ₀ : ℍ) (k : ℤ) (H : ℂ → V) (z : ℍ) :
    inverseLocalEllipticGauge τ₀ k H z =
      ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) •
        H (UpperHalfPlane.discCoordinate τ₀ z) := by
  rw [inverseLocalEllipticGauge]
/-- Reconstruction is a left inverse for every integer weight. -/
@[simp]
theorem inverseLocalEllipticGauge_localEllipticGauge (τ₀ : ℍ) (k : ℤ) (F : ℍ → V)
    (z : ℍ) : inverseLocalEllipticGauge τ₀ k (localEllipticGauge τ₀ k F) z = F z := by
  rw [inverseLocalEllipticGauge_apply, localEllipticGauge_discCoordinate, ← mul_smul,
    zpow_neg_mul_zpow_self k (UpperHalfPlane.coe_sub_conj_ne_zero τ₀ z), one_smul]
/-- The gauge is also a right inverse throughout the existing open disc. -/
theorem localEllipticGauge_inverseLocalEllipticGauge (τ₀ : ℍ) (k : ℤ) (H : ℂ → V)
    {t : ℂ} (ht : ‖t‖ < 1) :
    localEllipticGauge τ₀ k (inverseLocalEllipticGauge τ₀ k H) t = H t := by
  rw [localEllipticGauge_eq_of_norm_lt τ₀ k _ ht]
  dsimp only
  rw [inverseLocalEllipticGauge_apply,
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm, ← mul_smul,
    ← zpow_add₀ (UpperHalfPlane.coe_sub_conj_ne_zero _ _), add_neg_cancel, zpow_zero,
    one_smul]
  simp only [Complex.UnitDisc.coe_mk]
/-- An upper-half-plane germ analytic at the center has an analytic gauge at zero. -/
theorem analyticAt_localEllipticGauge (τ₀ : ℍ) {k : ℤ} {F : ℍ → V}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ)) :
    AnalyticAt ℂ (localEllipticGauge τ₀ k F) 0 := by
  let g : ℂ → ℂ := fun t ↦ ((τ₀ : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ) * t) / (1 - t)
  have hg : AnalyticAt ℂ g 0 :=
    (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm τ₀) 0 (by simp)
  have hg0 : g 0 = (τ₀ : ℂ) := by simp [g]
  have hb : g 0 - (starRingEnd ℂ) (τ₀ : ℂ) ≠ 0 := by
    rw [hg0]; exact UpperHalfPlane.coe_sub_conj_ne_zero τ₀ τ₀
  have ha : AnalyticAt ℂ (fun t ↦ (g t - (starRingEnd ℂ) (τ₀ : ℂ)) ^ k •
      (F ∘ UpperHalfPlane.ofComplex) (g t)) 0 :=
    ((hg.fun_sub analyticAt_const).fun_zpow hb).fun_smul (hF.comp_of_eq hg hg0)
  apply ha.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
  have ht' : ‖t‖ < 1 := by simpa using ht
  rw [localEllipticGauge, ite_eq_left ht', UpperHalfPlane.ellipticWeightGauge_apply,
    UpperHalfPlane.discCoordinateInv_apply]
  rfl
/-- An analytic disc germ reconstructs an analytic upper-half-plane germ in the same chart. -/
theorem analyticAt_inverseLocalEllipticGauge (τ₀ : ℍ) {k : ℤ} {H : ℂ → V}
    (hH : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (inverseLocalEllipticGauge τ₀ k H ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) := by
  have hn := UpperHalfPlane.coe_sub_conj_ne_zero τ₀ τ₀
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ (z - (τ₀ : ℂ)) / (z - (starRingEnd ℂ) (τ₀ : ℂ))) (τ₀ : ℂ) :=
    (analyticAt_id.fun_sub analyticAt_const).fun_div
      (analyticAt_id.fun_sub analyticAt_const) hn
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ (z - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) •
      H ((z - (τ₀ : ℂ)) / (z - (starRingEnd ℂ) (τ₀ : ℂ)))) (τ₀ : ℂ) :=
    ((analyticAt_id.fun_sub analyticAt_const).fun_zpow hn).fun_smul
      (hH.comp_of_eq hd (by simp))
  apply ha.congr
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ₀.im_pos] with z hz
  simp only [Function.comp_apply, inverseLocalEllipticGauge,
    UpperHalfPlane.discCoordinate_def, Function.comp_apply, id_eq] at hz ⊢
  rw [hz]
private theorem fixedPoint_multiplier_norm (γ : SL(2, ℝ)) (τ₀ : ℍ) (hfix : γ • τ₀ = τ₀) :
    ‖(UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2‖ = 1 := by
  have hn := Matrix.SpecialLinearGroup.norm_denom_eq_one_of_smul_eq_self hfix
  rw [norm_pow, norm_inv, hn, inv_one, one_pow]
private theorem discCoordinate_rotation (γ : SL(2, ℝ)) (τ₀ : ℍ) (hfix : γ • τ₀ = τ₀)
    (z : ℍ) :
    UpperHalfPlane.discCoordinate τ₀ (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 *
        UpperHalfPlane.discCoordinate τ₀ z := by
  rw [← Matrix.SpecialLinearGroup.mapGL_smul,
    UpperHalfPlane.discCoordinate_smul_of_smul_eq_self (by simp)
      (by simpa only [Matrix.SpecialLinearGroup.mapGL_smul] using hfix),
    Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hfix]
  simp only [div_eq_mul_inv, pow_two]

/-- A single automorphy equation becomes constant equivariance in the existing disc chart. -/
theorem localEllipticGauge_equivariant (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (F : ℍ → V) (hfix : γ • τ₀ = τ₀) {t : ℂ} (ht : ‖t‖ < 1)
    (hF : F (γ • (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm
          (Complex.UnitDisc.mk t ht)) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ)
        ((UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht))) ^ k •
        ρ (F ((UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht)))) :
    localEllipticGauge τ₀ k F
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (localEllipticGauge τ₀ k F t) := by
  let z := (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht)
  have hz : UpperHalfPlane.discCoordinate τ₀ z = t :=
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm τ₀ (Complex.UnitDisc.mk t ht)
  rw [← hz, ← discCoordinate_rotation γ τ₀ hfix, localEllipticGauge,
    ite_eq_left (UpperHalfPlane.norm_discCoordinate_lt_one _ _)]
  conv_rhs => rw [localEllipticGauge, ite_eq_left (UpperHalfPlane.norm_discCoordinate_lt_one _ _)]
  exact UpperHalfPlane.ellipticWeightGauge_discCoordinate_smul γ hfix z F ρ hF
/-- Constant equivariance in the disc chart gives weight automorphy of the reconstruction. -/
theorem inverseLocalEllipticGauge_automorphic (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V) (hfix : γ • τ₀ = τ₀) (z : ℍ)
    (hH : H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 *
        UpperHalfPlane.discCoordinate τ₀ z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (H (UpperHalfPlane.discCoordinate τ₀ z))) :
    inverseLocalEllipticGauge τ₀ k H (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k •
        ρ (inverseLocalEllipticGauge τ₀ k H z) := by
  let u := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀
  let p := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
  have hu : u ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hp : p ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [inverseLocalEllipticGauge, discCoordinate_rotation γ τ₀ hfix]
  rw [hH, UpperHalfPlane.coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self hfix]
  have heq (x : ℂ) : (x * p⁻¹ * u) ^ (-k) * u ^ k = p ^ k * x ^ (-k) := by
    rw [mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
    field_simp [zpow_ne_zero k hp, zpow_ne_zero k hu]
    rw [zpow_neg_mul_zpow_self k hu, one_div]
  rw [← mul_smul, heq, inverseLocalEllipticGauge, map_smul, mul_smul]
/-- An automorphy germ pulls back through the existing chart to a constant-equivariant germ. -/
theorem localEllipticGauge_eventually_equivariant (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (F : ℍ → V) (hfix : γ • τ₀ = τ₀)
    (hF : ∀ᶠ z in 𝓝 τ₀, F (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k • ρ (F z)) :
    ∀ᶠ t in 𝓝 0, localEllipticGauge τ₀ k F
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (localEllipticGauge τ₀ k F t) := by
  have htend : Tendsto (discInverseGerm τ₀) (𝓝 0) (𝓝 τ₀) := by
    simpa only [discInverseGerm_zero] using (continuousAt_discInverseGerm τ₀).tendsto
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, htend.eventually hF] with t ht hf
  have ht' : ‖t‖ < 1 := by simpa using ht
  apply localEllipticGauge_equivariant γ τ₀ ρ F hfix ht'
  simpa only [discInverseGerm_of_lt τ₀ ht'] using hf
/-- An equivariant disc germ reconstructs an automorphic upper-half-plane germ. -/
theorem inverseLocalEllipticGauge_eventually_automorphic (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V) (hfix : γ • τ₀ = τ₀)
    (hH : ∀ᶠ t in 𝓝 0, H
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t)) :
    ∀ᶠ z in 𝓝 τ₀, inverseLocalEllipticGauge τ₀ k H (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k •
        ρ (inverseLocalEllipticGauge τ₀ k H z) := by
  have htend : Tendsto (UpperHalfPlane.discCoordinate τ₀) (𝓝 τ₀) (𝓝 0) := by
    simpa only [UpperHalfPlane.discCoordinate_self] using
      (UpperHalfPlane.continuous_discCoordinate τ₀).continuousAt.tendsto (x := τ₀)
  filter_upwards [htend.eventually hH] with z hz
  exact inverseLocalEllipticGauge_automorphic γ τ₀ ρ H hfix z hz
/-- The coefficient relation forced by the local equivariance equation. -/
def CoefficientRelation (A : V →L[ℂ] V) (ξ : ℂ) (v : ℕ → V) : Prop :=
  ∀ n, A (v n) = ξ ^ n • v n

/-- The coefficient relation is the family of pointwise eigenvalue equations. -/
theorem coefficientRelation_iff {A : V →L[ℂ] V} {ξ : ℂ} {v : ℕ → V} :
    CoefficientRelation A ξ v ↔ ∀ n, A (v n) = ξ ^ n • v n := by
  simp only [CoefficientRelation]
/-- The ordinary Taylor coefficient at the disk origin. -/
noncomputable def taylorCoeffZero (H : ℂ → V) (n : ℕ) : V :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n H 0
/-- The Taylor coefficient at zero is the factorial-normalized iterated derivative. -/
theorem taylorCoeffZero_def (H : ℂ → V) (n : ℕ) :
    taylorCoeffZero H n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n H 0 := by
  simp only [taylorCoeffZero]

/-- On some positive local disk the Taylor expansion is normally convergent, rather than merely
pointwise summable. -/
theorem exists_hasFPowerSeriesOnBall_taylorCoeffZero [CompleteSpace V]
    (H : ℂ → V) (r : ℝ) (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r)) :
    ∃ R : ENNReal,
      HasFPowerSeriesOnBall H (mkPiRingSeries ℂ (taylorCoeffZero H)) 0 R ∧
      ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
        Summable fun n : ℕ ↦ ‖z ^ n • taylorCoeffZero H n‖ := by
  have hH' : DifferentiableOn ℂ H (Metric.eball 0 (ENNReal.ofReal r)) := by
    simpa only [Metric.eball_ofReal] using hH
  have hR : HasFPowerSeriesOnBall H (mkPiRingSeries ℂ (taylorCoeffZero H))
      0 (ENNReal.ofReal r) := hH'.hasFPowerSeriesOnBall_eball (by simpa using hr)
  refine ⟨ENNReal.ofReal r, hR, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.eball (0 : ℂ) (mkPiRingSeries ℂ (taylorCoeffZero H)).radius :=
    Metric.eball_subset_eball hR.r_le hz
  simpa only [mkPiRingSeries_apply] using
    (mkPiRingSeries ℂ (taylorCoeffZero H)).summable_norm_apply hz'
/-- Equivariance near zero forces the Taylor coefficient relation. -/
theorem coefficientRelation_of_eventuallyEq (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V)
    (hH : ContDiffAt ℂ ⊤ H 0)
    (hEquiv : (fun z ↦ H (ξ * z)) =ᶠ[𝓝 0] A ∘ H) :
    CoefficientRelation A ξ (taylorCoeffZero H) := by
  rw [coefficientRelation_iff]
  intro n
  have hd := hEquiv.iteratedDeriv_eq n
  rw [TauCeti.iteratedDeriv_comp_mul_left, A.iteratedDeriv_comp_left hH le_top] at hd
  simp only [mul_zero] at hd
  rw [taylorCoeffZero, map_smul, smul_comm]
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
  · exact (hH.analyticAt hball).contDiffAt
  · exact Filter.mem_of_superset hball hEquiv

/-- The local hypotheses simultaneously give the forced coefficient relation and a normally
convergent Taylor expansion on a genuine disk.  No extension of the germ to the whole complex
plane is used. -/
theorem coefficientRelation_and_exists_hasFPowerSeriesOnBall [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V) (r : ℝ)
    (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r))
    (hEquiv : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 r)) :
    CoefficientRelation A ξ (taylorCoeffZero H) ∧
      ∃ R : ENNReal,
        HasFPowerSeriesOnBall H (mkPiRingSeries ℂ (taylorCoeffZero H)) 0 R ∧
        ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
          Summable fun n : ℕ ↦ ‖z ^ n • taylorCoeffZero H n‖ := by
  exact ⟨coefficientRelation_of_equivariantOnBall A ξ H r hr hH hEquiv,
    exists_hasFPowerSeriesOnBall_taylorCoeffZero H r hr hH⟩
/-- A locally analytic automorphic function has an equivariant gauge on a positive disk.
Its Taylor coefficients satisfy the weight-corrected coefficient relation and sum normally on
a positive disk. -/
theorem exists_coefficientRelation_and_exists_hasFPowerSeriesOnBall_of_analyticAt_automorphic
    [CompleteSpace V] {k : ℤ}
    (γ : SL(2, ℝ)) (τ₀ : ℍ) (ρ : V →L[ℂ] V) (F : ℍ → V)
    (hfix : γ • τ₀ = τ₀)
    (hAnalytic : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ))
    (hF : ∀ᶠ z in 𝓝 τ₀, F (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k • ρ (F z)) :
    ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ (localEllipticGauge τ₀ k F) (Metric.ball 0 r) ∧
      Set.EqOn
        (fun t ↦ localEllipticGauge τ₀ k F
          ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t))
        (fun t ↦ (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
          ρ (localEllipticGauge τ₀ k F t)) (Metric.ball 0 r) ∧
      CoefficientRelation ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2)
        (taylorCoeffZero (localEllipticGauge τ₀ k F)) ∧
      ∃ R : ENNReal,
        HasFPowerSeriesOnBall (localEllipticGauge τ₀ k F)
          (mkPiRingSeries ℂ (taylorCoeffZero (localEllipticGauge τ₀ k F))) 0 R ∧
        ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
          Summable fun n : ℕ ↦ ‖z ^ n • taylorCoeffZero (localEllipticGauge τ₀ k F) n‖ := by
  let H := localEllipticGauge τ₀ k F
  have hHa : AnalyticAt ℂ H 0 := analyticAt_localEllipticGauge τ₀ hAnalytic
  have hHeq : ∀ᶠ t in 𝓝 0,
      H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t) :=
    localEllipticGauge_eventually_equivariant γ τ₀ ρ F hfix hF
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
  exact coefficientRelation_and_exists_hasFPowerSeriesOnBall
    ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
    ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2) H r hr hHd hEqOn
/-- Every coefficient forced by an order-`m` multiplier belongs to the compatible subspace. -/
theorem coefficient_mem_compatibleSubspace {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v) (n : ℕ) :
    v n ∈ compatibleSubspace A m :=
  mem_compatibleSubspace_of_apply_eq_smul hξ (hv n)
/-- The matching Fourier projector recovers every actual Taylor coefficient. -/
theorem cyclicEigenProjCLM_apply_coefficient {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m)
    (hv : CoefficientRelation A ξ v) (n : ℕ) :
    cyclicEigenProjCLM A ξ m (n % m) (v n) = v n := by
  apply cyclicEigenProjCLM_apply_of_apply_eq_smul hm (hξ.ne_zero hm.ne')
  rw [← _root_.pow_eq_pow_mod n hξ.pow_eq_one]
  exact hv n
/-- Exact vanishing-order congruence: a coefficient placed in the wrong eigenspace is zero. -/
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
/-- Every value of a convergent equivariant germ lies in the compatible subspace, even when the
ambient operator does not have finite order. -/
theorem tsum_mem_compatibleSubspace {A : V →L[ℂ] V} {ξ z : ℂ}
    {m : ℕ} {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (hs : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, z ^ n • v n ∈ compatibleSubspace A m := by
  rw [mem_compatibleSubspace_iff, (A ^ m).map_tsum hs]
  exact tsum_congr fun n ↦ by
    rw [map_smul, mem_compatibleSubspace_iff.mp (coefficient_mem_compatibleSubspace hξ hv n)]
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
  have hp := hasFPowerSeriesAt_residueQuotientGerm_of_summable_norm v r hr hm a hs
  filter_upwards [hp.eventually_hasSum] with w hw
  exact apply_residueQuotientGerm_eq_smul a hξpow hv
    (by simpa only [zero_add, residueQuotientPowerSeries_apply_diag] using hw.summable)
end TauCeti.EllipticCoefficientNormalForm
