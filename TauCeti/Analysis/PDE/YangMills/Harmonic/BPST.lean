/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Harmonic.SelfDual
public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Bogomolnyi
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.TopologicalClass
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Quaternion
public import TauCeti.Algebra.Quaternion.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.TopologicallyTrivial
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The BPST instanton

Write a point `x` of `ℝ⁴` as the quaternion `x₀ + x₁ i + x₂ j + x₃ k`, with conjugate
`x* = x₀ - x₁ i - x₂ j - x₃ k`, and let `Φ` be the matrix of a quaternion
(`Quaternion.toComplexMatrix`), which carries the imaginary quaternions onto the Lie algebra
`𝔰𝔲(2)` (`TauCeti.YangMills.su2OfQuaternion`). The **BPST instanton** of Belavin, Polyakov, Schwartz
and Tyupkin is the `SU(2)`-connection on `ℝ⁴` with potential

`A(x) = Φ(Im (x* dx)) / (1 + |x|²)`, that is `A(x)(v) = Φ(Im (x* v)) / (1 + |x|²)`,

for the structure group `SU(2)` with the trace form `⟨X, Y⟩ = -Re tr (X Y)`. This file computes its
curvature,

`F(x)(v, w) = Φ(v* w - w* v) / (1 + |x|²)²`, the form `Φ(dx* ∧ dx) / (1 + |x|²)²`,

and derives its basic invariants. The curvature is anti-self-dual for the standard orientation of
`ℝ⁴`: in the standard frame `F₀₁ = -F₂₃ = 2Φ(i)`, `F₀₂ = F₁₃ = 2Φ(j)` and `F₀₃ = -F₁₂ = 2Φ(k)`,
up to the factor `(1 + |x|²)⁻²`. In the basis `su2I`, `su2J`, `su2K` of `𝔰𝔲(2)` these are
`Φ(i) = su2K`, `Φ(j) = su2I` and `Φ(k) = su2J`. Its energy density is
`|F|² = 48 / (1 + |x|²)⁴`, so that

`ℰ = ∫_{ℝ⁴} |F|² = 4 · vol(B₁) · ∫₀^∞ 48 r³ / (1 + r²)⁴ dr = 4 · (π² / 2) · 4 = 8π²`.

Being anti-self-dual, the BPST potential is harmonic Yang–Mills, and its characteristic number
`χ = -∫ ⟨F ∧ F⟩` equals its energy. These values are kept by the translates and dilates
`x ↦ c A(c (x - b))`. Since `χ ≠ 0`, none of these potentials is topologically trivial: they are
gauge equivalent to no potential in `\dot H¹(ℝ⁴)`.

The BPST potential realises the energy `8π² = 16π² / γ₀²` of the gap theorem for `SU(2)`, where
`γ₀ = √2` is the structure constant of `𝔰𝔲(2)` with the trace form.

## Main definitions

* `TauCeti.YangMills.bpstPotential`: the BPST potential.

## Main results

* `TauCeti.YangMills.contDiff_bpstPotential`: the potential is smooth.
* `TauCeti.YangMills.curvatureOfFDeriv_bpstPotential_apply`: its curvature.
* `TauCeti.YangMills.half_bilinearHilbertSchmidtEnergy_curvatureOfFDeriv_bpstPotential`:
  `|F(x)|² = 48 / (1 + |x|²)⁴`.
* `TauCeti.YangMills.vectorFormSelfDualPart_eq_zero_of_bpstPotential`: the curvature is
  anti-self-dual.
* `TauCeti.YangMills.isHarmonicYangMills_bpstPotential`: the potential is harmonic Yang–Mills.
* `TauCeti.YangMills.energy_bpstPotential`: its energy is `8π²`.
* `TauCeti.YangMills.characteristicNumber_negInner_bpstPotential`: its characteristic number is
  `8π²`.
* `TauCeti.YangMills.isHarmonicYangMills_smul_bpstPotential_smul_sub`,
  `TauCeti.YangMills.energy_smul_bpstPotential_smul_sub`,
  `TauCeti.YangMills.characteristicNumber_negInner_smul_bpstPotential_smul_sub`: the same for the
  translates and dilates.
* `TauCeti.YangMills.not_isTopologicallyTrivial_smul_bpstPotential_smul_sub`,
  `TauCeti.YangMills.not_isTopologicallyTrivial_bpstPotential`: none of them is topologically
  trivial.

## References

* A. A. Belavin, A. M. Polyakov, A. S. Schwartz and Yu. S. Tyupkin, *Pseudoparticle solutions of
  the Yang–Mills equations*, Phys. Lett. B 59 (1975), 85–87.
* D. S. Freed and K. K. Uhlenbeck, *Instantons and Four-Manifolds*, Chapter 3.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Section 3.4.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Theorem 1.29.
-/

public section

noncomputable section

namespace TauCeti.YangMills

open CompactMatrixStructureGroup Quaternion _root_.MeasureTheory Module
open scoped RealInnerProductSpace ContDiff

universe w

/-- The bilinear map `(x, v) ↦ Φ(Im (x* v))` on `ℝ⁴`, the numerator of the BPST potential. -/
private def bpstNumerator : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ]
    (specialUnitary (Fin 2)).NormedLieAlgebra :=
  ((ContinuousLinearMap.compL ℝ ℍ[ℝ] ℍ[ℝ] _ su2OfQuaternion) ∘L
      ContinuousLinearMap.mul ℝ ℍ[ℝ]).bilinearComp
    ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).toContinuousLinearMap ∘L
      linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem bpstNumerator_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    bpstNumerator x v = su2OfQuaternion
      (star (linearIsometryEquivTuple.symm x) * linearIsometryEquivTuple.symm v) := by
  simp [bpstNumerator]

/-- The **BPST potential** `A(x) = Φ(Im (x* dx)) / (1 + |x|²)` on `ℝ⁴`, for the structure group
`SU(2)` with the trace form. Here a point `x` of `ℝ⁴` is the quaternion
`x₀ + x₁ i + x₂ j + x₃ k`, and `Φ` is the matrix of a quaternion, so that
`A(x)(v) = Φ(Im (x* v)) / (1 + |x|²)`. -/
def bpstPotential (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] (specialUnitary (Fin 2)).NormedLieAlgebra :=
  (1 + ‖x‖ ^ 2)⁻¹ • bpstNumerator x

/-- The values of the BPST potential: `A(x)(v) = Φ(Im (x* v)) / (1 + |x|²)`. -/
theorem bpstPotential_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    bpstPotential x v = (1 + ‖x‖ ^ 2)⁻¹ • su2OfQuaternion
      (star (linearIsometryEquivTuple.symm x) * linearIsometryEquivTuple.symm v) := by
  simp [bpstPotential, bpstNumerator_apply]

/-- The BPST potential vanishes at the origin. -/
@[simp]
theorem bpstPotential_zero : bpstPotential 0 = 0 := by
  ext1 v
  simp [bpstPotential_apply]

private theorem one_add_norm_sq_ne_zero (x : EuclideanSpace ℝ (Fin 4)) : 1 + ‖x‖ ^ 2 ≠ 0 := by
  positivity

private theorem bpstPotential_eq :
    bpstPotential = fun x => (1 + ‖x‖ ^ 2)⁻¹ • bpstNumerator x :=
  (rfl)

/-- The BPST potential is smooth. -/
theorem contDiff_bpstPotential : ContDiff ℝ ∞ bpstPotential := by
  rw [bpstPotential_eq]
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).inv one_add_norm_sq_ne_zero).smul
    bpstNumerator.contDiff

/-- The derivative of the BPST potential. -/
private theorem hasFDerivAt_bpstPotential (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt bpstPotential ((1 + ‖x‖ ^ 2)⁻¹ • bpstNumerator +
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹)).comp
        (2 • innerSL ℝ x)).smulRight (bpstNumerator x)) x := by
  rw [bpstPotential_eq]
  exact ((hasFDerivAt_inv (one_add_norm_sq_ne_zero x)).comp x
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1)).smul bpstNumerator.hasFDerivAt

/-- The quaternion identity behind the curvature of the BPST potential: the imaginary part of
`|a|² (b* c - c* b) - 2 ⟪a, b⟫ a* c + 2 ⟪a, c⟫ a* b + [a* b, a* c]` vanishes. -/
private theorem im_bpst_identity (a b c : ℍ[ℝ]) :
    (normSq a • (star b * c - star c * b) - (2 * (a * star b).re) • (star a * c) +
      (2 * (a * star c).re) • (star a * b) +
      (star a * b * (star a * c) - star a * c * (star a * b))).im = 0 := by
  ext <;> simp [normSq_def'] <;> ring

/-- **The curvature of the BPST potential** is `F(x)(v, w) = Φ(v* w - w* v) / (1 + |x|²)²`. -/
theorem curvatureOfFDeriv_bpstPotential_apply (x v w : EuclideanSpace ℝ (Fin 4)) :
    (specialUnitary (Fin 2)).curvatureOfFDeriv (bpstPotential x) (fderiv ℝ bpstPotential x) v w =
      ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ • su2OfQuaternion
        (star (linearIsometryEquivTuple.symm v) * linearIsometryEquivTuple.symm w -
          star (linearIsometryEquivTuple.symm w) * linearIsometryEquivTuple.symm v) := by
  rw [(hasFDerivAt_bpstPotential x).fderiv, curvatureOfFDeriv_apply]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, bpstNumerator_apply, bpstPotential_apply,
    lie_smul, smul_lie, lie_su2OfQuaternion]
  set a := linearIsometryEquivTuple.symm x
  set b := linearIsometryEquivTuple.symm v
  set c := linearIsometryEquivTuple.symm w
  have hn : ‖x‖ ^ 2 = normSq a := by
    rw [normSq_eq_norm_mul_self, ← sq, LinearIsometryEquiv.norm_map]
  have hi (y : EuclideanSpace ℝ (Fin 4)) :
      innerSL ℝ x y = (a * star (linearIsometryEquivTuple.symm y)).re := by
    rw [innerSL_apply_apply, ← LinearIsometryEquiv.inner_map_map linearIsometryEquivTuple.symm,
      inner_def]
  have h := congrArg su2OfQuaternion (im_bpst_identity a b c)
  rw [su2OfQuaternion_im, map_zero] at h
  simp only [map_add, map_sub, map_smul] at h
  rw [hn, hi, hi]
  have hρ : (1 + normSq a)⁻¹ - (1 + normSq a)⁻¹ ^ 2 * (1 + normSq a) = 0 := by
    have : 1 + normSq a ≠ 0 := by rw [← hn]; positivity
    field_simp
    ring
  simp only [nsmul_eq_mul, map_sub, ← inv_pow]
  linear_combination (norm := module) (1 + normSq a)⁻¹ ^ 2 • h +
    hρ • (su2OfQuaternion (star b * c) - su2OfQuaternion (star c * b))

/-! ### The energy density and anti-self-duality -/

/-- **The energy density of the BPST potential**: `|F(x)|² = 48 / (1 + |x|²)⁴`, where
`|F|² = ∑_{i<j} |F(eᵢ, eⱼ)|²` is half the Hilbert–Schmidt energy of the curvature. -/
theorem half_bilinearHilbertSchmidtEnergy_curvatureOfFDeriv_bpstPotential
    (x : EuclideanSpace ℝ (Fin 4)) :
    2⁻¹ * ((specialUnitary (Fin 2)).curvatureOfFDeriv (bpstPotential x)
      (fderiv ℝ bpstPotential x)).bilinearHilbertSchmidtEnergy = 48 / (1 + ‖x‖ ^ 2) ^ 4 := by
  rw [ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ)
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  have him (q : ℍ[ℝ]) : ‖q.im‖ ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
    simp
  simp only [curvatureOfFDeriv_bpstPotential_apply, norm_smul, mul_pow, norm_su2OfQuaternion_sq,
    him, Fin.sum_univ_four, EuclideanSpace.basisFun_apply, linearIsometryEquivTuple_symm_apply]
  simp
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

-- The pointwise Bogomol'nyi identities are stated for spaces with `Fact (finrank ℝ E = 4)`.
local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩

/-- The wedge density `⋆⟨F ∧ F⟩` of the BPST curvature in the standard frame is
`-48 / (1 + |x|²)⁴`. -/
private theorem wedgeDensity_bpst (x : EuclideanSpace ℝ (Fin 4))
    {F' : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (specialUnitary (Fin 2)).NormedLieAlgebra}
    (hF' : ∀ v w, F' (exteriorPower.ιMulti ℝ 2 ![v, w]) =
      (specialUnitary (Fin 2)).curvatureOfFDeriv (bpstPotential x) (fderiv ℝ bpstPotential x) v w) :
    LinearMap.BilinForm.wedgeDensity (innerₗ (specialUnitary (Fin 2)).NormedLieAlgebra)
      (EuclideanSpace.basisFun (Fin 4) ℝ) F' = -(48 / (1 + ‖x‖ ^ 2) ^ 4) := by
  rw [LinearMap.BilinForm.wedgeDensity_def]
  simp only [hF', innerₗ_apply_apply, curvatureOfFDeriv_bpstPotential_apply, real_inner_smul_left,
    real_inner_smul_right, inner_su2OfQuaternion, inner_def, EuclideanSpace.basisFun_apply,
    linearIsometryEquivTuple_symm_apply]
  simp
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- **The BPST curvature is anti-self-dual**: its self-dual part `F⁺` vanishes at every point, for
the standard orientation of `ℝ⁴`. The curvature is read as a linear map `F'` on bivectors,
`F' (v ∧ w) = F(x)(v, w)`. -/
theorem vectorFormSelfDualPart_eq_zero_of_bpstPotential
    (hkl : 2 + 2 = finrank ℝ (EuclideanSpace ℝ (Fin 4))) (x : EuclideanSpace ℝ (Fin 4))
    {F' : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (specialUnitary (Fin 2)).NormedLieAlgebra}
    (hF' : ∀ v w, F' (exteriorPower.ιMulti ℝ 2 ![v, w]) =
      (specialUnitary (Fin 2)).curvatureOfFDeriv (bpstPotential x) (fderiv ℝ bpstPotential x) v w) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.vectorFormSelfDualPart hkl F' = 0 := by
  have h := half_bilinearHilbertSchmidtEnergy_sub_bilinearWedgePow_negInner
    (e := EuclideanSpace.basisFun (Fin 4) ℝ) hkl rfl hF'
  rw [bilinearWedgePow_negInner_eq_neg_wedgeDensity hF', wedgeDensity_bpst x hF',
    half_bilinearHilbertSchmidtEnergy_curvatureOfFDeriv_bpstPotential] at h
  exact (LinearMap.BilinForm.vectorFormInner_self_eq_zero posDef_toQuadraticMap_innerₗ).1
    (by linarith)

/-! ### The BPST potential as a rough connection -/

private theorem two_add_two_eq_finrank : 2 + 2 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
  simp

private theorem contDiffOn_bpstPotential :
    ContDiffOn ℝ 1 bpstPotential ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4))) :
      Set (EuclideanSpace ℝ (Fin 4))) :=
  (contDiff_bpstPotential.of_le (by exact_mod_cast le_top)).contDiffOn

private theorem hasCurvatureOn_bpstPotential :
    (specialUnitary (Fin 2)).HasCurvatureOn ⊤ bpstPotential fun x =>
      (specialUnitary (Fin 2)).curvatureOfFDeriv (bpstPotential x) (fderiv ℝ bpstPotential x) :=
  contDiffOn_bpstPotential.hasCurvatureOn

/-- **The BPST potential is harmonic Yang–Mills** on `ℝ⁴`, being anti-self-dual. -/
theorem isHarmonicYangMills_bpstPotential :
    (specialUnitary (Fin 2)).IsHarmonicYangMills ⊤ bpstPotential := by
  obtain ⟨F', hF'⟩ := hasCurvatureOn_bpstPotential.exists_ae_apply_ιMulti
  exact hasCurvatureOn_bpstPotential.isHarmonicYangMills_of_vectorFormSelfDualPart_eq_zero
    two_add_two_eq_finrank contDiffOn_bpstPotential.isRoughPotential hF'
    (hF'.mono fun x hx => vectorFormSelfDualPart_eq_zero_of_bpstPotential _ x hx)

/-- An antiderivative of the radial density `r³ · 48 / (1 + r²)⁴` of the BPST energy: with
`u = 1 / (1 + r²)`, it is `8 u³ - 12 u²`. -/
private theorem hasDerivAt_bpst_radial (r : ℝ) :
    HasDerivAt (fun r : ℝ => 8 * ((1 + r ^ 2)⁻¹) ^ 3 - 12 * ((1 + r ^ 2)⁻¹) ^ 2)
      (r ^ 3 * (48 / (1 + r ^ 2) ^ 4)) r := by
  have hne : 1 + r ^ 2 ≠ 0 := by positivity
  have hu : HasDerivAt (fun r : ℝ => (1 + r ^ 2)⁻¹) (-(2 * r) / (1 + r ^ 2) ^ 2) r := by
    convert ((hasDerivAt_pow 2 r).const_add 1).fun_inv hne using 1
    norm_num
  convert ((hu.pow 3).const_mul 8).sub ((hu.pow 2).const_mul 12) using 1
  have hr : (1 + r ^ 2)⁻¹ * (1 + r ^ 2) = 1 := inv_mul_cancel₀ hne
  simp only [div_eq_mul_inv, ← inv_pow, Nat.cast_ofNat]
  linear_combination (48 * r * (1 + r ^ 2)⁻¹ ^ 3) * hr

private theorem tendsto_bpst_radial :
    Filter.Tendsto (fun r : ℝ => 8 * ((1 + r ^ 2)⁻¹) ^ 3 - 12 * ((1 + r ^ 2)⁻¹) ^ 2)
      Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun r : ℝ => (1 + r ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop two_ne_zero))
  simpa using ((hu.pow 3).const_mul 8).sub ((hu.pow 2).const_mul 12)

private theorem nonneg_bpst_radial {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r ^ 3 * (48 / (1 + r ^ 2) ^ 4) := by
  positivity

/-- The radial integral `∫₀^∞ r³ · 48 / (1 + r²)⁴ dr = 4`. -/
private theorem integral_Ioi_bpst_radial :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * (48 / (1 + r ^ 2) ^ 4) = 4 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hasDerivAt_bpst_radial r)
    (fun r hr => nonneg_bpst_radial (le_of_lt hr)) tendsto_bpst_radial]
  norm_num

/-- The radial integral `∫₀^∞ r³ · 48 / (1 + r²)⁴ dr = 4`, as a lower integral. -/
private theorem lintegral_Ioi_bpst_radial :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (48 / (1 + r ^ 2) ^ 4) =
      ENNReal.ofReal 4 := by
  rw [← integral_Ioi_bpst_radial, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hasDerivAt_bpst_radial r)
      (fun r hr => nonneg_bpst_radial (le_of_lt hr)) tendsto_bpst_radial)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => nonneg_bpst_radial
      (le_of_lt hr)))]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr =>
    (ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) 3)).symm

/-- **The energy of the BPST potential** is `ℰ = ∫_{ℝ⁴} |F|² = 8π²`. -/
theorem energy_bpstPotential :
    (specialUnitary (Fin 2)).energy ⊤ bpstPotential = ENNReal.ofReal (8 * Real.pi ^ 2) := by
  rw [hasCurvatureOn_bpstPotential.energy_eq]
  simp only [half_bilinearHilbertSchmidtEnergy_curvatureOfFDeriv_bpstPotential,
    TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  rw [TauCeti.lintegral_fun_norm_addHaar (f := fun r => ENNReal.ofReal (48 / (1 + r ^ 2) ^ 4))
    (by fun_prop), InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, lintegral_Ioi_bpst_radial]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [Nat.factorial]
  ring

/-- The BPST potential has finite energy on `ℝ⁴`. -/
theorem isFiniteEnergyPotential_bpstPotential :
    (specialUnitary (Fin 2)).IsFiniteEnergyPotential ⊤ bpstPotential :=
  ⟨contDiffOn_bpstPotential.isRoughPotential, by
    rw [energy_bpstPotential]
    exact ENNReal.ofReal_lt_top⟩

/-- **The characteristic number of the BPST potential** is `χ = -∫ ⟨F ∧ F⟩ = 8π²`, computed in the
standard frame of `ℝ⁴`. It equals the energy, as for every anti-self-dual connection. -/
theorem characteristicNumber_negInner_bpstPotential :
    (specialUnitary (Fin 2)).characteristicNumber (k := 2) ⊤ (EuclideanSpace.basisFun (Fin 4) ℝ)
      (specialUnitary (Fin 2)).negInner bpstPotential = 8 * Real.pi ^ 2 := by
  obtain ⟨F', hF'⟩ := hasCurvatureOn_bpstPotential.exists_ae_apply_ιMulti
  rw [(hasCurvatureOn_bpstPotential.characteristicNumber_negInner_eq_toReal_energy_iff
      two_add_two_eq_finrank rfl hF' isFiniteEnergyPotential_bpstPotential.energy_lt_top).2
      (hF'.mono fun x hx => vectorFormSelfDualPart_eq_zero_of_bpstPotential _ x hx),
    energy_bpstPotential, ENNReal.toReal_ofReal (by positivity)]

/-! ### Translations and dilations -/

/-- The BPST potential centred at `b` with scale `c` is the dilate by `c` of a translate. -/
private theorem smul_bpstPotential_smul_sub_eq (c : ℝ) (b : EuclideanSpace ℝ (Fin 4)) :
    (fun x => c • bpstPotential (c • (x - b))) =
      fun x => c • (fun y => bpstPotential (y + -(c • b))) (c • x) := by
  simp [sub_eq_add_neg]

/-- **The translated and dilated BPST potentials are harmonic Yang–Mills**: for every centre `b`
and scale `c`, the potential `x ↦ c A(c (x - b))` is harmonic on `ℝ⁴`. -/
theorem isHarmonicYangMills_smul_bpstPotential_smul_sub (c : ℝ) (b : EuclideanSpace ℝ (Fin 4)) :
    (specialUnitary (Fin 2)).IsHarmonicYangMills ⊤ fun x => c • bpstPotential (c • (x - b)) := by
  rw [smul_bpstPotential_smul_sub_eq]
  exact (isHarmonicYangMills_bpstPotential.comp_add_right (Ω' := ⊤) (Set.mapsTo_univ _ _)).dilate
    (Set.mapsTo_univ _ _)

/-- **The translated and dilated BPST potentials have energy `8π²`**: for every centre `b` and
every scale `c ≠ 0`, the energy of `x ↦ c A(c (x - b))` on `ℝ⁴` is `8π²`. -/
theorem energy_smul_bpstPotential_smul_sub {c : ℝ} (hc : c ≠ 0) (b : EuclideanSpace ℝ (Fin 4)) :
    (specialUnitary (Fin 2)).energy ⊤ (fun x => c • bpstPotential (c • (x - b))) =
      ENNReal.ofReal (8 * Real.pi ^ 2) := by
  rw [smul_bpstPotential_smul_sub_eq, energy_dilate_of_finrank_eq_four (Ω := ⊤)
    (A := fun y => bpstPotential (y + -(c • b))) finrank_euclideanSpace_fin hc (by simp),
    energy_comp_add_right (Ω := ⊤) (by simp),
    energy_bpstPotential]

/-- **The translated and dilated BPST potentials have characteristic number `8π²`**: for every
centre `b` and every scale `c ≠ 0`, the characteristic number of `x ↦ c A(c (x - b))` on `ℝ⁴` is
`8π²`. -/
theorem characteristicNumber_negInner_smul_bpstPotential_smul_sub {c : ℝ} (hc : c ≠ 0)
    (b : EuclideanSpace ℝ (Fin 4)) :
    (specialUnitary (Fin 2)).characteristicNumber (k := 2) ⊤ (EuclideanSpace.basisFun (Fin 4) ℝ)
      (specialUnitary (Fin 2)).negInner (fun x => c • bpstPotential (c • (x - b))) =
        8 * Real.pi ^ 2 := by
  rw [smul_bpstPotential_smul_sub_eq, characteristicNumber_dilate (Ω := ⊤)
    (A := fun y => bpstPotential (y + -(c • b))) hc (by simp),
    characteristicNumber_comp_add_right (Ω := ⊤) (by simp),
    characteristicNumber_negInner_bpstPotential]

/-! ### Topological non-triviality -/

/-- **The translated and dilated BPST potentials are not topologically trivial**: for every centre
`b` and every scale `c ≠ 0`, no gauge transformation of class `W^{2,2}_loc` puts
`x ↦ c A(c (x - b))` in `\dot H¹(ℝ⁴)`. -/
theorem not_isTopologicallyTrivial_smul_bpstPotential_smul_sub {c : ℝ} (hc : c ≠ 0)
    (b : EuclideanSpace ℝ (Fin 4)) (hA : (specialUnitary (Fin 2)).IsRoughPotential ⊤
      fun x => c • bpstPotential (c • (x - b))) :
    ¬ (RoughConnection.ofPotential.{w} hA).IsTopologicallyTrivial := fun h =>
  (by positivity : 8 * Real.pi ^ 2 ≠ 0) <|
    (characteristicNumber_negInner_smul_bpstPotential_smul_sub hc b).symm.trans
      h.characteristicNumber_negInner_eq_zero

/-- **The BPST potential is not topologically trivial**: no gauge transformation of class
`W^{2,2}_loc` puts it in `\dot H¹(ℝ⁴)`. -/
theorem not_isTopologicallyTrivial_bpstPotential
    (hA : (specialUnitary (Fin 2)).IsRoughPotential ⊤ bpstPotential) :
    ¬ (RoughConnection.ofPotential.{w} hA).IsTopologicallyTrivial := fun h =>
  (by positivity : 8 * Real.pi ^ 2 ≠ 0) <|
    characteristicNumber_negInner_bpstPotential.symm.trans h.characteristicNumber_negInner_eq_zero

end TauCeti.YangMills
