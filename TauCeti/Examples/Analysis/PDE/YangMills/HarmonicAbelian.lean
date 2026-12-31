/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Harmonic.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.Energy
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Abelian harmonic Yang–Mills connections on `ℝ⁴`

Let `X` be an element of the Lie algebra of a compact matrix structure group. Potentials on `ℝ⁴`
with values in the line `ℝ X` behave like potentials with structure group `U(1)`, where `X = i`.

* The potential `A = ½ (x₀ dx₁ - x₁ dx₀) X` has the constant curvature `F = X dx₀ ∧ dx₁`. It is
  harmonic, and its energy is infinite if `X ≠ 0`. So the finite-energy condition is not
  automatic for nontrivial harmonic connections on `ℝ⁴`.
* The potential `A = g(x₀) X dx₁` has the curvature `F = g'(x₀) X dx₀ ∧ dx₁`. For `X ≠ 0` it is
  harmonic exactly when `g'` is constant. So the equation is a condition also for an abelian
  structure group.

## Main results

In the namespace `TauCeti.HarmonicAbelianExample`:

* `isHarmonicYangMills_magneticPotential`, `energy_magneticPotential`: the first example.
* `isHarmonicYangMills_shearPotential_iff`: the second example.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace TauCeti.CompactMatrixStructureGroup
open scoped Distributions ENNReal InnerProductSpace

namespace TauCeti.HarmonicAbelianExample

/-- The coordinate `xᵢ` on `ℝ⁴`. -/
private abbrev coord (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

variable {n : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}

/-- The two-form `X dx₀ ∧ dx₁` on `ℝ⁴`. -/
def planeForm (X : S.NormedLieAlgebra) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra :=
  (coord 0).smulRight ((coord 1).smulRight X) - (coord 1).smulRight ((coord 0).smulRight X)

@[simp]
theorem planeForm_apply (X : S.NormedLieAlgebra) (v w : EuclideanSpace ℝ (Fin 4)) :
    planeForm X v w = (v 0 * w 1 - v 1 * w 0) • X := by
  simp [planeForm, sub_smul, mul_smul]

/-- The size of `X dx₀ ∧ dx₁` is `|X|`. -/
theorem half_bilinearHilbertSchmidtEnergy_planeForm (X : S.NormedLieAlgebra) :
    2⁻¹ * (planeForm X).bilinearHilbertSchmidtEnergy = ‖X‖ ^ 2 := by
  rw [ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ)
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  simp [Fin.sum_univ_four, norm_smul]
  ring

variable {X : S.NormedLieAlgebra}

/-- For a potential with values in `ℝ X`, the pairing of `c X dx₀ ∧ dx₁` with the covariant
derivative of a one-form `b` only involves the components of `b` along `X`. -/
private theorem bilinearHilbertSchmidtInner_planeForm {a b : EuclideanSpace ℝ (Fin 4) →L[ℝ]
      S.NormedLieAlgebra} (ha : ∀ v, ∃ t : ℝ, a v = t • X)
    (D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra) :
    (planeForm X).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv a b D) =
      ⟪X, D (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)⟫_ℝ -
        ⟪X, D (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)⟫_ℝ := by
  have hlie (v w : EuclideanSpace ℝ (Fin 4)) : ⟪X, ⁅a v, b w⁆⟫_ℝ = 0 := by
    obtain ⟨t, ht⟩ := ha v
    have h := S.inner_ad_left X (b w) X
    simp only [LieAlgebra.ad_apply, lie_self, inner_zero_right, neg_zero] at h
    rw [ht, smul_lie, real_inner_smul_right, real_inner_comm, h, mul_zero]
  rw [ContinuousLinearMap.bilinearHilbertSchmidtInner_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ)
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, covariantDerivOfFDeriv_apply, inner_add_right,
    planeForm_apply, real_inner_smul_left, hlie, Fin.sum_univ_four]
  simp
  ring

/-- A potential with values in `ℝ X` and curvature `ψ X dx₀ ∧ dx₁` is harmonic exactly when
`∫ ψ ∂₀⟪X, φ₁⟫ = ∫ ψ ∂₁⟪X, φ₀⟫` for all test one-forms `φ`. -/
private theorem isHarmonicYangMills_iff_of_planeForm
    {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra}
    {ψ : EuclideanSpace ℝ (Fin 4) → ℝ} (hA : ContDiff ℝ 1 A)
    (hAX : ∀ x v, ∃ t : ℝ, A x v = t • X)
    (hF : S.HasCurvatureOn ⊤ A fun x => ψ x • planeForm X) :
    S.IsHarmonicYangMills ⊤ A ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 4))),
          EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra),
        ∫ x, ψ x * (⟪X, fderiv ℝ (φ : EuclideanSpace ℝ (Fin 4) → _) x
              (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)⟫_ℝ -
            ⟪X, fderiv ℝ (φ : EuclideanSpace ℝ (Fin 4) → _) x
              (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)⟫_ℝ) = 0 := by
  rw [isHarmonicYangMills_iff hF, and_iff_right hA.contDiffOn.isRoughPotential]
  refine forall_congr' fun φ => ?_
  rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_testFunction_eq_integral]
  simp only [ContinuousLinearMap.bilinearHilbertSchmidtInner_smul_left,
    bilinearHilbertSchmidtInner_planeForm (hAX _)]

/-- The derivative of a component `⟪X, φ_w⟫` of a one-form. -/
private theorem fderiv_inner_apply
    {φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra}
    (hφ : ContDiff ℝ 1 φ) (x v w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y => ⟪X, φ y w⟫_ℝ) x v = ⟪X, fderiv ℝ φ x v w⟫_ℝ := by
  let L : (EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra) →L[ℝ] ℝ :=
    innerSL ℝ X ∘L ContinuousLinearMap.apply ℝ S.NormedLieAlgebra w
  simpa [L, Function.comp_def] using
    congrArg (· v) (L.fderiv_comp_left (hφ.differentiable one_ne_zero x))

/-- **Constant curvature.** A potential on `ℝ⁴` with values in `ℝ X` and with constant curvature
`c X dx₀ ∧ dx₁` is harmonic. -/
private theorem isHarmonicYangMills_of_const
    {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra} {c : ℝ}
    (hA : ContDiff ℝ 1 A) (hAX : ∀ x v, ∃ t : ℝ, A x v = t • X)
    (hF : S.HasCurvatureOn ⊤ A fun _ => c • planeForm X) : S.IsHarmonicYangMills ⊤ A := by
  refine (isHarmonicYangMills_iff_of_planeForm (ψ := fun _ => c) hA hAX hF).2 fun φ => ?_
  have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  -- Each term is the integral of a derivative of a compactly supported function.
  have hcomp (w : EuclideanSpace ℝ (Fin 4)) : ContDiff ℝ 1 fun y => ⟪X, φ y w⟫_ℝ :=
    (innerSL ℝ X).contDiff.comp (hφ.clm_apply contDiff_const)
  have hsupp (w : EuclideanSpace ℝ (Fin 4)) : HasCompactSupport fun y => ⟪X, φ y w⟫_ℝ :=
    φ.hasCompactSupport.mono fun y hy hφy => hy (by simp [hφy])
  simp only [← fderiv_inner_apply hφ]
  have hint (v w : EuclideanSpace ℝ (Fin 4)) :
      Integrable fun x => fderiv ℝ (fun y => ⟪X, φ y w⟫_ℝ) x v :=
    (((hcomp w).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hsupp w).fderiv_apply (𝕜 := ℝ) v)
  rw [integral_const_mul, integral_sub (hint _ _) (hint _ _),
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (hcomp _) (hsupp _),
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (hcomp _) (hsupp _), sub_zero, mul_zero]

/-! ### The constant curvature `X dx₀ ∧ dx₁` -/

/-- The potential `½ (x₀ dx₁ - x₁ dx₀) X` on `ℝ⁴`. For `G = U(1)` and `X = i` it is the potential of
a constant magnetic field in a plane. -/
def magneticPotential (X : S.NormedLieAlgebra) :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra :=
  fun x => (2⁻¹ : ℝ) • planeForm X x

theorem magneticPotential_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    magneticPotential X x v = (2⁻¹ * (x 0 * v 1 - x 1 * v 0)) • X := by
  simp [magneticPotential, smul_smul]

private theorem contDiff_magneticPotential {k : WithTop ℕ∞} :
    ContDiff ℝ k (magneticPotential X) :=
  (planeForm X).contDiff.const_smul (2⁻¹ : ℝ)

/-- **The curvature of `½ (x₀ dx₁ - x₁ dx₀) X` is `X dx₀ ∧ dx₁`.** -/
theorem hasCurvatureOn_magneticPotential :
    S.HasCurvatureOn ⊤ (magneticPotential X) fun _ => planeForm X := by
  refine contDiff_magneticPotential.contDiffOn.hasCurvatureOn.congr_ae_curvature
    (.of_forall fun x => ?_)
  have hd : fderiv ℝ (magneticPotential X) x = (2⁻¹ : ℝ) • planeForm X :=
    ((planeForm X).hasFDerivAt.const_smul (2⁻¹ : ℝ)).fderiv
  ext1 v; ext1 w
  simp only [curvatureOfFDeriv_apply, hd, magneticPotential_apply, _root_.smul_apply,
    planeForm_apply, smul_lie, lie_smul, lie_self, smul_zero, add_zero, smul_smul, ← sub_smul]
  congr 1
  ring

/-- **A constant abelian curvature is harmonic**: `½ (x₀ dx₁ - x₁ dx₀) X` is a harmonic Yang–Mills
potential on `ℝ⁴`. -/
theorem isHarmonicYangMills_magneticPotential :
    S.IsHarmonicYangMills ⊤ (magneticPotential X) :=
  isHarmonicYangMills_of_const (c := 1) contDiff_magneticPotential
    (fun x v => ⟨_, magneticPotential_apply x v⟩)
    (by simpa only [one_smul] using hasCurvatureOn_magneticPotential)

/-- The harmonic potential `½ (x₀ dx₁ - x₁ dx₀) X` has infinite energy on `ℝ⁴`, for `X ≠ 0`. -/
theorem energy_magneticPotential (hX : X ≠ 0) : S.energy ⊤ (magneticPotential X) = ∞ := by
  rw [hasCurvatureOn_magneticPotential.energy_eq]
  simp only [half_bilinearHilbertSchmidtEnergy_planeForm]
  simp [hX, ENNReal.mul_top]

/-! ### Curvatures that depend on one variable -/

/-- The potential `g(x₀) X dx₁` on `ℝ⁴`. -/
def shearPotential (g : ℝ → ℝ) (X : S.NormedLieAlgebra) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] S.NormedLieAlgebra :=
  g (x 0) • (coord 1).smulRight X

variable {g : ℝ → ℝ}

theorem shearPotential_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    shearPotential g X x v = (g (x 0) * v 1) • X := by
  simp [shearPotential, smul_smul]

private theorem contDiff_shearPotential {k : WithTop ℕ∞} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (shearPotential g X) :=
  (hg.comp (coord 0).contDiff).smul contDiff_const

/-- **The curvature of `g(x₀) X dx₁` is `g'(x₀) X dx₀ ∧ dx₁`.** -/
theorem hasCurvatureOn_shearPotential (hg : ContDiff ℝ 1 g) :
    S.HasCurvatureOn ⊤ (shearPotential g X) fun x => deriv g (x 0) • planeForm X := by
  refine (contDiff_shearPotential hg).contDiffOn.hasCurvatureOn.congr_ae_curvature
    (.of_forall fun x => ?_)
  have hd : fderiv ℝ (shearPotential g X) x =
      (deriv g (x 0) • coord 0).smulRight ((coord 1).smulRight X) := by
    have h : HasFDerivAt (g ∘ coord 0) (deriv g (x 0) • coord 0) x :=
      (hg.differentiable one_ne_zero (x 0)).hasDerivAt.comp_hasFDerivAt x (coord 0).hasFDerivAt
    exact (h.smul_const ((coord 1).smulRight X)).fderiv
  ext1 v; ext1 w
  simp only [curvatureOfFDeriv_apply, hd, shearPotential_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul, planeForm_apply, smul_lie,
    lie_smul, lie_self, smul_zero, add_zero, smul_smul, ← sub_smul]
  congr 1
  ring

/-- If `g(x₀) X dx₁` is harmonic, then the weak derivative of `g'(x₀)` in the direction `x₀`
vanishes. -/
private theorem hasWeakLineDerivOn_of_isHarmonicYangMills (hg : ContDiff ℝ 1 g) (hX : X ≠ 0)
    (h : S.IsHarmonicYangMills ⊤ (shearPotential g X)) :
    HasWeakLineDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 4))) (fun x => deriv g (x 0)) 0
      (EuclideanSpace.single 0 1) := by
  rw [isHarmonicYangMills_iff_of_planeForm (contDiff_shearPotential hg)
    (fun x v => ⟨_, shearPotential_apply x v⟩) (hasCurvatureOn_shearPotential hg)] at h
  have hψ : Continuous fun x : EuclideanSpace ℝ (Fin 4) => deriv g (x 0) :=
    (hg.continuous_deriv le_rfl).comp (coord 0).continuous
  refine (hasWeakLineDerivOn_iff (hψ.locallyIntegrable.locallyIntegrableOn _)
    (locallyIntegrable_zero.locallyIntegrableOn _)).2 fun η hη hηc _ => ?_
  -- Test the equation with the one-form `η X dx₁`.
  have hφd (x : EuclideanSpace ℝ (Fin 4)) :
      fderiv ℝ (fun y => η y • (coord 1).smulRight X) x =
        (fderiv ℝ η x).smulRight ((coord 1).smulRight X) := by
    have hd := (hη.differentiable (by simp) x).hasFDerivAt
    exact (hd.smul_const ((coord 1).smulRight X)).fderiv
  have h0 := h ⟨fun x => η x • (coord 1).smulRight X, hη.smul contDiff_const,
    hηc.smul_right, subset_univ _⟩
  simp only [TestFunction.coe_mk, hφd, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    PiLp.proj_apply, inner_smul_right, real_inner_self_eq_norm_sq] at h0
  have h1 : (∫ x : EuclideanSpace ℝ (Fin 4), fderiv ℝ η x (EuclideanSpace.single 0 1) *
      deriv g (x 0)) * ‖X‖ ^ 2 = 0 := by
    rw [← h0, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp
    ring
  have hlin (x) : lineDeriv ℝ η x (EuclideanSpace.single 0 1) =
      fderiv ℝ η x (EuclideanSpace.single 0 1) :=
    (hη.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa [hlin, hX] using h1

/-- **A nonconstant abelian curvature that depends on one variable is not harmonic.** For `X ≠ 0`
and `g` of class `C¹`, the potential `g(x₀) X dx₁`, whose curvature is `g'(x₀) X dx₀ ∧ dx₁`, is
harmonic exactly when `g'` is constant. -/
theorem isHarmonicYangMills_shearPotential_iff (hg : ContDiff ℝ 1 g) (hX : X ≠ 0) :
    S.IsHarmonicYangMills ⊤ (shearPotential g X) ↔ ∃ c, ∀ s, deriv g s = c := by
  constructor
  · intro h
    have hψ : Continuous fun x : EuclideanSpace ℝ (Fin 4) => deriv g (x 0) :=
      (hg.continuous_deriv le_rfl).comp (coord 0).continuous
    have hψi := hψ.locallyIntegrable.locallyIntegrableOn (μ := volume)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _)
    -- All the weak derivatives of `g'(x₀)` vanish, so it is constant.
    have hweak : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 4)))
        (fun x => deriv g (x 0)) 0 := by
      refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.hasWeakFDerivOn_of_forall hψi fun i => ?_
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Pi.zero_apply,
        _root_.zero_apply]
      rcases eq_or_ne i 0 with rfl | hi
      · exact hasWeakLineDerivOn_of_isHarmonicYangMills hg hX h
      · refine hasWeakLineDerivOn_of_hasLineDerivAt hψi
          (locallyIntegrable_zero.locallyIntegrableOn _) fun x _ => ?_
        simp only [HasLineDerivAt, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          ite_eq_right hi.symm, smul_zero, add_zero]
        exact hasDerivAt_const _ _
    obtain ⟨c, hc⟩ := hweak.exists_ae_eq_const isPreconnected_univ
    rw [Measure.restrict_coe_opens_top] at hc
    have hall := (hψ.ae_eq_iff_eq volume continuous_const).1 hc
    exact ⟨c, fun s => by simpa using congrFun hall (EuclideanSpace.single 0 s)⟩
  · rintro ⟨c, hc⟩
    exact isHarmonicYangMills_of_const (c := c) (contDiff_shearPotential hg)
      (fun x v => ⟨_, shearPotential_apply x v⟩)
      (by simpa only [hc] using hasCurvatureOn_shearPotential hg)

end TauCeti.HarmonicAbelianExample
