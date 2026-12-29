/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import TauCeti.Analysis.Convex.Measure
import TauCeti.Data.Finsupp.Order
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Mass of smooth singular chains

The mass of a smooth simplex is its parametric Riemannian area. It integrates the norm
determinant of the differential on the standard simplex and therefore counts multiplicity.
The mass of a chain weights the mass of each simplex by the absolute value of its coefficient.

The Jacobian form of the linear calibration inequality
(`ContinuousAlternatingMap.le_opNorm_mul_normDet`) bounds the norm of the integral of a form of
comass at most one by the mass of the chain. This applies to rank-deficient parametrizations and
in degree zero.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Simplicial Topology

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {p : ℕ} {n : ℕ∞ω}

namespace TauCeti

namespace SmoothSimplex

variable (σ : SmoothSimplex I M p)
variable (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))

/-- The mass of a smooth simplex in the metric `g` is the real parametric area on the standard
simplex, with the Jacobian counted at every parameter point. -/
def mass : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  (parametricAreaOn I σ.extension (fullSimplex p)).toReal

/-- The mass is the real parametric area of the extension on the standard simplex. -/
theorem mass_eq_parametricAreaOn :
    σ.mass g =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       (parametricAreaOn I σ.extension (fullSimplex p)).toReal) :=
  (rfl)

/-- The mass can be computed using any ambient map that agrees with the simplex on its
parameter domain. -/
theorem mass_eq_parametricAreaOn_of_eqOn {f : EuclideanSpace ℝ (Fin p) → M}
    (hf : ∀ x : fullSimplex p, f x = σ.toContinuousMap x) :
    σ.mass g =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       (parametricAreaOn I f (fullSimplex p)).toReal) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [mass_eq_parametricAreaOn]
  refine congrArg ENNReal.toReal (parametricAreaOn_congr_ae ?_)
  filter_upwards [(convex_fullSimplex p).ae_restrict_mem_interior volume] with x hx
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (σ.extension_coe ⟨y, hy⟩).trans (hf ⟨y, hy⟩).symm

/-- The mass of a simplex is nonnegative. -/
theorem mass_nonneg : 0 ≤ σ.mass g := ENNReal.toReal_nonneg

/-- The differential's norm determinant is continuous within the standard simplex, including
at its faces. -/
theorem continuousOn_normDet_mfderivWithin_extension :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ContinuousOn (fun x ↦ LinearMap.normDet (U := EuclideanSpace ℝ (Fin p))
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension
        (fullSimplex p) x).toLinearMap) (fullSimplex p) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact (σ.contMDiffOn_extension.of_le (by simp : 1 ≤ ∞)).continuousOn_normDet_mfderivWithin
    (uniqueDiffOn_fullSimplex p)

/-- The extended parametric area of a smooth simplex is recovered from the integral of the
within-simplex norm determinant. -/
private theorem parametricAreaOn_eq_ofReal_integral_normDet :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    parametricAreaOn I σ.extension (fullSimplex p) =
      ENNReal.ofReal (∫ x in fullSimplex p,
        LinearMap.normDet (U := EuclideanSpace ℝ (Fin p))
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension
            (fullSimplex p) x).toLinearMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hi := (σ.continuousOn_normDet_mfderivWithin_extension g).integrableOn_compact
    (μ := volume) (isCompact_fullSimplex p)
  rw [g.parametricAreaOn_eq_lintegral (EuclideanSpace.basisFun (Fin p) ℝ),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ LinearMap.normDet_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [(convex_fullSimplex p).ae_restrict_mem_interior volume] with x hx
  let : DecidableEq (Fin p) := Classical.decEq _
  rw [riemannianJacobian_eq_normDet, mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]

/-- The mass is the integral of the norm determinant of the differential within the standard
simplex. The boundary has measure zero, so the ordinary differential in parametric area can be
replaced by the within-simplex differential. -/
theorem mass_eq_integral_normDet :
    σ.mass g =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       ∫ x in fullSimplex p,
         LinearMap.normDet (U := EuclideanSpace ℝ (Fin p))
           (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension
             (fullSimplex p) x).toLinearMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [mass_eq_parametricAreaOn, parametricAreaOn_eq_ofReal_integral_normDet σ g]
  apply ENNReal.toReal_ofReal
  exact integral_nonneg fun _ ↦ LinearMap.normDet_nonneg (U := EuclideanSpace ℝ (Fin p)) _

/-- The simplex mass recovers the finite extended parametric area. -/
theorem ofReal_mass_eq_parametricAreaOn :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ENNReal.ofReal (σ.mass g) = parametricAreaOn I σ.extension (fullSimplex p) := by
  rw [mass_eq_integral_normDet, parametricAreaOn_eq_ofReal_integral_normDet σ g]

/-- A point simplex has mass one in every metric. -/
@[simp]
theorem mass_zero_dim (σ : SmoothSimplex I M 0)
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) : σ.mass g = 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [mass_eq_integral_normDet]
  refine (setIntegral_congr_fun (isClosed_fullSimplex 0).measurableSet
    (g := fun _ ↦ 1) ?_).trans ?_
  · intro x _
    let D : EuclideanSpace ℝ (Fin 0) →L[ℝ] TangentSpace I (σ.extension x) :=
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I σ.extension (fullSimplex 0) x
    exact D.toLinearMap.normDet_of_subsingleton
  · simp only [setIntegral_const, volume_real_fullSimplex_zero, one_smul]

/-- A simplex with rank-deficient differential throughout the standard simplex has mass zero. -/
theorem mass_eq_zero_of_not_injective_mfderivWithin
    (h : ∀ x ∈ fullSimplex p, ¬ Function.Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension (fullSimplex p) x)) :
    σ.mass g = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [mass_eq_integral_normDet]
  refine (setIntegral_congr_fun (isClosed_fullSimplex p).measurableSet
    (g := fun _ ↦ 0) fun x hx ↦ ?_).trans (MeasureTheory.integral_zero _ _)
  exact ((LinearMap.normDet_eq_zero_tfae _).out 1 6).mpr (h x hx)

/-- A constant simplex in positive degree has mass zero. -/
@[simp]
theorem mass_const {g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)} (x : M) :
    (const (I := I) (p := p + 1) x).mass g = 0 := by
  rw [mass_eq_parametricAreaOn_of_eqOn _ g (f := fun _ ↦ x)
    (fun y ↦ (toContinuousMap_const_apply x y).symm)]
  simp [parametricAreaOn_const]

/-- The norm of the integral of a form of comass at most one along a smooth simplex is
bounded by the mass. Only the comass bound along the simplex is required. -/
theorem norm_integral_le_mass_of_opNorm_le_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F p}
    (hφ : ∀ x : fullSimplex p,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      ‖φ (σ.toContinuousMap x)‖ ≤ 1) :
    ‖σ.integral φ‖ ≤ σ.mass g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [mass_eq_integral_normDet, integral_def]
  refine norm_integral_le_of_norm_le
    ((σ.continuousOn_normDet_mfderivWithin_extension g).integrableOn_compact
      (isCompact_fullSimplex p)) ?_
  filter_upwards [ae_restrict_mem (isClosed_fullSimplex p).measurableSet] with x hx
  let L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] TangentSpace I (σ.extension x) :=
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension (fullSimplex p) x).toLinearMap
  have heval := mpullbackWithin_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (I' := I)
    σ.extension (fullSimplex p) φ x (fun i ↦ EuclideanSpace.single i (1 : ℝ))
  let form := φ (σ.extension x)
  let restrictedForm := form.compContinuousLinearMap L.range.subtypeL
  have hbound : ‖φ (σ.extension x)‖ ≤ 1 := by
    rw [σ.extension_coe ⟨x, hx⟩]
    exact hφ ⟨x, hx⟩
  have hnorm : ‖restrictedForm‖ ≤ 1 := calc
    _ ≤ ‖form‖ * ‖L.range.subtypeL‖ ^ Fintype.card (Fin p) :=
      form.norm_compContinuousLinearMap_le _
    _ ≤ ‖form‖ := mul_le_of_le_one_right (norm_nonneg form)
      (pow_le_one₀ (norm_nonneg L.range.subtypeL) L.range.norm_subtypeL_le)
    _ ≤ 1 := hbound
  calc
    _ = ‖restrictedForm (L.rangeRestrict ∘ EuclideanSpace.basisFun (Fin p) ℝ)‖ := by
      simp only [heval, restrictedForm, form,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        Submodule.subtypeL_apply, EuclideanSpace.basisFun_apply]
      rfl
    _ ≤ ‖restrictedForm‖ * L.normDet := by
      simpa only [LinearMap.rangeRestrict, LinearMap.normDet_codRestrict] using
        restrictedForm.le_opNorm_mul_normDet L.rangeRestrict (EuclideanSpace.basisFun (Fin p) ℝ)
    _ ≤ L.normDet := mul_le_of_le_one_left L.normDet_nonneg hnorm

end SmoothSimplex

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))

/-- The mass of a finite smooth chain weights simplex masses by the norms of the coefficients.
This applies to both integral and real chains. -/
def smoothChainMass {R : Type*} [SeminormedAddCommGroup R] (c : SmoothSimplex I M p →₀ R) : ℝ :=
  c.sum fun σ a ↦ ‖a‖ * σ.mass g

/-- The mass is a sum over the support, with each simplex weighted by the norm of its
coefficient. -/
theorem smoothChainMass_eq_sum {R : Type*} [SeminormedAddCommGroup R]
    (c : SmoothSimplex I M p →₀ R) :
    smoothChainMass g c = c.sum (fun σ a ↦ ‖a‖ * σ.mass g) :=
  (rfl)

/-- Chain mass is nonnegative. -/
theorem smoothChainMass_nonneg {R : Type*} [SeminormedAddCommGroup R]
    (c : SmoothSimplex I M p →₀ R) : 0 ≤ smoothChainMass g c :=
  Finset.sum_nonneg fun σ _ ↦ mul_nonneg (norm_nonneg _) (σ.mass_nonneg g)

/-- The zero chain has zero mass. -/
@[simp]
theorem smoothChainMass_zero {R : Type*} [SeminormedAddCommGroup R] :
    smoothChainMass g (0 : SmoothSimplex I M p →₀ R) = 0 := by
  simp [smoothChainMass_eq_sum]

/-- The mass of a chain with one simplex is the coefficient norm times the simplex mass. -/
@[simp]
theorem smoothChainMass_single {R : Type*} [SeminormedAddCommGroup R]
    (σ : SmoothSimplex I M p) (a : R) :
    smoothChainMass g (Finsupp.single σ a) = ‖a‖ * σ.mass g := by
  rw [smoothChainMass_eq_sum, Finsupp.sum_single_index (by simp)]

/-- Reversing all the coefficients preserves chain mass. -/
@[simp]
theorem smoothChainMass_neg {R : Type*} [SeminormedAddCommGroup R]
    (c : SmoothSimplex I M p →₀ R) : smoothChainMass g (-c) = smoothChainMass g c := by
  rw [smoothChainMass_eq_sum, smoothChainMass_eq_sum, Finsupp.sum_neg_index (by simp)]
  simp only [norm_neg]

/-- Scaling a chain by a scalar with a multiplicative action on coefficient norms scales its
mass by the scalar norm. -/
@[simp↓]
theorem smoothChainMass_smul {S R : Type*} [Norm S] [SeminormedAddCommGroup R]
    [SMulZeroClass S R] [NormSMulClass S R] (a : S) (c : SmoothSimplex I M p →₀ R) :
    smoothChainMass g (a • c) = ‖a‖ * smoothChainMass g c := by
  rw [smoothChainMass_eq_sum, smoothChainMass_eq_sum, Finsupp.sum_smul_index']
  · simp only [norm_smul, mul_assoc, Finsupp.mul_sum]
  · intro σ
    rw [norm_zero, zero_mul]

/-- Chain mass is subadditive. Repeated simplices can cancel when the chains are added. -/
theorem smoothChainMass_add_le {R : Type*} [SeminormedAddCommGroup R]
    (c d : SmoothSimplex I M p →₀ R) :
    smoothChainMass g (c + d) ≤ smoothChainMass g c + smoothChainMass g d := by
  unfold smoothChainMass
  refine Finsupp.sum_add_index_le (fun _ ↦ by simp) fun σ a b ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (σ.mass_nonneg g)

/-- The norm of the integral over a finite smooth chain is at most its mass if the form has
comass at most one along every simplex in the chain's support. -/
theorem norm_chainIntegral_le_smoothChainMass_of_opNorm_le_one
    {R F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedRing R] [Module R F] [IsBoundedSMul R F]
    (c : SmoothSimplex I M p →₀ R) {φ : RoughForm I M F p}
    (hφ : ∀ σ ∈ c.support, ∀ x : fullSimplex p,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      ‖φ (σ.toContinuousMap x)‖ ≤ 1) :
    ‖chainIntegral c φ‖ ≤ smoothChainMass g c := by
  rw [chainIntegral_eq_sum, smoothChainMass_eq_sum]
  simp only [Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ hσ ↦ ?_)
  refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact σ.norm_integral_le_mass_of_opNorm_le_one g (hφ σ hσ)

end Bundle.ContMDiffRiemannianMetric
