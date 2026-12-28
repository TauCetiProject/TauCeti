/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
public import TauCeti.Geometry.Calibrated.Basic
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Mass of smooth singular chains

The mass of a smooth simplex is its parametric Riemannian area. It integrates the norm
determinant of the differential on the standard simplex and therefore counts multiplicity.
The mass of a chain weights the mass of each simplex by the absolute value of its coefficient.

The Jacobian form of the linear calibration inequality
(`ContinuousAlternatingMap.le_opNorm_mul_normDet`) bounds the absolute integral of a form of comass
at most one by the mass of the chain. This applies to rank-deficient parametrizations and in
degree zero.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Simplicial Topology

namespace TauCeti

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {p : ℕ} {n : ℕ∞ω}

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
  rw [(convex_fullSimplex p).restrict_eq_restrict_interior volume]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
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
  let V := EuclideanSpace ℝ (Fin p)
  classical
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  have hsection (v : V) :
      ContinuousOn (fun x : V ↦ TotalSpace.mk' E (σ.extension x)
        (mfderivWithin 𝓘(ℝ, V) I σ.extension (fullSimplex p) x v)) (fullSimplex p) := by
    have hc := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := v)))
    exact (σ.contMDiffOn_extension.continuousOn_tangentMapWithin (by simp)
      (fun x hx ↦ uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
        (uniqueDiffOn_fullSimplex p x hx))).comp hc.continuousOn (fun _ hx ↦ hx)
  have hgram : ContinuousOn (fun x : V ↦ Matrix.gram ℝ (fun i ↦
      mfderivWithin 𝓘(ℝ, V) I σ.extension (fullSimplex p) x (b i))) (fullSimplex p) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      simpa only [Matrix.gram_apply] using (hsection (b i)).inner_bundle (hsection (b j))
  refine (Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn hgram)).congr fun x _ ↦ ?_
  let D : EuclideanSpace ℝ (Fin p) →L[ℝ] TangentSpace I (σ.extension x) :=
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension (fullSimplex p) x
  have h := D.toLinearMap.normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  calc
    _ = D.toLinearMap.normDet := rfl
    _ = Real.sqrt (Matrix.gram ℝ (D.toLinearMap ∘ b)).det :=
      (Real.sqrt_sq D.toLinearMap.normDet_nonneg).symm.trans (congrArg Real.sqrt h)
    _ = _ := rfl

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
  have hJ := σ.continuousOn_normDet_mfderivWithin_extension g
  have hi := hJ.integrableOn_compact (μ := volume) (isCompact_fullSimplex p)
  have hnonneg : ∀ᵐ x ∂volume.restrict (fullSimplex p),
      0 ≤ LinearMap.normDet (U := EuclideanSpace ℝ (Fin p))
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension
          (fullSimplex p) x).toLinearMap :=
    ae_of_all _ fun _ ↦ LinearMap.normDet_nonneg _
  rw [mass_eq_parametricAreaOn,
    g.parametricAreaOn_eq_lintegral (EuclideanSpace.basisFun (Fin p) ℝ),
    integral_eq_lintegral_of_nonneg_ae hnonneg hi.1]
  refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
  rw [(convex_fullSimplex p).restrict_eq_restrict_interior volume]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  let : DecidableEq (Fin p) := Classical.decEq _
  rw [riemannianJacobian_eq_normDet, mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]

/-- A point simplex has mass one in every metric. -/
@[simp]
theorem mass_zero_dim (σ : SmoothSimplex I M 0) : σ.mass g = 1 := by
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
theorem mass_const (x : M) :
    (ofContMDiff (g := fun _ : EuclideanSpace ℝ (Fin (p + 1)) ↦ x) contMDiff_const).mass g = 0 := by
  rw [mass_eq_parametricAreaOn_of_eqOn _ g (f := fun _ ↦ x) (fun y ↦
    (toContinuousMap_ofContMDiff_apply contMDiff_const y).symm)]
  simp [parametricAreaOn_const]

variable [FiniteDimensional ℝ E]

/-- The absolute integral of a real form of comass at most one along a smooth simplex is
bounded by the mass. Only the comass bound along the simplex is required. -/
theorem abs_integral_le_mass_of_opNorm_le_one {φ : RoughForm I M ℝ p}
    (hφ : ∀ x : fullSimplex p,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      ‖φ (σ.toContinuousMap x)‖ ≤ 1) :
    |σ.integral φ| ≤ σ.mass g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [mass_eq_integral_normDet, integral_def, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((σ.continuousOn_normDet_mfderivWithin_extension g).integrableOn_compact
      (isCompact_fullSimplex p)) ?_
  filter_upwards [ae_restrict_mem (isClosed_fullSimplex p).measurableSet] with x hx
  let L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] TangentSpace I (σ.extension x) :=
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension (fullSimplex p) x).toLinearMap
  have heval := mpullbackWithin_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (I' := I)
    σ.extension (fullSimplex p) φ x (fun i ↦ EuclideanSpace.single i (1 : ℝ))
  have h := (φ (σ.extension x)).le_opNorm_mul_normDet L (EuclideanSpace.basisFun (Fin p) ℝ)
  have hle : ‖mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) I σ.extension
      (fullSimplex p) φ x (fun i ↦ EuclideanSpace.single i 1)‖ ≤
      ‖φ (σ.extension x)‖ * L.normDet := by
    calc
      _ = ‖φ (σ.extension x) (fun i ↦ L (EuclideanSpace.single i 1))‖ :=
        congrArg norm heval
      _ ≤ _ := by simpa only [Function.comp_def, EuclideanSpace.basisFun_apply] using h
  refine hle.trans ?_
  have hbound : ‖φ (σ.extension x)‖ ≤ 1 := by
    rw [σ.extension_coe ⟨x, hx⟩]
    exact hφ ⟨x, hx⟩
  exact mul_le_of_le_one_left L.normDet_nonneg hbound

end SmoothSimplex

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
  simp only [smoothChainMass_eq_sum, Finsupp.sum, Finsupp.support_neg, neg_apply, norm_neg]

/-- Chain mass is subadditive. Repeated simplices can cancel when the chains are added. -/
theorem smoothChainMass_add_le {R : Type*} [SeminormedAddCommGroup R]
    (c d : SmoothSimplex I M p →₀ R) :
    smoothChainMass g (c + d) ≤ smoothChainMass g c + smoothChainMass g d := by
  classical
  rw [smoothChainMass_eq_sum, smoothChainMass_eq_sum, smoothChainMass_eq_sum,
    Finsupp.sum_of_support_subset _ Finsupp.support_add _ (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ by simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (σ.mass_nonneg g)

variable [FiniteDimensional ℝ E]

/-- The absolute integral of a real form of comass at most one over a finite smooth chain is at
most the mass of the chain. -/
theorem abs_chainIntegral_le_smoothChainMass_of_opNorm_le_one
    {R : Type*} [SeminormedRing R] [Module R ℝ] [IsBoundedSMul R ℝ]
    (c : SmoothSimplex I M p →₀ R) {φ : RoughForm I M ℝ p}
    (hφ : ∀ x, letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      ‖φ x‖ ≤ 1) :
    |chainIntegral c φ| ≤ smoothChainMass g c := by
  rw [chainIntegral_eq_sum, smoothChainMass_eq_sum, ← Real.norm_eq_abs]
  simp only [Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Real.norm_eq_abs]
  exact σ.abs_integral_le_mass_of_opNorm_le_one g (fun x ↦ hφ (σ.toContinuousMap x))

/-- The absolute integral of a calibration over a chain in the canonical smooth singular complex
is bounded by the mass of its simplex coefficient sum. -/
theorem IsCalibration.abs_integrationCochain_le_smoothChainMass
    {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    {R : Type} [SeminormedRing R] [Module R ℝ] [IsBoundedSMul R ℝ]
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N → Type _)}
    {φ : RoughForm I N ℝ p} (hφ : IsCalibration g φ)
    (c : ((smoothSingularSubcomplex I N : SSet).chainComplex (ModuleCat.of R R)).X p) :
    abs ((integrationCochain φ).hom c) ≤
      smoothChainMass g ((smoothSingularSubcomplex I N : SSet).chainsLinearEquivFinsupp R p c) := by
  rw [integrationCochain_apply]
  exact abs_chainIntegral_le_smoothChainMass_of_opNorm_le_one g _ hφ.opNorm_le_one

end TauCeti
