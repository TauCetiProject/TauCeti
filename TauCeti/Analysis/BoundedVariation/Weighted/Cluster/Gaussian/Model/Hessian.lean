/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Diffeomorph
public import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.EuclideanSpace
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The Hessian of the Gaussian model profile

At the mass vector `Ψ(x)` of the translated model cluster, the gradient of the profile in the
sum-zero space is `x / √2` and its Hessian is minus the inverse of the interface operator.
These identities relate the curvature of the model profile to the individual interface areas.

The first moments of the cells give a variational proof. The sum of the integrals of
`z_i` over the respective cells `i` is `√2 I_m(Ψ(x))` by the translation derivative of `Ψ`.
Almost every `z` belongs to the cell maximizing `z_i - x_i`. This gives a supporting
plane of slope `x / √2`. Smoothness follows from the same derivative formula, and the
derivative of the inverse measure map gives the Hessian.

## References

* E. Milman and J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Proposition 2.4 and equations (1.3)–(1.4).
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

/-! ### The diagonal of the derivative of the measure map -/

private theorem fderiv_modelMeasureMap_single (x : simplexTangent (Fin q)) (i : Fin q) :
    fderiv ℝ (modelMeasureMap q) x
        ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)) i =
      -(√2)⁻¹ * ∑ j ∈ Finset.univ.erase i, (modelInterfaceArea q i j x).toReal := by
  let w := (simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)
  rw [fderiv_modelMeasureMap_apply, Finset.mul_sum]
  rw [← Finset.sum_erase (a := i) (f := fun j => ⟪w, modelInterfaceNormal i j⟫ *
    (modelInterfaceArea q i j x).toReal) Finset.univ (by simp)]
  dsimp only [w]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    EuclideanSpace.inner_single_left, modelInterfaceNormal_apply]
  simp [Ne.symm (Finset.mem_erase.mp hj).1]

private theorem sum_fderiv_modelMeasureMap_single (x : simplexTangent (Fin q)) :
    ∑ i, fderiv ℝ (modelMeasureMap q) x
        ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)) i =
      -√2 * modelProfile q (modelMeasureMap q x) := by
  simp_rw [fderiv_modelMeasureMap_single]
  rw [← Finset.mul_sum, Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _
    (fun i j => by rw [modelInterfaceArea_comm]), modelProfile_modelMeasureMap, two_nsmul]
  field_simp
  ring_nf
  simp [Real.sq_sqrt]

/-- The model perimeter is smooth as a function of the apex of the cluster. -/
theorem contDiff_modelProfile_modelMeasureMap (q : ℕ) :
    ContDiff ℝ ∞ (fun x => modelProfile q (modelMeasureMap q x)) := by
  have h : ContDiff ℝ ∞ (fun x => ∑ i, fderiv ℝ (modelMeasureMap q) x
      ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)) i) := by
    refine ContDiff.sum fun i _ => ?_
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).contDiff.comp
      (((contDiff_modelMeasureMap q).fderiv_right (by simp)).clm_apply contDiff_const)
  simp_rw [sum_fderiv_modelMeasureMap_single] at h
  simpa [← mul_assoc] using h.const_smul (-√2)⁻¹

/-- The Gaussian model profile is smooth on the relative interior of the simplex. -/
theorem contDiffOn_modelProfile (q : ℕ) :
    ContDiffOn ℝ ∞ (modelProfile q) {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
  refine ((contDiff_modelProfile_modelMeasureMap q).comp_contDiffOn
    (contDiffOn_invFun_modelMeasureMap q)).congr fun v hv => ?_
  simp only [Function.comp_apply, modelMeasureMap_invFun hv.1 hv.2]

/-! ### Supporting planes -/

private theorem integrable_coordinate_sub_mul (x : simplexTangent (Fin q)) (i : Fin q) :
    Integrable fun z : simplexTangent (Fin q) =>
      (z.val i - x.val i) * Real.exp (-gaussianWeight _ z) := by
  have h := integrable_inner_mul_exp_neg_gaussianWeight
    ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1))
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
  simp_rw [sub_mul]
  exact h.sub (integrable_exp_neg_gaussianWeight.const_mul (x.val i))

private theorem sum_integral_translatedModelCell (x y : simplexTangent (Fin q)) :
    ∑ i, ∫ z in translatedModelCell y i,
        (z.val i - x.val i) * Real.exp (-gaussianWeight _ z) =
      √2 * modelProfile q (modelMeasureMap q y) - ⟪x.val, modelMeasureMap q y⟫ := by
  have hsum := congrArg Neg.neg (sum_fderiv_modelMeasureMap_single y)
  rw [neg_mul, neg_neg, ← Finset.sum_neg_distrib] at hsum
  rw [← hsum, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := (simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)
  have heq (z : simplexTangent (Fin q)) : ⟪z, w⟫ = z.val i := by
    simp only [w, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hm : modelMeasureMap q y i =
      ∫ z in translatedModelCell y i, Real.exp (-gaussianWeight _ z) := by
    rw [modelMeasureMap_apply, ← measureReal_def, ← withDensity_exp_neg_gaussianWeight]
    exact MeasureTheory.measureReal_withDensity_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (isOpen_translatedModelCell y i).measurableSet.nullMeasurableSet
      continuous_exp_neg_gaussianWeight.aemeasurable
  rw [← integral_inner_mul_exp_neg_gaussianWeight_translatedModelCell, hm]
  simp_rw [← heq, sub_mul]
  rw [integral_sub (integrable_inner_mul_exp_neg_gaussianWeight w).integrableOn
    (integrable_exp_neg_gaussianWeight.const_mul _).integrableOn, integral_const_mul]
  simp only [w, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, RCLike.inner_apply, mul_comm]

private theorem sum_indicator_translatedModelCell {x z : simplexTangent (Fin q)}
    {i : Fin q} (hi : z ∈ translatedModelCell x i)
    (f : Fin q → simplexTangent (Fin q) → ℝ) :
    ∑ j, (translatedModelCell x j).indicator (f j) z = f i z := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), indicator_of_mem hi]
  intro j _ hji
  have hq : 2 ≤ q := by omega
  have hd := (modelCluster hq x).pairwise_disjoint hji.symm
  simp only [modelCluster_cell] at hd
  exact indicator_of_notMem (disjoint_left.mp hd hi) _

/-- The affine functional of slope `x / √2` through the profile at `Ψ(x)` dominates it at
every other model mass vector. -/
theorem modelProfile_modelMeasureMap_sub_le (x y : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q y) - modelProfile q (modelMeasureMap q x) ≤
      (√2)⁻¹ * ⟪x.val, modelMeasureMap q y - modelMeasureMap q x⟫ := by
  by_cases hq : q ≤ 1
  · have := subsingleton_simplexTangent (ι := Fin q) (by simpa)
    simp [Subsingleton.elim x y]
  have hq2 : 2 ≤ q := by omega
  let f (i : Fin q) (z : simplexTangent (Fin q)) :=
    (z.val i - x.val i) * Real.exp (-gaussianWeight _ z)
  let g (a : simplexTangent (Fin q)) (i : Fin q) := (translatedModelCell a i).indicator (f i)
  have hint (a : simplexTangent (Fin q)) (i : Fin q) : Integrable (g a i) :=
    (integrable_coordinate_sub_mul x i).indicator (isOpen_translatedModelCell a i).measurableSet
  have heq (a : simplexTangent (Fin q)) :
      ∫ z, ∑ i, g a i z =
        √2 * modelProfile q (modelMeasureMap q a) - ⟪x.val, modelMeasureMap q a⟫ := by
    rw [integral_finsetSum _ (fun i _ => hint a i), ← sum_integral_translatedModelCell]
    exact Finset.sum_congr rfl fun i _ =>
      integral_indicator (isOpen_translatedModelCell a i).measurableSet
  have hmem (a : simplexTangent (Fin q)) : ∀ᵐ z ∂volume, ∃ i, z ∈ translatedModelCell a i := by
    have h := mem_ae_iff.mpr (modelCluster hq2 a).volume_compl_iUnion
    filter_upwards [h] with z hz
    simpa only [mem_iUnion, modelCluster_cell] using hz
  have hle : ∫ z, ∑ i, g y i z ≤ ∫ z, ∑ i, g x i z := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hint y i)
      (integrable_finsetSum _ fun i _ => hint x i) ?_
    filter_upwards [hmem x, hmem y] with z hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    dsimp only [g]
    rw [sum_indicator_translatedModelCell hj, sum_indicator_translatedModelCell hi]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    obtain rfl | hji := eq_or_ne j i
    · exact le_rfl
    exact ((mem_modelCell.mp (mem_translatedModelCell.mp hi)) j hji).le
  rw [heq, heq] at hle
  rw [inner_sub_right, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < √2)]
  linarith

/-! ### Differentiation along the simplex -/

private theorem eventually_mem_openSimplex (v : EuclideanSpace ℝ (Fin q))
    (u : simplexTangent (Fin q)) (hu : ∀ i, 0 < (v + u.val) i) (hv : ∑ i, v i = 1) :
    ∀ᶠ w : simplexTangent (Fin q) in 𝓝 u, (∀ i, 0 < (v + w.val) i) ∧
      ∑ i, (v + w.val) i = 1 := by
  have hp : ∀ᶠ w : simplexTangent (Fin q) in 𝓝 u, ∀ i, 0 < (v + w.val) i :=
    eventually_all.2 fun i =>
      (show Continuous fun w : simplexTangent (Fin q) => (v + w.val) i by
        fun_prop).continuousAt.eventually_const_lt (hu i)
  filter_upwards [hp] with w hw
  exact ⟨hw, by simp [Finset.sum_add_distrib, hv, mem_simplexTangent.mp w.property]⟩

/-- In affine coordinates on the simplex the gradient at the mass vector `Ψ(x)` is `x / √2`.
The origin of the coordinates may be any `v` in the affine hull. -/
theorem hasFDerivAt_modelProfile_add {v : EuclideanSpace ℝ (Fin q)}
    {u x : simplexTangent (Fin q)} (hx : v + u.val = modelMeasureMap q x) :
    HasFDerivAt (fun w : simplexTangent (Fin q) => modelProfile q (v + w.val))
      ((√2)⁻¹ • innerSL ℝ x) u := by
  obtain rfl | hq := q.eq_zero_or_pos
  · exact (hasFDerivAt_of_subsingleton _ _).congr_fderiv (Subsingleton.elim _ _)
  let T (w : simplexTangent (Fin q)) := v + w.val
  let S := {a : EuclideanSpace ℝ (Fin q) | (∀ i, 0 < a i) ∧ ∑ i, a i = 1}
  have hv : ∑ i, v i = 1 := by
    have h := sum_modelMeasureMap hq x
    rw [← hx] at h
    simpa [Finset.sum_add_distrib, mem_simplexTangent.mp u.property] using h
  have hm : ∀ᶠ w in 𝓝 u, T w ∈ S :=
    eventually_mem_openSimplex v u (by rw [hx]; exact modelMeasureMap_pos x) hv
  have hd : DifferentiableAt ℝ (modelProfile q ∘ T) u := by
    have hT : Differentiable ℝ T := (differentiable_const v).add
      (simplexTangent (Fin q)).subtypeL.differentiable
    exact (((contDiffOn_modelProfile q).differentiableOn (by simp) _
      hm.self_of_nhds).comp u (hT u).differentiableWithinAt
        (mapsTo_preimage T S)).differentiableAt hm
  let L : simplexTangent (Fin q) →L[ℝ] ℝ := (√2)⁻¹ • innerSL ℝ x
  have hmax : IsLocalMax (fun w => modelProfile q (T w) - L w) u := by
    filter_upwards [hm] with w hw
    have h := modelProfile_modelMeasureMap_sub_le x (Function.invFun (modelMeasureMap q) (T w))
    rw [modelMeasureMap_invFun hw.1 hw.2, ← hx] at h
    simp only [T, add_sub_add_left_eq_sub, inner_sub_right, mul_sub] at h
    simp only [L, T, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      Submodule.coe_inner]
    linarith
  have heq := sub_eq_zero.mp (hmax.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub L.hasFDerivAt))
  exact hd.hasFDerivAt.congr_fderiv heq

/-- **The Hessian of the model profile** at `Ψ(x)` is the negative inverse of the
interface operator on the tangent space. The bilinear form takes `a, b` to
`-⟪L⁻¹ a, b⟫`, where `L = modelInterfaceOperatorEquiv x`. -/
theorem modelProfile_hessian (x : simplexTangent (Fin q)) :
    HasFDerivAt
      (fderiv ℝ fun w : simplexTangent (Fin q) => modelProfile q (modelMeasureMap q x + w.val))
      (-(innerSL ℝ).comp (modelInterfaceOperatorEquiv x).symm.toContinuousLinearMap) 0 := by
  obtain rfl | hq := q.eq_zero_or_pos
  · exact (hasFDerivAt_of_subsingleton _ _).congr_fderiv (Subsingleton.elim _ _)
  have h := ((innerSL ℝ : simplexTangent (Fin q) →L[ℝ] _).hasFDerivAt.comp 0
    (hasStrictFDerivAt_invFun_modelMeasureMap x).hasFDerivAt).const_smul (√2)⁻¹
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun a => ?_
    simp
  filter_upwards [eventually_mem_openSimplex (modelMeasureMap q x) 0
    (by rw [Submodule.coe_zero, add_zero]; exact modelMeasureMap_pos x)
    (sum_modelMeasureMap hq x)] with w hw
  exact (hasFDerivAt_modelProfile_add (v := modelMeasureMap q x) (u := w)
    (modelMeasureMap_invFun hw.1 hw.2).symm).fderiv

/-- The trace on the tangent space of the model interface operator, equivalently the
negative trace of the inverse Hessian, is twice the model profile. -/
theorem trace_modelInterfaceOperatorEquiv (x : simplexTangent (Fin q)) :
    LinearMap.trace ℝ _ (modelInterfaceOperatorEquiv x).toLinearEquiv.toLinearMap =
      2 * modelProfile q (modelMeasureMap q x) := by
  let D := (fderiv ℝ (modelMeasureMap q) x).toLinearMap
  let P := (simplexTangent (Fin q)).orthogonalProjectionOnto.toLinearMap
  have heq : P.comp D = -(√2)⁻¹ • (modelInterfaceOperatorEquiv x).toLinearEquiv.toLinearMap := by
    have h := ((simplexTangent (Fin q)).orthogonalProjectionOnto.hasFDerivAt.comp x
      ((contDiff_modelMeasureMap q).differentiable (by simp) x).hasFDerivAt).unique
        (hasStrictFDerivAt_orthogonalProjectionOnto_modelMeasureMap x).hasFDerivAt
    refine LinearMap.ext fun w => ?_
    simpa [P, D, Units.smul_def] using DFunLike.congr_fun h w
  have ht := LinearMap.trace_comp_comm' D P
  rw [heq, map_smul, smul_eq_mul, LinearMap.trace_eq_sum_apply_euclideanSpace_single] at ht
  simp only [LinearMap.comp_apply, D, P, ContinuousLinearMap.coe_coe,
    sum_fderiv_modelMeasureMap_single] at ht
  field_simp at ht
  simpa [Real.sq_sqrt] using ht

/-- In tangent coordinates the Hessian operator at `Ψ(x)` is `-L⁻¹`. -/
theorem hessianOperator_modelProfile_add (x : simplexTangent (Fin q)) :
    hessianOperator (fun w : simplexTangent (Fin q) =>
      modelProfile q (modelMeasureMap q x + w.val)) 0 =
        -(modelInterfaceOperatorEquiv x).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun a => ext_inner_right ℝ fun b => ?_
  rw [inner_hessianOperator_left, (modelProfile_hessian x).fderiv]
  simp

/-- **The inverse Hessian trace identity** for the Gaussian model profile in tangent
coordinates, `-tr((∇² I_m)⁻¹) = 2 I_m`. -/
theorem neg_trace_inverse_hessianOperator_modelProfile_add (x : simplexTangent (Fin q)) :
    -LinearMap.trace ℝ _ (hessianOperator (fun w : simplexTangent (Fin q) =>
      modelProfile q (modelMeasureMap q x + w.val)) 0).inverse.toLinearMap =
        2 * modelProfile q (modelMeasureMap q x) := by
  have hinv : (-(modelInterfaceOperatorEquiv x).symm.toContinuousLinearMap).inverse =
      -(modelInterfaceOperatorEquiv x).toContinuousLinearMap := by
    apply ContinuousLinearMap.inverse_eq <;> ext <;> simp
  rw [hessianOperator_modelProfile_add, hinv, ← trace_modelInterfaceOperatorEquiv]
  simp

end TauCeti
