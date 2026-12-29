/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.TwoCells
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Diffeomorph
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Perimeter
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The Gaussian model profile

The **model profile** `I_m(v)` (`TauCeti.modelProfile`) of a vector `v` of the open simplex
`{v | v_i > 0 for all i, Σ_i v_i = 1}` is the total Gaussian perimeter of the translated model
cluster `x + Ω^m` whose cells have measures `v`. With `Ψ` the measure map
(`TauCeti.modelMeasureMap`), `x = Ψ⁻¹(v)` and `I_m(v) = Σ_{i<j} A^m_ij(Ψ⁻¹(v))`, the sum of the
model interface areas. Off the range of `Ψ` the value is `0`.

## Main statements

* `TauCeti.modelProfile_modelMeasureMap`: `I_m(Ψ(x)) = Σ_{i<j} A^m_ij(x)`;
* `TauCeti.modelProfile_eq_sum_invFun`: on the open simplex, `I_m(v) = Σ_{i<j} A^m_ij(Ψ⁻¹(v))`;
* `TauCeti.modelProfile_modelMeasureMap_eq_toReal_perimeter`: `I_m(Ψ(x)) = P_γ(x + Ω^m)`, for
  `2 ≤ q`;
* `TauCeti.contDiffOn_modelProfile`: the model profile is smooth on the open simplex;
* `TauCeti.modelProfile_pos`: for `2 ≤ q` the model profile is positive on the open simplex;
* `TauCeti.modelProfile_eq_zero_of_le_one`: for `q ≤ 1` it vanishes;
* `TauCeti.modelProfile_two_eq_gaussianIsoperimetricProfile`: for two cells it is the Gaussian
  isoperimetric function, `I_m(v) = I(v_0)`, that is `I_m(Φ(−t), Φ(t)) = φ(t)`
  (`TauCeti.modelProfile_two_cdf`).

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Definition 2.2 and Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

open scoped Classical in
/-- The **model profile** `I_m(v) = Σ_{i<j} A^m_ij(Ψ⁻¹(v))` for `v` in the range of the measure map
`Ψ`, which for `0 < q` is the open simplex (`TauCeti.range_modelMeasureMap`), and `0` elsewhere. In
particular it is `0`, and not the limit from the interior, on the boundary of the simplex. -/
def modelProfile (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) : ℝ :=
  if h : ∃ x, modelMeasureMap q x = v then
    ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j h.choose).toReal
  else 0

/-- The model profile at the measure vector of `x + Ω^m` is the sum of the model interface
areas at `x`. -/
@[simp]
theorem modelProfile_modelMeasureMap (x : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q x) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j x).toReal := by
  have h : ∃ y, modelMeasureMap q y = modelMeasureMap q x := ⟨x, rfl⟩
  rw [modelProfile, dite_eq_left_of_eq_true (eq_true h), modelMeasureMap_injective q h.choose_spec]

/-- The model profile vanishes off the open simplex. -/
theorem modelProfile_eq_zero {v : EuclideanSpace ℝ (Fin q)}
    (hv : ¬((∀ i, 0 < v i) ∧ ∑ i, v i = 1)) : modelProfile q v = 0 := by
  obtain rfl | hq := q.eq_zero_or_pos
  · simp [modelProfile]
  · refine dite_eq_right_of_eq_false (eq_false fun h => hv ?_)
    exact (range_modelMeasureMap hq).le h

/-- On the open simplex, the model profile is the sum of the model interface areas at the inverse
image under the measure map: `I_m(v) = Σ_{i<j} A^m_ij(Ψ⁻¹(v))`. -/
theorem modelProfile_eq_sum_invFun {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i)
    (hv1 : ∑ i, v i = 1) :
    modelProfile q v = ∑ i, ∑ j ∈ Finset.Ioi i,
      (modelInterfaceArea q i j (Function.invFun (modelMeasureMap q) v)).toReal := by
  rw [← modelProfile_modelMeasureMap, modelMeasureMap_invFun hv hv1]

/-- **The model profile is the perimeter of the model cluster.** The model profile at the measure
vector of `x + Ω^m` is the total Gaussian perimeter `P_γ(x + Ω^m)`. -/
theorem modelProfile_modelMeasureMap_eq_toReal_perimeter (hq : 2 ≤ q)
    (x : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q x) = (modelCluster hq x).perimeter.toReal := by
  have hne (i : Fin q) : ∀ j ∈ Finset.Ioi i, modelInterfaceArea q i j x ≠ ⊤ := fun j hj =>
    modelInterfaceArea_ne_top x (Finset.mem_Ioi.1 hj).ne
  rw [modelProfile_modelMeasureMap, modelCluster_perimeter hq,
    ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.2 (hne i)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.toReal_sum (hne i)).symm

/-- The profile at `Ψ(x)` is `−1/√2` times the divergence of the measure map, computed in
any orthonormal basis of the tangent space. -/
theorem modelProfile_modelMeasureMap_eq_sum_inner_fderiv {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (simplexTangent (Fin q))) (x : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q x) =
      -(√2)⁻¹ * ∑ k, ⟪(b k : EuclideanSpace ℝ (Fin q)),
        fderiv ℝ (modelMeasureMap q) x (b k)⟫ := by
  simp only [modelProfile_modelMeasureMap, (hasFDerivAt_modelMeasureMap x).fderiv,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    real_inner_smul_right, ← Finset.mul_sum, sum_inner_interfaceOperator]
  rw [← mul_assoc, neg_mul_neg, ← mul_inv, Real.mul_self_sqrt zero_le_two,
    inv_mul_cancel_left₀ (by norm_num)]

/-- The model perimeter is smooth as a function of the apex of the cluster. -/
theorem contDiff_modelProfile_modelMeasureMap (q : ℕ) :
    ContDiff ℝ ∞ (fun x => modelProfile q (modelMeasureMap q x)) := by
  let b := stdOrthonormalBasis ℝ (simplexTangent (Fin q))
  simp_rw [modelProfile_modelMeasureMap_eq_sum_inner_fderiv b]
  refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
  exact ContDiff.inner ℝ contDiff_const
    (((contDiff_modelMeasureMap q).fderiv_right (by simp)).clm_apply contDiff_const)

/-- The Gaussian model profile is smooth on the relative interior of the simplex. -/
theorem contDiffOn_modelProfile (q : ℕ) :
    ContDiffOn ℝ ∞ (modelProfile q) {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
  refine ((contDiff_modelProfile_modelMeasureMap q).comp_contDiffOn
    (contDiffOn_invFun_modelMeasureMap q)).congr fun v hv => ?_
  simp only [Function.comp_apply, modelMeasureMap_invFun hv.1 hv.2]

/-- **The model profile is positive on the open simplex**, for `2 ≤ q`. -/
theorem modelProfile_pos (hq : 2 ≤ q) {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i)
    (hv1 : ∑ i, v i = 1) : 0 < modelProfile q v := by
  obtain ⟨x, rfl⟩ := (range_modelMeasureMap (two_pos.trans_le hq)).ge ⟨hv, hv1⟩
  rw [modelProfile_modelMeasureMap]
  have h01 : (⟨0, by omega⟩ : Fin q) < ⟨1, by omega⟩ := by simp
  exact Finset.sum_pos'
    (fun i _ => Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.sum_pos
      (fun j hj => toReal_modelInterfaceArea_pos x (Finset.mem_Ioi.1 hj).ne)
      ⟨_, Finset.mem_Ioi.2 h01⟩⟩

/-- With at most one cell there are no interfaces, and the model profile vanishes. -/
theorem modelProfile_eq_zero_of_le_one (hq : q ≤ 1) (v : EuclideanSpace ℝ (Fin q)) :
    modelProfile q v = 0 := by
  have := Fin.subsingleton_iff_le_one.2 hq
  have h (i : Fin q) : Finset.Ioi i = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  simp [modelProfile, h]

/-- **The model profile for two cells is the Gaussian isoperimetric function**: `I_m(v) = I(v_0)`
for `v_0 + v_1 = 1`. Off the open simplex both sides vanish. By the symmetry
`TauCeti.Probability.gaussianIsoperimetricProfile_one_sub` this is also `I(v_1)`. -/
theorem modelProfile_two_eq_gaussianIsoperimetricProfile {v : EuclideanSpace ℝ (Fin 2)}
    (hv1 : ∑ i, v i = 1) : modelProfile 2 v = gaussianIsoperimetricProfile (v 0) := by
  have hsum : v 0 + v 1 = 1 := by rwa [Fin.sum_univ_two] at hv1
  by_cases hv : ∀ i, 0 < v i
  · obtain ⟨x, rfl⟩ := (range_modelMeasureMap two_pos).ge ⟨hv, hv1⟩
    rw [modelProfile_modelMeasureMap_eq_toReal_perimeter le_rfl, modelCluster_two_perimeter,
      ← inner_modelInterfaceNormal_one_zero_smul_self x, modelInterfaceArea_two_smul,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), modelMeasureMap_two_smul_apply_zero,
      gaussianIsoperimetricProfile_cdf, gaussianPDFReal_zero_neg]
  · rw [modelProfile_eq_zero fun h => hv h.1, gaussianIsoperimetricProfile_of_notMem_Ioo]
    refine fun h => hv (Fin.forall_fin_two.2 ⟨h.1, ?_⟩)
    linarith [h.2]

/-- **The model profile for two cells at the values of the Gaussian distribution function**:
`I_m(Φ(−t), Φ(t)) = φ(t)`. -/
theorem modelProfile_two_cdf (t : ℝ) :
    modelProfile 2 !₂[cdf (gaussianReal 0 1) (-t), cdf (gaussianReal 0 1) t] =
      gaussianPDFReal 0 1 t := by
  rw [modelProfile_two_eq_gaussianIsoperimetricProfile
    (by simp [cdf_gaussianReal_zero_one_neg])]
  simp [gaussianPDFReal_zero_neg]

end TauCeti
