/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.DC
import TauCeti.Analysis.Normed.Module.Alternating.WeilOperator

/-!
# The Weil operator on smooth forms

The Weil operator of an almost complex structure acts on every argument of a form by `J`.
We construct it using the smooth type projections, with eigenvalue `i^p (-i)^q` on type
`(p,q)`. When `d = ∂ + ∂bar`, the identity `d C = C dᶜ` expresses `dᶜ` as a conjugate of
the exterior derivative. It applies to arbitrary sums of types.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §6.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] {k p q : ℕ}

namespace SmoothAlmostComplexStructure

/-- The Weil operator on smooth forms with values in a complex normed space. -/
def weilOperator (J : SmoothAlmostComplexStructure I M) : Module.End ℂ (SmoothForm I M F k) :=
  ∑ pq ∈ Finset.antidiagonal k,
    (Complex.I ^ pq.1 * (-Complex.I) ^ pq.2) • J.typeProjection pq.1 pq.2

end SmoothAlmostComplexStructure

variable {J : SmoothAlmostComplexStructure I M} {φ : SmoothForm I M F k}

/-- The Weil operator is scalar on each type. -/
theorem SmoothForm.IsOfType.weilOperator_eq_smul (h : φ.IsOfType J p q) :
    J.weilOperator φ = (Complex.I ^ p * (-Complex.I) ^ q) • φ := by
  simp only [SmoothAlmostComplexStructure.weilOperator, LinearMap.sum_apply, LinearMap.smul_apply]
  exact h.sum_typeProjection_eq (fun ij b ↦ (Complex.I ^ ij.1 * (-Complex.I) ^ ij.2) • b)
    (fun _ ↦ smul_zero _)

namespace SmoothAlmostComplexStructure

/-- Evaluating the Weil operator amounts to applying `J` in every tangent slot. -/
@[simp]
theorem weilOperator_apply (J : SmoothAlmostComplexStructure I M) (φ : SmoothForm I M F k)
    (x : M) (v : Fin k → TangentSpace I x) :
    (J.weilOperator φ).val x v = φ.val x (fun j ↦ J x (v j)) := by
  rw [← J.sum_typeProjection φ, map_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have h := J.isOfType_typeProjection (Finset.mem_antidiagonal.mp hij) φ
  rw [h.weilOperator_eq_smul]
  -- The pointwise type formula is on the model space, identified with `TangentSpace I x`.
  have he := congrArg (fun z : E [⋀^Fin k]→L[ℝ] F ↦ z v)
    ((h.apply x).compContinuousLinearMap_eq_smul (J.apply_apply x))
  erw [ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_apply] at he
  change (Complex.I ^ ij.1 * (-Complex.I) ^ ij.2) • ((J.typeProjection ij.1 ij.2 φ).val x v : F) = _
  exact he.symm

/-- On forms of degree `k` the square of the Weil operator is multiplication by `(-1)^k`. -/
@[simp]
theorem weilOperator_weilOperator (J : SmoothAlmostComplexStructure I M)
    (φ : SmoothForm I M F k) :
    J.weilOperator (J.weilOperator φ) = (-1 : ℂ) ^ k • φ := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [weilOperator_apply, weilOperator_apply]
  have he := (φ.val x).map_smul_univ (fun _ ↦ (-1 : ℝ)) v
  rw [← Complex.coe_smul] at he
  simpa [J.apply_apply] using he

/-- If `d = ∂ + ∂bar` in degree `k`, the Weil operator intertwines `dᶜ` and `d` there. -/
theorem mextDerivₗ_weilOperator_of_mextDerivₗ_eq_del_add_delBar
    (hd : ∀ a : SmoothForm I M F k, mextDerivₗ I k a = J.del a + J.delBar a)
    (φ : SmoothForm I M F k) :
    mextDerivₗ I k (J.weilOperator φ) = J.weilOperator (J.dC φ) := by
  rw [← J.sum_typeProjection φ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have h := J.isOfType_typeProjection (Finset.mem_antidiagonal.mp hij) φ
  rw [h.weilOperator_eq_smul, SmoothForm.mextDerivₗ_smul, hd, dC_apply, map_smul, map_sub,
    h.del.weilOperator_eq_smul, h.delBar.weilOperator_eq_smul, pow_succ, pow_succ]
  rw [smul_sub, smul_smul, smul_smul, smul_add]
  have hi (a b : ℂ) : Complex.I * (a * (b * -Complex.I)) = a * b := by
    rw [show Complex.I * (a * (b * -Complex.I)) = -(a * b) * (Complex.I * Complex.I)
      by ring, Complex.I_mul_I]
    ring
  have hj (a b : ℂ) : Complex.I * (a * Complex.I * b) = -(a * b) := by
    rw [show Complex.I * (a * Complex.I * b) = a * b * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I, mul_neg_one]
  rw [hi, hj, neg_smul, sub_neg_eq_add]
  exact add_comm ..

open scoped TauCeti.ComplexManifold

/-- On a complex manifold the Weil operator intertwines `dᶜ` and `d` in every degree. -/
theorem mextDerivₗ_weilOperator_ofComplexManifold
    {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M']
    [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M'] (φ : SmoothForm 𝓘(ℝ, E') M' F k) :
    mextDerivₗ 𝓘(ℝ, E') k ((ofComplexManifold E' M').weilOperator φ) =
      (ofComplexManifold E' M').weilOperator ((ofComplexManifold E' M').dC φ) :=
  mextDerivₗ_weilOperator_of_mextDerivₗ_eq_del_add_delBar
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

end SmoothAlmostComplexStructure

end TauCeti
