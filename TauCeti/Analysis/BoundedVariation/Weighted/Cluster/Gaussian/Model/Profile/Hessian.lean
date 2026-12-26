/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Diffeomorph
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The differential identities of the Gaussian model profile

Let `Ψ` be the measure map of the canonical model clusters (`TauCeti.modelMeasureMap`), `A^m_ij`
the model interface areas, `L_{A^m(x)} = Σ_{i<j} A^m_ij(x) (e_i − e_j)(e_i − e_j)ᵀ` the interface
operator as an automorphism of the tangent space `simplexTangent (Fin q)` of the simplex
(`TauCeti.modelInterfaceOperatorEquiv`), and `I_m` the model profile (`TauCeti.modelProfile`). On
the open simplex, in the directions of the tangent space,

`∇I_m = Ψ⁻¹/√2` and `∇²I_m = −(L_{A^m} ∘ Ψ⁻¹)⁻¹`

(`TauCeti.modelProfile_hessian`), and therefore `−tr[(∇²I_m)⁻¹] = 2 I_m`
(`TauCeti.neg_trace_symm_hessian_modelProfile`). For two cells these are the equations
`I'(p) = −Φ⁻¹(p)` and `I'' = −1/I` of the Gaussian isoperimetric function.

## Main statements

* `TauCeti.hasFDerivAt_sum_modelInterfaceArea`: the total area `S(x) = Σ_{i<j} A^m_ij(x)` of the
  model interfaces has gradient `−L_{A^m(x)} x/2`.
* `TauCeti.hasFDerivAt_modelProfile`: `∇I_m(Ψ(x)) = x/√2`, and
  `TauCeti.hasFDerivAt_modelProfile_of_pos`: `∇I_m(v) = Ψ⁻¹(v)/√2`. In particular the gradient
  vanishes at the symmetric point `Ψ(0)` (`TauCeti.fderiv_modelProfile_zero`).
* `TauCeti.hasFDerivAt_fderiv_modelProfile`: `∇²I_m(Ψ(x)) = −L_{A^m(x)}⁻¹`.
* `TauCeti.modelProfile_hessian`: both identities, the second one tested against vectors
  `L_{A^m(x)} u`.
* `TauCeti.trace_modelInterfaceOperatorEquiv`: `tr L_{A^m(x)} = 2 I_m(Ψ(x))`.
* `TauCeti.neg_trace_symm_hessian_modelProfile`: `−tr[(∇²I_m)⁻¹] = 2 I_m`.
* `TauCeti.hessianOperator_modelProfile_add` and
  `TauCeti.neg_trace_inverse_hessianOperator_modelProfile_add` give the Hessian and trace
  identities directly for `TauCeti.hessianOperator`.

## Proof

Milman and Neeman differentiate the interface areas `A^m_ij` one by one; this produces integrals
over the codimension-two faces, which cancel in the sum by the balancing of the conormals. We
differentiate only the sum. The derivative of `Ψ` is `−L_{A^m}/√2` and `tr L_{A^m} = 2S`, so
`S = −(√2)⁻¹ div Ψ`. As `DΨ` is symmetric, `∇ div Ψ = ΔΨ`, and `ΔΨ(x) = −DΨ(x) x` because the
model cells are cones (`TauCeti.laplacian_modelMeasureMap`). So
`∇S(x) = (√2)⁻¹ DΨ(x) x = −L_{A^m(x)} x/2`. Composing with `Ψ⁻¹`, whose derivative is
`−√2 L_{A^m}⁻¹`, gives `∇I_m = Ψ⁻¹/√2`, and differentiating once more gives the second identity.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Proposition 2.4 and equations (1.3)–(1.4).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

/-! ### The total interface area -/

/-- The sum over an orthonormal basis `b` of the tangent space of `⟪b_k, L_{A^m(x)} b_k⟫` is twice
the total interface area. -/
private theorem sum_inner_modelInterfaceOperatorEquiv {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (simplexTangent (Fin q))) (x : simplexTangent (Fin q)) :
    ∑ k, ⟪b k, modelInterfaceOperatorEquiv x (b k)⟫ =
      2 * ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j x).toReal := by
  simp only [Submodule.coe_inner, coe_modelInterfaceOperatorEquiv_apply]
  exact sum_inner_interfaceOperator b _

/-- **The trace of the interface operator of the model areas**: `tr L_{A^m(x)} = 2 I_m(Ψ(x))`. -/
theorem trace_modelInterfaceOperatorEquiv (x : simplexTangent (Fin q)) :
    LinearMap.trace ℝ (simplexTangent (Fin q))
        (modelInterfaceOperatorEquiv x).toLinearEquiv.toLinearMap =
      2 * modelProfile q (modelMeasureMap q x) := by
  rw [modelProfile_modelMeasureMap,
    ← sum_inner_modelInterfaceOperatorEquiv (stdOrthonormalBasis ℝ (simplexTangent (Fin q))) x,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (simplexTangent (Fin q)))]
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]

/-- The derivative of the measure map in terms of `TauCeti.modelInterfaceOperatorEquiv`:
`DΨ(x) w = −L_{A^m(x)} w/√2`. -/
private theorem fderiv_modelMeasureMap_apply (x w : simplexTangent (Fin q)) :
    fderiv ℝ (modelMeasureMap q) x w =
      -(√2)⁻¹ • (modelInterfaceOperatorEquiv x w : EuclideanSpace ℝ (Fin q)) := by
  rw [(hasFDerivAt_modelMeasureMap x).fderiv, coe_modelInterfaceOperatorEquiv_apply]
  simp

/-- The derivative of the measure map is symmetric. -/
private theorem inner_fderiv_modelMeasureMap_comm (x u w : simplexTangent (Fin q)) :
    ⟪(u : EuclideanSpace ℝ (Fin q)), fderiv ℝ (modelMeasureMap q) x w⟫ =
      ⟪(w : EuclideanSpace ℝ (Fin q)), fderiv ℝ (modelMeasureMap q) x u⟫ := by
  rw [fderiv_modelMeasureMap_apply, fderiv_modelMeasureMap_apply, real_inner_smul_right,
    real_inner_smul_right, coe_modelInterfaceOperatorEquiv_apply,
    coe_modelInterfaceOperatorEquiv_apply, real_inner_comm]
  exact congrArg _ (interfaceOperator_isSymmetric _ _ _)

/-- **The gradient of the total interface area** `S(x) = Σ_{i<j} A^m_ij(x)` of the model cluster
with apex `x` is `−L_{A^m(x)} x/2`. -/
theorem hasFDerivAt_sum_modelInterfaceArea (x : simplexTangent (Fin q)) :
    HasFDerivAt (fun y => ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j y).toReal)
      (-(2 : ℝ)⁻¹ • innerSL ℝ (modelInterfaceOperatorEquiv x x)) x := by
  set b := stdOrthonormalBasis ℝ (simplexTangent (Fin q))
  have hΨ := contDiff_modelMeasureMap q
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  -- `S = −(√2)⁻¹ div Ψ`
  have hS (y : simplexTangent (Fin q)) :
      ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j y).toReal =
        -(√2)⁻¹ * ∑ k, ⟪(b k : EuclideanSpace ℝ (Fin q)),
          fderiv ℝ (modelMeasureMap q) y (b k)⟫ := by
    have h := sum_inner_modelInterfaceOperatorEquiv b y
    simp only [fderiv_modelMeasureMap_apply, real_inner_smul_right, ← Finset.mul_sum,
      ← Submodule.coe_inner, h]
    linear_combination (-2 * ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j y).toReal) * h2
  set H := fderiv ℝ (fderiv ℝ (modelMeasureMap q)) x
  have hH : HasFDerivAt (fderiv ℝ (modelMeasureMap q)) H x :=
    ((hΨ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  -- The entries `⟪u, DΨ(·) w⟫` have derivatives `⟪u, H(·) w⟫`.
  have hent (u w : simplexTangent (Fin q)) :
      HasFDerivAt (fun y => ⟪(u : EuclideanSpace ℝ (Fin q)), fderiv ℝ (modelMeasureMap q) y w⟫)
        ((innerSL ℝ (u : EuclideanSpace ℝ (Fin q))).comp (H.flip w)) x :=
    (innerSL ℝ (u : EuclideanSpace ℝ (Fin q))).hasFDerivAt.comp x
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q)) w).hasFDerivAt.comp x hH))
  -- `H` inherits the symmetry of `DΨ`, and it is symmetric as a second derivative.
  have hsymm (z u w : simplexTangent (Fin q)) :
      ⟪(u : EuclideanSpace ℝ (Fin q)), H z w⟫ = ⟪(w : EuclideanSpace ℝ (Fin q)), H z u⟫ := by
    have h := (hent u w).unique ((hent w u).congr_of_eventuallyEq
      (.of_forall fun y => inner_fderiv_modelMeasureMap_comm y u w))
    simpa using DFunLike.congr_fun h z
  have hsnd (u w : simplexTangent (Fin q)) : H u w = H w u :=
    (hΨ.contDiffAt.isSymmSndFDerivAt (by simp)) u w
  simp only [hS]
  refine ((HasFDerivAt.fun_sum fun k _ => hent (b k) (b k)).const_mul _).congr_fderiv ?_
  ext w
  have hsum : ∑ k, ⟪(b k : EuclideanSpace ℝ (Fin q)), H w (b k)⟫ =
      ⟪(w : EuclideanSpace ℝ (Fin q)), Δ (modelMeasureMap q) x⟫ := by
    rw [laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b, inner_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hsnd, hsymm]
  have hL : ⟪(w : EuclideanSpace ℝ (Fin q)), Δ (modelMeasureMap q) x⟫ =
      (√2)⁻¹ * ⟪modelInterfaceOperatorEquiv x x, w⟫ := by
    rw [laplacian_modelMeasureMap, fderiv_modelMeasureMap_apply, neg_smul, neg_neg,
      real_inner_smul_right, real_inner_comm, Submodule.coe_inner]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, coe_innerSL_apply, smul_eq_mul,
    hsum, hL]
  linear_combination (-⟪modelInterfaceOperatorEquiv x x, w⟫) * h2

/-! ### The gradient and the Hessian of the model profile -/

/-- Near `Ψ(x)`, in the directions of the tangent space, `Ψ⁻¹` is a right inverse of `Ψ`. -/
private theorem eventually_modelMeasureMap_invFun (x : simplexTangent (Fin q)) :
    ∀ᶠ w : simplexTangent (Fin q) in 𝓝 0,
      modelMeasureMap q (Function.invFun (modelMeasureMap q) (modelMeasureMap q x + w)) =
        modelMeasureMap q x + w := by
  obtain rfl | hq0 := q.eq_zero_or_pos
  · exact .of_forall fun _ => Subsingleton.elim _ _
  filter_upwards [simplexTangent.eventually_forall_add_pos_and_sum_eq_one (modelMeasureMap_pos x)
    (sum_modelMeasureMap hq0 x)] with w hw
  exact modelMeasureMap_invFun hw.1 hw.2

/-- **The gradient of the model profile** at `Ψ(x)`, in the directions of the tangent space, is
`x/√2`. -/
theorem hasFDerivAt_modelProfile (x : simplexTangent (Fin q)) :
    HasFDerivAt (fun w : simplexTangent (Fin q) => modelProfile q (modelMeasureMap q x + w))
      ((√2)⁻¹ • innerSL ℝ x) 0 := by
  have hinv := (hasStrictFDerivAt_invFun_modelMeasureMap x).hasFDerivAt
  have hx : Function.invFun (modelMeasureMap q)
      (modelMeasureMap q x + ((0 : simplexTangent (Fin q)) : EuclideanSpace ℝ (Fin q))) = x := by
    rw [Submodule.coe_zero, add_zero, invFun_modelMeasureMap]
  have hS := hasFDerivAt_sum_modelInterfaceArea (Function.invFun (modelMeasureMap q)
    (modelMeasureMap q x + ((0 : simplexTangent (Fin q)) : EuclideanSpace ℝ (Fin q))))
  refine ((hS.comp (0 : simplexTangent (Fin q)) hinv).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [eventually_modelMeasureMap_invFun x] with w hw
    exact (congrArg (modelProfile q) hw).symm.trans (modelProfile_modelMeasureMap _)
  · rw [hx]
    ext w
    -- `⟪L x, L⁻¹ w⟫ = ⟪x, w⟫` by the symmetry of `L`.
    have hsymm : innerSL ℝ (modelInterfaceOperatorEquiv x x)
        ((modelInterfaceOperatorEquiv x).symm w) = innerSL ℝ x w := by
      have h := interfaceOperator_isSymmetric (fun i j => (modelInterfaceArea q i j x).toReal)
        x ((modelInterfaceOperatorEquiv x).symm w)
      simp only [ContinuousLinearMap.coe_coe, ← coe_modelInterfaceOperatorEquiv_apply,
        ← Submodule.coe_inner, ContinuousLinearEquiv.apply_symm_apply] at h
      exact h
    have h2 : (√2)⁻¹ = (2 : ℝ)⁻¹ * √2 := by
      rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, ← div_eq_mul_inv, Real.div_sqrt]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearEquiv.coe_coe, map_smul, hsymm, smul_eq_mul, h2]
    ring

/-- The gradient of the model profile vanishes at the symmetric point `Ψ(0) = (1/q, …, 1/q)`
(`TauCeti.modelMeasureMap_zero_apply`). -/
theorem fderiv_modelProfile_zero (q : ℕ) :
    fderiv ℝ (fun w : simplexTangent (Fin q) =>
      modelProfile q (modelMeasureMap q 0 + w)) 0 = 0 := by
  rw [(hasFDerivAt_modelProfile 0).fderiv, map_zero, smul_zero]

/-- **The gradient of the model profile on the open simplex** is `∇I_m(v) = Ψ⁻¹(v)/√2`, in the
directions of the tangent space. -/
theorem hasFDerivAt_modelProfile_of_pos {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i)
    (hv1 : ∑ i, v i = 1) :
    HasFDerivAt (fun w : simplexTangent (Fin q) => modelProfile q (v + w))
      ((√2)⁻¹ • innerSL ℝ (Function.invFun (modelMeasureMap q) v)) 0 := by
  simpa only [modelMeasureMap_invFun hv hv1] using
    hasFDerivAt_modelProfile (Function.invFun (modelMeasureMap q) v)

/-- In affine coordinates on the simplex the gradient at the mass vector `Ψ(x)` is `x / √2`.
The origin of the coordinates may be any `v` in the affine hull. -/
theorem hasFDerivAt_modelProfile_add {v : EuclideanSpace ℝ (Fin q)}
    {u x : simplexTangent (Fin q)} (hx : v + u.val = modelMeasureMap q x) :
    HasFDerivAt (fun w : simplexTangent (Fin q) => modelProfile q (v + w.val))
      ((√2)⁻¹ • innerSL ℝ x) u := by
  have hg := hasFDerivAt_modelProfile x
  rw [← hx, ← sub_self u] at hg
  have h := HasFDerivAt.comp (f := fun z => z - u) u hg ((hasFDerivAt_id u).sub_const u)
  rw [ContinuousLinearMap.comp_id] at h
  refine h.congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp [add_assoc]

/-- **The Hessian of the model profile** at `Ψ(x)`, in the directions of the tangent space, is
`−L_{A^m(x)}⁻¹`. -/
theorem hasFDerivAt_fderiv_modelProfile (x : simplexTangent (Fin q)) :
    HasFDerivAt
      (fderiv ℝ fun w : simplexTangent (Fin q) => modelProfile q (modelMeasureMap q x + w))
      (-((innerSL ℝ : simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q) →L[ℝ] ℝ).comp
        ((modelInterfaceOperatorEquiv x).symm :
          simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q)))) 0 := by
  have hinv := (hasStrictFDerivAt_invFun_modelMeasureMap x).hasFDerivAt
  have h := (((innerSL ℝ : simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q) →L[ℝ] ℝ)
    |>.hasFDerivAt.comp (0 : simplexTangent (Fin q)) hinv).const_smul (√2)⁻¹)
  refine (h.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · -- At `Ψ(x) + w` the gradient is `Ψ⁻¹(Ψ(x) + w)/√2`.
    filter_upwards [eventually_modelMeasureMap_invFun x] with w hw
    exact (hasFDerivAt_modelProfile_add (v := modelMeasureMap q x) (u := w) hw.symm).fderiv
  · ext a c
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply,
      ContinuousLinearEquiv.coe_coe, map_smul, smul_eq_mul]
    field_simp

/-- **The differential identities of the model profile.** At `v = Ψ(x)`, put
`g(w) = I_m(Ψ(x) + w)` on the tangent space of the simplex. Then `Dg(0) = ⟨x, ·⟩/√2`, that is
`∇I_m = Ψ⁻¹/√2`, and the second derivative `H` of `g` at `0` satisfies `H(L u, c) = −⟨u, c⟩` for
the interface operator `L` of the areas `A^m(x)`, that is `∇²I_m = −(L_{A^m} ∘ Ψ⁻¹)⁻¹`. This
determines `H` because `L` is invertible on the tangent space
(`TauCeti.modelInterfaceOperatorEquiv`). For `q ≤ 1` the tangent space is trivial. -/
theorem modelProfile_hessian (x : simplexTangent (Fin q)) :
    HasFDerivAt (fun w : simplexTangent (Fin q) => modelProfile q (modelMeasureMap q x + w))
        ((√2)⁻¹ • innerSL ℝ x) 0 ∧
      ∃ H : simplexTangent (Fin q) →L[ℝ] simplexTangent (Fin q) →L[ℝ] ℝ,
        HasFDerivAt
          (fderiv ℝ fun w : simplexTangent (Fin q) => modelProfile q (modelMeasureMap q x + w))
          H 0 ∧
        ∀ u a c : simplexTangent (Fin q),
          (a : EuclideanSpace ℝ (Fin q)) =
              interfaceOperator q (fun i j => (modelInterfaceArea q i j x).toReal) u →
            H a c = -⟪u, c⟫ := by
  refine ⟨hasFDerivAt_modelProfile x, _, hasFDerivAt_fderiv_modelProfile x, fun u a c ha => ?_⟩
  obtain rfl : a = modelInterfaceOperatorEquiv x u :=
    Subtype.ext (ha.trans (coe_modelInterfaceOperatorEquiv_apply x u).symm)
  simp

/-- **The trace identity of the model profile**, `−tr[(∇²I_m)⁻¹] = 2 I_m`: if the automorphism `B`
of the tangent space represents the Hessian of `I_m` at `Ψ(x)`, then
`−tr(B⁻¹) = 2 I_m(Ψ(x))`. Such a `B` exists, namely `−L_{A^m(x)}⁻¹`
(`TauCeti.hasFDerivAt_fderiv_modelProfile`). -/
theorem neg_trace_symm_hessian_modelProfile (x : simplexTangent (Fin q))
    (B : simplexTangent (Fin q) ≃ₗ[ℝ] simplexTangent (Fin q))
    (hB : ∀ a c : simplexTangent (Fin q), ⟪B a, c⟫ =
      fderiv ℝ (fderiv ℝ fun w : simplexTangent (Fin q) =>
        modelProfile q (modelMeasureMap q x + w)) 0 a c) :
    -LinearMap.trace ℝ (simplexTangent (Fin q)) B.symm.toLinearMap =
      2 * modelProfile q (modelMeasureMap q x) := by
  have h (a : simplexTangent (Fin q)) : B a = -(modelInterfaceOperatorEquiv x).symm a :=
    ext_inner_right ℝ fun c => by
      rw [hB, (hasFDerivAt_fderiv_modelProfile x).fderiv, inner_neg_left]
      simp
  have hsymm : B.symm.toLinearMap =
      -(modelInterfaceOperatorEquiv x).toLinearEquiv.toLinearMap := by
    ext1 a
    refine B.symm_apply_eq.2 ?_
    rw [h]
    simp
  rw [hsymm, map_neg, neg_neg, trace_modelInterfaceOperatorEquiv]

/-- In tangent coordinates the Hessian operator at `Ψ(x)` is `-L⁻¹`. -/
theorem hessianOperator_modelProfile_add (x : simplexTangent (Fin q)) :
    hessianOperator (fun w : simplexTangent (Fin q) =>
      modelProfile q (modelMeasureMap q x + w.val)) 0 =
        -(modelInterfaceOperatorEquiv x).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun a => ext_inner_right ℝ fun b => ?_
  rw [inner_hessianOperator_left, (hasFDerivAt_fderiv_modelProfile x).fderiv]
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
