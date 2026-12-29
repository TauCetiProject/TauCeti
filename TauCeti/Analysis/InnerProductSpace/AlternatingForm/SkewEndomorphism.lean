/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# A two-form and its metric-dual endomorphism

Let `W` be a real inner product space, `ψ` a two-form on `W` and `L` an endomorphism of `W` with
`ψ(p, q) = ⟪L p, q⟫`. Since `ψ` is alternating, `L` is skew-adjoint. For a skew-adjoint `J`, the
Hermitian part `-(J L + L J) / 2` of `L` is read off `ψ` along `J`:
`-⟪(J L + L J) u, u⟫ / 2 = ψ(u, J u)`. On an almost Hermitian manifold, with `ψ` a curvature
form and `J` the almost complex structure, this is the Hermitian part of the curvature.

Conversely a skew-adjoint endomorphism `j` of a real inner product space `U` and a linear map
`A : W → U` give the two-form `(a, b) ↦ ⟪j (A a), A b⟫` on `W`.

If `W` is finite-dimensional, summing over all ordered pairs of basis vectors counts every
increasing pair twice, so the inner product of two-forms is half the Hilbert–Schmidt pairing of
their metric duals, `⟪K, L⟫_HS = 2 ⟨φ, ψ⟩`.

## Main results

* `ContinuousAlternatingMap.inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner`: the metric
  dual of a two-form is skew-adjoint.
* `ContinuousAlternatingMap.neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons`: for a
  skew-adjoint `J`, `-⟪(J L + L J) u, u⟫ / 2 = ψ(u, J u)`.
* `ContinuousAlternatingMap.exists_apply_vecCons_eq_inner_apply_apply`: for a skew-adjoint `j`,
  `(a, b) ↦ ⟪j (A a), A b⟫` is a two-form.
* `ContinuousAlternatingMap.exists_apply_vecCons_eq_inner`: in finite dimension every two-form has a
  metric dual `K`, `ψ(u, w) = ⟪K u, w⟫`.
* `OrthonormalBasis.sum_sum_apply_mul_apply_eq_two_mul_alternatingFormInner`:
  `∑ᵢ ∑ⱼ φ(eᵢ, eⱼ) ψ(eᵢ, eⱼ) = 2 ⟨φ, ψ⟩` in an orthonormal basis.
* `ContinuousAlternatingMap.hilbertSchmidtInner_eq_two_mul_alternatingFormInner`: the
  Hilbert–Schmidt pairing of the metric duals of two two-forms is twice their inner product.
-/

public section

open TauCeti
open scoped RealInnerProductSpace

namespace ContinuousAlternatingMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The metric dual of a two-form is skew-adjoint.** If `ψ(p, q) = ⟪L p, q⟫` for a two-form `ψ`
and an endomorphism `L`, then `⟪L u, w⟫ = -⟪u, L w⟫`. -/
theorem inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner (ψ : W [⋀^Fin 2]→L[ℝ] ℝ)
    {L : W →L[ℝ] W} (h : ∀ p q, ψ ![p, q] = ⟪L p, q⟫) (u w : W) : ⟪L u, w⟫ = -⟪u, L w⟫ := by
  rw [← h, ψ.apply_vecCons_swap, h, real_inner_comm]

/-- **The Hermitian part of the metric dual of a two-form, read off along `J`.** If
`ψ(p, q) = ⟪L p, q⟫` for a two-form `ψ` and an endomorphism `L`, and `J` is skew-adjoint, then
`-⟪(J L + L J) u, u⟫ / 2 = ψ(u, J u)`. -/
theorem neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons (ψ : W [⋀^Fin 2]→L[ℝ] ℝ)
    {L J : W →L[ℝ] W} (h : ∀ p q, ψ ![p, q] = ⟪L p, q⟫) (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫)
    (u : W) : -⟪(J.comp L + L.comp J) u, u⟫ / 2 = ψ ![u, J u] := by
  have h₁ : ⟪J (L u), u⟫ = -ψ ![u, J u] := by rw [hJ, h, real_inner_comm]
  have h₂ : ⟪L (J u), u⟫ = -ψ ![u, J u] := by rw [← h, ψ.apply_vecCons_swap]
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left, h₁, h₂]
  ring

/-- **The two-form of a skew-adjoint endomorphism along a linear map.** For a skew-adjoint `j`, the
bilinear form `(a, b) ↦ ⟪j (A a), A b⟫` is a two-form. -/
theorem exists_apply_vecCons_eq_inner_apply_apply {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {j : U →L[ℝ] U} (hj : ∀ s t, ⟪j s, t⟫ = -⟪s, j t⟫) (A : W →L[ℝ] U) :
    ∃ φ : W [⋀^Fin 2]→L[ℝ] ℝ, ∀ a b, φ ![a, b] = ⟪j (A a), A b⟫ := by
  let B : W →L[ℝ] W →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ W U ℝ).flip A ∘L innerSL ℝ ∘L j ∘L A
  have hB (a b : W) : B a b = ⟪j (A a), A b⟫ := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    exact innerSL_apply_apply ℝ _ _
  refine ⟨(2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ W ℝ B, fun a b ↦ ?_⟩
  have h : ⟪j (A b), A a⟫ = -⟪j (A a), A b⟫ := by rw [hj, real_inner_comm]
  rw [smul_apply, TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hB, h, smul_eq_mul]
  ring

section FiniteDimensional

variable [FiniteDimensional ℝ W]

/-- **Every two-form has a metric dual.** On a finite-dimensional real inner product space, a
two-form `ψ` is the pairing `ψ(u, w) = ⟪K u, w⟫` with an endomorphism `K`: the contraction with
the two-vector of `ψ`. -/
theorem exists_apply_vecCons_eq_inner (ψ : W [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ K : W →L[ℝ] W, ∀ u w, ψ ![u, w] = ⟪K u, w⟫ :=
  ⟨LinearMap.toContinuousLinearMap (twoVectorContraction ((alternatingFormEquiv W 2).symm ψ)),
    fun u w ↦ by
      rw [LinearMap.coe_toContinuousLinearMap', inner_twoVectorContraction_apply,
        inner_alternatingFormEquiv_symm_ιMulti]⟩

/-- **The inner product of two-forms over all ordered pairs**: in an orthonormal basis `(eᵢ)`,
`∑ᵢ ∑ⱼ φ(eᵢ, eⱼ) ψ(eᵢ, eⱼ) = 2 ⟨φ, ψ⟩`. -/
theorem _root_.OrthonormalBasis.sum_sum_apply_mul_apply_eq_two_mul_alternatingFormInner
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W) (φ ψ : W [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ i, ∑ j, φ ![b i, b j] * ψ ![b i, b j] = 2 * alternatingFormInner W 2 φ ψ := by
  rw [alternatingFormInner_apply, ← b.sum_sum_inner_ιMulti_two_mul_inner_ιMulti_two]
  simp only [inner_alternatingFormEquiv_symm_ιMulti]

/-- **The Hilbert–Schmidt pairing of the metric duals of two two-forms** is twice the inner
product of the forms: if `φ(u, w) = ⟪K u, w⟫` and `ψ(u, w) = ⟪L u, w⟫`, then
`⟪K, L⟫_HS = 2 ⟨φ, ψ⟩`. -/
theorem hilbertSchmidtInner_eq_two_mul_alternatingFormInner
    {φ ψ : W [⋀^Fin 2]→L[ℝ] ℝ} {K L : W →L[ℝ] W}
    (hK : ∀ u w, φ ![u, w] = ⟪K u, w⟫) (hL : ∀ u w, ψ ![u, w] = ⟪L u, w⟫) :
    K.hilbertSchmidtInner L = 2 * alternatingFormInner W 2 φ ψ := by
  let b := stdOrthonormalBasis ℝ W
  rw [← b.sum_sum_apply_mul_apply_eq_two_mul_alternatingFormInner,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b]
  simp only [hK, hL, b.real_sum_inner_mul_inner]

end FiniteDimensional

end ContinuousAlternatingMap
