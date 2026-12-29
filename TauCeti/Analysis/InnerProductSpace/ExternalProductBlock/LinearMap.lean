/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# The external product block of linear maps

Let `a : V₀ →ₗ[𝕜] V₁` and `b : W₀ →ₗ[𝕜] W₁` be linear maps between finite-dimensional inner
product spaces. The block

`[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]] : (V₀ ⊗ W₀) × (V₁ ⊗ W₁) → (V₁ ⊗ W₀) × (V₀ ⊗ W₁)`,

written with `LinearMap.prod`, `LinearMap.coprod`, `LinearMap.rTensor`, `LinearMap.lTensor` and
`LinearMap.adjoint`, is the external product block `ContinuousLinearMap.externalProductBlock` of
`a` and `b` read without the `L²` structure of the two sums. This is how the block appears
fibrewise, for instance for the symbols of external products of operators between vector bundles,
whose fibres are not given the `L²` structure of `WithLp 2`.

This file transfers the invertibility of the external product block: the linear block is bijective
as soon as `a` is (`LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left`) or as soon as `b` is
(`LinearMap.bijective_prod_coprod_rTensor_lTensor_of_right`), by
`ContinuousLinearMap.isInvertible_externalProductBlock_of_left` and
`ContinuousLinearMap.isInvertible_externalProductBlock_of_right`. The block is moreover real-linear
in the pair `(a, b)` (`LinearMap.smul_add_smul_prod_coprod_rTensor_lTensor`).

It also transfers positivity relative to the block. For real `r, s ≥ 0`, the linear block of `r a`
and `s b` is positive relative to the linear block of `a` and `b` for the orthogonal sum
`⟪v₁, v₁'⟫ + ⟪v₂, v₂'⟫` of the inner products of `V₁ ⊗ W₀` and `V₀ ⊗ W₁`, as soon as `r > 0` and
`a` is bijective or `s > 0` and `b` is bijective
(`LinearMap.re_inner_prod_coprod_rTensor_lTensor_smul_pos`), by
`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left` and
`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_right`. Fibrewise,
this is the positivity of a block of `c₁ σ_P` and `c₂ σ_Q` with nonnegative scalars relative to
the uncut block of two elliptic principal symbols `σ_P`, `σ_Q`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes).
-/

public section

open Function
open scoped TensorProduct InnerProductSpace

namespace LinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [FiniteDimensional 𝕜 V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [FiniteDimensional 𝕜 V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [FiniteDimensional 𝕜 W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [FiniteDimensional 𝕜 W₁]
  {a : V₀ →ₗ[𝕜] V₁} {b : W₀ →ₗ[𝕜] W₁}

/-- The linear block `[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` is bijective when the external
product block of `a` and `b` is invertible: it is that block read without the `L²` structure. -/
private theorem bijective_prod_coprod_rTensor_lTensor_of_isInvertible [CompleteSpace V₀]
    [CompleteSpace V₁] [CompleteSpace W₀] [CompleteSpace W₁]
    (h : (ContinuousLinearMap.externalProductBlock (LinearMap.toContinuousLinearMap a)
      (LinearMap.toContinuousLinearMap b)).IsInvertible) :
    Bijective (((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
      ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁))) := by
  obtain ⟨e, he⟩ := h
  convert (WithLp.ofLp_bijective 2).comp (e.bijective.comp (WithLp.toLp_bijective 2)) using 1
  ext w : 1
  rw [Function.comp_apply, Function.comp_apply, ← ContinuousLinearEquiv.coe_coe, he]
  simp [ContinuousLinearMap.externalProductBlock_apply, adjoint_eq_toCLM_adjoint, sub_eq_add_neg]

/-- In finite dimensions, the linear block `[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` of a bijective
`a` and an arbitrary `b` is bijective. -/
theorem bijective_prod_coprod_rTensor_lTensor_of_left (ha : Bijective a) (b : W₀ →ₗ[𝕜] W₁) :
    Bijective (((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
      ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁))) := by
  have := FiniteDimensional.completeSpace 𝕜 V₀
  have := FiniteDimensional.completeSpace 𝕜 V₁
  have := FiniteDimensional.completeSpace 𝕜 W₀
  have := FiniteDimensional.completeSpace 𝕜 W₁
  exact bijective_prod_coprod_rTensor_lTensor_of_isInvertible
    (ContinuousLinearMap.isInvertible_externalProductBlock_of_left
      ((ContinuousLinearMap.isInvertible_iff_bijective
        (f := LinearMap.toContinuousLinearMap a)).2 ha) (LinearMap.toContinuousLinearMap b))

/-- In finite dimensions, the linear block `[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` of an arbitrary
`a` and a bijective `b` is bijective. -/
theorem bijective_prod_coprod_rTensor_lTensor_of_right (a : V₀ →ₗ[𝕜] V₁) (hb : Bijective b) :
    Bijective (((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
      ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁))) := by
  have := FiniteDimensional.completeSpace 𝕜 V₀
  have := FiniteDimensional.completeSpace 𝕜 V₁
  have := FiniteDimensional.completeSpace 𝕜 W₀
  have := FiniteDimensional.completeSpace 𝕜 W₁
  exact bijective_prod_coprod_rTensor_lTensor_of_isInvertible
    (ContinuousLinearMap.isInvertible_externalProductBlock_of_right
      ((ContinuousLinearMap.isInvertible_iff_bijective
        (f := LinearMap.toContinuousLinearMap b)).2 hb) (LinearMap.toContinuousLinearMap a))

/-- The linear blocks of `a`, `b` and of `r a`, `s b` read the external product blocks of
`ContinuousLinearMap.externalProductBlock`: the orthogonal sum of the inner products of their
values is the inner product of the values of the external product blocks of `a` and `b` and of
`r a` and `s b` on `WithLp 2`. -/
private theorem inner_prod_coprod_rTensor_lTensor_smul_add_eq (a : V₀ →ₗ[𝕜] V₁)
    (b : W₀ →ₗ[𝕜] W₁) (r s : ℝ) (w : (V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) :
    haveI := FiniteDimensional.completeSpace 𝕜 V₀
    haveI := FiniteDimensional.completeSpace 𝕜 V₁
    haveI := FiniteDimensional.completeSpace 𝕜 W₀
    haveI := FiniteDimensional.completeSpace 𝕜 W₁
    ⟪(((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
          ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁)) w).1,
        ((((r : 𝕜) • a.rTensor W₀).coprod (-((s : 𝕜) • (adjoint b).lTensor V₁))).prod
          (((s : 𝕜) • b.lTensor V₀).coprod ((r : 𝕜) • (adjoint a).rTensor W₁)) w).1⟫_𝕜 +
      ⟪(((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
          ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁)) w).2,
        ((((r : 𝕜) • a.rTensor W₀).coprod (-((s : 𝕜) • (adjoint b).lTensor V₁))).prod
          (((s : 𝕜) • b.lTensor V₀).coprod ((r : 𝕜) • (adjoint a).rTensor W₁)) w).2⟫_𝕜 =
      ⟪ContinuousLinearMap.externalProductBlock (toContinuousLinearMap a)
          (toContinuousLinearMap b) (WithLp.toLp 2 w),
        ContinuousLinearMap.externalProductBlock ((r : 𝕜) • toContinuousLinearMap a)
          ((s : 𝕜) • toContinuousLinearMap b) (WithLp.toLp 2 w)⟫_𝕜 := by
  simp [ContinuousLinearMap.externalProductBlock_apply, adjoint_eq_toCLM_adjoint, sub_eq_add_neg,
    WithLp.prod_inner_apply, ContinuousLinearMap.adjoint_ofReal_smul]

/-- **Rescaled linear blocks are positive relative to the block.** Let `r, s ≥ 0`, and suppose
that `r > 0` and `a` is bijective, or that `s > 0` and `b` is bijective. Then for every `w ≠ 0`,
the values of the linear block `[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` and of the block
`[[r a ⊗ 1, -s (1 ⊗ b†)], [s (1 ⊗ b), r a† ⊗ 1]]` at `w` have an orthogonal sum of inner products
with positive real part. In finite dimensions the scalar that is positive only needs to sit on a
bijective factor; the other factor is arbitrary, and its scalar need only be nonnegative. -/
theorem re_inner_prod_coprod_rTensor_lTensor_smul_pos {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : 0 < r ∧ Bijective a ∨ 0 < s ∧ Bijective b) {w : (V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)}
    (hw : w ≠ 0) :
    0 < RCLike.re
      (⟪(((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
          ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁)) w).1,
        ((((r : 𝕜) • a.rTensor W₀).coprod (-((s : 𝕜) • (adjoint b).lTensor V₁))).prod
          (((s : 𝕜) • b.lTensor V₀).coprod ((r : 𝕜) • (adjoint a).rTensor W₁)) w).1⟫_𝕜 +
      ⟪(((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
          ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁)) w).2,
        ((((r : 𝕜) • a.rTensor W₀).coprod (-((s : 𝕜) • (adjoint b).lTensor V₁))).prod
          (((s : 𝕜) • b.lTensor V₀).coprod ((r : 𝕜) • (adjoint a).rTensor W₁)) w).2⟫_𝕜) := by
  have := FiniteDimensional.completeSpace 𝕜 V₀
  have := FiniteDimensional.completeSpace 𝕜 V₁
  have := FiniteDimensional.completeSpace 𝕜 W₀
  have := FiniteDimensional.completeSpace 𝕜 W₁
  have hw' : WithLp.toLp 2 w ≠ 0 := (WithLp.toLp_injective 2).ne_iff.2 hw
  rw [inner_prod_coprod_rTensor_lTensor_smul_add_eq]
  rcases h with ⟨hr, ha⟩ | ⟨hs, hb⟩
  · have hA := (ContinuousLinearMap.isInvertible_iff_bijective
      (f := LinearMap.toContinuousLinearMap a)).2 ha
    exact ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left
      hA.injective hA.adjoint.injective _ hr hs hw'
  · have hB := (ContinuousLinearMap.isInvertible_iff_bijective
      (f := LinearMap.toContinuousLinearMap b)).2 hb
    exact ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_right
      hB.injective hB.adjoint.injective _ hr hs hw'

/-- The linear block `[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` is real-linear in the pair `(a, b)`:
a combination with real coefficients `s` and `t` of the blocks of `(a, b)` and `(a', b')` is the
block of `(s a + t a', s b + t b')`. The coefficients are real because the adjoint is conjugate
linear. -/
theorem smul_add_smul_prod_coprod_rTensor_lTensor (s t : ℝ) (a a' : V₀ →ₗ[𝕜] V₁)
    (b b' : W₀ →ₗ[𝕜] W₁) :
    (s : 𝕜) • ((a.rTensor W₀).coprod (-(adjoint b).lTensor V₁)).prod
        ((b.lTensor V₀).coprod ((adjoint a).rTensor W₁)) +
      (t : 𝕜) • ((a'.rTensor W₀).coprod (-(adjoint b').lTensor V₁)).prod
        ((b'.lTensor V₀).coprod ((adjoint a').rTensor W₁)) =
      ((((s : 𝕜) • a + (t : 𝕜) • a').rTensor W₀).coprod
          (-(adjoint ((s : 𝕜) • b + (t : 𝕜) • b')).lTensor V₁)).prod
        ((((s : 𝕜) • b + (t : 𝕜) • b').lTensor V₀).coprod
          ((adjoint ((s : 𝕜) • a + (t : 𝕜) • a')).rTensor W₁)) := by
  refine LinearMap.ext fun w ↦ Prod.ext ?_ ?_ <;>
  simp only [LinearMap.add_apply, LinearMap.smul_apply, prod_apply, Function.prod_apply,
    coprod_apply, LinearMap.neg_apply, Prod.smul_mk, smul_add, smul_neg, Prod.mk_add_mk,
    rTensor_add, rTensor_smul, map_add, map_smulₛₗ, RCLike.conj_ofReal, lTensor_add, lTensor_smul,
    neg_add_rev] <;>
  module

end LinearMap
