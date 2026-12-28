/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Derivatives
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Evolution equations with an inverse operator

This file treats pivot-space curves solving `T x' + x = 0` at positive times, where `T` plays
the role of the inverse of the spatial operator.

* `TauCeti.norm_le_of_apply_deriv_add_eq_zero`: if `0 ≤ ⟪T z, z⟫` for every `z`, a continuous
  solution on nonnegative times does not increase in norm.
* `HilbertBasis.mul_deriv_repr_apply_add_eq_zero`: if `T` is diagonal in a Hilbert basis, each
  coefficient solves the scalar equation with the corresponding eigenvalue.
* `HilbertBasis.repr_eq_ofLpMultiplication`: if `T bᵢ = mᵢ⁻¹ • bᵢ` with `mᵢ ≥ 0`, the
  coefficients evolve by the ℓ² multiplication semigroup with multiplier `m`.
* `HilbertBasis.differentiableAt_iteratedDeriv_and_repr_eq`: in the same basis, the coefficients of
  every positive-time derivative are the derivatives of the semigroup orbit.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2, the spectral representation of the homogeneous heat equation.
-/

public section

open Set TauCeti.Semigroups
open scoped InnerProductSpace NNReal

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x : ℝ → H}

/-- A continuous solution of `T x' + x = 0` for an accretive map `T`, that is
`0 ≤ ⟪T z, z⟫` for all `z`, is bounded in norm at nonnegative times by its initial norm. -/
theorem norm_le_of_apply_deriv_add_eq_zero {T : H → H}
    (hT : ∀ z, 0 ≤ ⟪T z, z⟫_ℝ) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0)
    {t : ℝ} (ht : 0 ≤ t) : ‖x t‖ ≤ ‖x 0‖ := by
  have hbound := enorm_le_enorm_add_lintegral_of_inner_deriv_right_le
    (f' := deriv x) (g := 0) ht (hc.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hx s hs.1).hasDerivAt.hasDerivWithinAt)
    (fun s hs ↦ by
      rw [eq_neg_of_add_eq_zero_right (he s hs.1), inner_neg_right, real_inner_comm]
      rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hT _))]
      exact zero_le)
  exact eNorm_le_iff_norm_le.mp (by simpa using hbound)

end TauCeti

namespace HilbertBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {x : ℝ → H} {ι : Type*}

/-- If `T` is diagonal in the supplied Hilbert basis, each coefficient of a solution of
`T x' + x = 0` satisfies the scalar equation with the corresponding eigenvalue. -/
theorem mul_deriv_repr_apply_add_eq_zero (b : HilbertBasis ι ℝ H) {μ : ι → ℝ}
    (hb : ∀ i, T (b i) = μ i • b i)
    (hx : ∀ s > 0, DifferentiableAt ℝ x s)
    (he : ∀ s > 0, T (deriv x s) + x s = 0) (i : ι) :
    ∀ s > 0, μ i * deriv (fun r ↦ b.repr (x r) i) s + b.repr (x s) i = 0 := by
  intro s hs
  have hd := ((innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt s (hx s hs).hasDerivAt).deriv
  simp only [Function.comp_def, innerSL_apply_apply] at hd
  simp only [HilbertBasis.repr_apply_apply, hd]
  have h := congrArg (fun z ↦ ⟪b i, z⟫_ℝ) (he s hs)
  simpa only [inner_add_right, inner_zero_right, b.inner_apply_of_apply_eq_smul hb] using h

/-- If `T bᵢ = mᵢ⁻¹ • bᵢ` in the supplied Hilbert basis, with `mᵢ ≥ 0`, the coefficients of a
continuous curve on nonnegative times satisfying `T x' + x = 0` at positive times evolve by the
ℓ² multiplication semigroup with multiplier `m`. If `mᵢ = 0`, then `T bᵢ = 0` and the
`i`th coefficient of `x` vanishes at every nonnegative time. -/
theorem repr_eq_ofLpMultiplication (b : HilbertBasis ι ℝ H) (m : ι → ℝ≥0)
    (hb : ∀ i, T (b i) = ((m i : ℝ)⁻¹) • b i) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0)
    {t : ℝ} (ht : 0 < t) :
    b.repr (x t) = (ContractionSemigroup.ofLpMultiplication
      (p := 2) (by norm_num) m).toStronglyContinuousSemigroup.realOperator t (b.repr (x 0)) := by
  ext i
  rw [ContractionSemigroup.ofLpMultiplication_realOperator_apply_apply (by norm_num) m ht.le]
  have hd (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (fun a ↦ b.repr (x a) i) r := by
    simpa only [HilbertBasis.repr_apply_apply, Function.comp_def, innerSL_apply_apply] using
      ((innerSL ℝ (b i)).differentiableAt.comp r (hx r hr))
  have hco : ContinuousOn (fun a ↦ b.repr (x a) i) (Ici 0) := by
    simpa only [HilbertBasis.repr_apply_apply, Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ (b i)).continuous.comp_continuousOn hc
  have he' : ∀ s > 0, (m i : ℝ)⁻¹ • deriv (fun r ↦ b.repr (x r) i) s + b.repr (x s) i = 0 := by
    simpa only [smul_eq_mul] using b.mul_deriv_repr_apply_add_eq_zero hb hx he i
  simpa only [inv_inv, smul_eq_mul] using
    TauCeti.eq_exp_smul_of_smul_deriv_add_eq_zero hco hd ht he'

/-- If `T bᵢ = mᵢ⁻¹ • bᵢ` in the supplied Hilbert basis, with `mᵢ ≥ 0`, a continuous curve on
nonnegative times satisfying `T x' + x = 0` at positive times is smooth at positive times: each
derivative is differentiable, and its coefficients are those of the same derivative of the ℓ²
multiplication semigroup orbit with multiplier `m`. -/
theorem differentiableAt_iteratedDeriv_and_repr_eq (b : HilbertBasis ι ℝ H) (m : ι → ℝ≥0)
    (hb : ∀ i, T (b i) = ((m i : ℝ)⁻¹) • b i) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ s > 0, DifferentiableAt ℝ x s) (he : ∀ s > 0, T (deriv x s) + x s = 0)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (iteratedDeriv n x) t ∧
      b.repr (iteratedDeriv n x t) = iteratedDeriv n (fun r ↦
        (ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num)
          m).toStronglyContinuousSemigroup.realOperator r (b.repr (x 0))) t := by
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  let M := (ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup
  let f := fun r ↦ M.realOperator r (b.repr (x 0))
  let L := b.repr.symm.toContinuousLinearEquiv
  have horbit : EqOn x (L ∘ f) (Ioi 0) := by
    intro r hr
    simp only [Function.comp_apply, L, f, M, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← b.repr_eq_ofLpMultiplication m hb hc hx he hr, LinearIsometryEquiv.symm_apply_apply]
  have htransfer : EqOn (iteratedDeriv n x) (L ∘ iteratedDeriv n f) (Ioi 0) := by
    intro r hr
    rw [horbit.iteratedDeriv_of_isOpen isOpen_Ioi n hr]
    simp only [Function.comp_apply, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, ContinuousLinearEquiv.coe_coe]
  obtain ⟨z, hz, -⟩ := ContractionSemigroup.exists_hasDerivAt_ofLpMultiplication_iteratedDeriv
    hp m (b.repr (x 0)) n ht
  refine ⟨((L.hasFDerivAt.comp_hasDerivAt t hz).congr_of_eventuallyEq
    (htransfer.eventuallyEq_of_mem (Ioi_mem_nhds ht))).differentiableAt, ?_⟩
  rw [htransfer ht, Function.comp_apply]
  exact b.repr.apply_symm_apply _

end HilbertBasis
